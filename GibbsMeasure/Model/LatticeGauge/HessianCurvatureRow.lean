/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CubicWilsonForce
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.TraceNorm
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.LieAlgebra

/-!
# The curvature row of the Wilson Hessian at a background (rs19 (R4-4))

Research note rs19 §25 (CMP 99b (3.1)–(3.10), [CA] I:13615–13620). At a background `W` in a group
`Γ` acting on a C⋆-algebra `A` (unitary or units: complex backgrounds included), the Hessian of
the holomorphic Wilson action is `B + F₁ - (i / 2) [·, J₀]` (rs19 (R5-4),
`fderiv_fderiv_wilsonActionC_zero_apply_eq`), `B = D⋆D` (`curlAdjointCurl`). This file computes
the curvature part `Δ_U - D_U⋆ D_U` exactly at a link and bounds its row in the trace seminorm
`‖z‖_τ = √(Re τ (z⋆ z))` (the Hilbert–Schmidt norm `τ(X⋆X)^{1/2}` of rs19 §25.1;
`Mathlib/Analysis/CStarAlgebra/TraceNorm.lean`):

* `curlAdjointCurl_add_fderiv_currentRemainder_eq`:
  `B Z + F₁ Z = ξ⁻³ ∑_{ν, ±} π ((T S + S⁻¹ T) / 2)`, `S` the transport around a staple and `T`
  its covariant linearised transport (`covPathSum`), from the derivative of the current along a
  real line
  (`hasDerivAt_current_expField_ofReal_smul_mul`);
* `fderiv_currentRemainder_sub_commutator_eq` (**the polarised rs19 (R4-6) at a link**, `π = id`):
  `F₁ Z - (i / 2) [Z(l), J₀(l)] = ξ⁻³ ∑_ν (Y₊ + Y₋)`, each `Y_±` a staple row
  `(T S + S⁻¹ T) / 2 - [Z(l), S - S⁻¹] / 4` minus the transposed covariant curl (J9);
* `stapleRow_sub_eq`: the staple row minus the curl is
  `M_{R-1} T + [E, c] / 2 + [b, E] / 2`, `R = (P + P⁻¹) / 2`, `E = (P - P⁻¹) / 2` (exact, a
  ring identity using `P⁻¹ P = 1`); along `-ν` in the frame `Ad_V`
  (`pathHolonomy_stapleWord_false_eq_conj`, `smul_stapleRow_add_eq`);
* `sqrt_trace_stapleRow_true_sub_le`, `sqrt_trace_stapleRow_false_add_le`: each occurrence costs
  `7 κ² ε h` (`4 κ² ε h` for `M_{R-1}`, `κ² ε h` per commutator pair, rs19 §25.2);
* `sqrt_trace_fderiv_currentRemainder_sub_commutator_le`: the row is at most
  `14 (d - 1) κ² ε h / |ξ|³`, and **`sqrt_trace_starProjection_fderiv_currentRemainder_sub_
  commutator_le_spacing` (rs19 (R4-4) as printed)**: at spacing `η` with increments `η Y` and `π`
  the trace-orthogonal projection onto `𝔤^c = Unitary.complexLieAlgebra G hG`,
  `‖(Δ_U - D_U⋆ D_U) Y (b)‖_τ ≤ 14 (d - 1) κ² ε_b η⁻² max_{S_b} ‖Y‖_τ` under
  (R4-3): `‖P^{±1} - 1‖ ≤ ε_b` and `‖Ad_{u_j}^{±1}‖_{τ → τ} ≤ κ` (`j = 1, 4`, `κ ≥ 1`) on every
  square incident to `b` (for any `π` contracting `‖·‖_τ`:
  `sqrt_trace_proj_fderiv_currentRemainder_sub_commutator_le_spacing`);
* `fderiv_fderiv_wilsonActionC_sub_curlAdjointCurl_eq`: `π` of the row represents the Hessian minus
  the curl-curl form on `𝔤`-valued directions (`π` self-transpose on `𝔤`); at `𝔤^c` and its
  trace-orthogonal projection: `fderiv_fderiv_wilsonActionC_sub_curlAdjointCurl_eq_starProjection`;
  `sqrt_trace_smulOneHom_unitary_smul` witnesses `κ = 1` at unitary backgrounds.

**Norms.** `‖·‖` on `P - 1` is the C⋆-norm (operator norm); the increments, the conjugations and
the row are measured in `‖·‖_τ` (rs19 §25.1: no rank-dependent comparison for the increments).
-/

@[expose] public section

open Complex NormedSpace
open scoped ComplexOrder

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### The derivative of the current along a line -/

section CurrentDeriv

variable [AddCommGroup X] (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A]
  [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)

/-- **The holonomy of `exp (i t Z) W` along a real line** is `f(t) (W_w • 1)`, `f` the product of
the exponentials `exp (t i gₖ)` of the covariant generators (`covPathGens`). -/
theorem coe_pathHolonomy_expField_ofReal_smul_mul (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) (t : ℝ) :
    ((pathHolonomy e (expField ((t : ℂ) • Z) *
        ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x w : Aˣ) : A) =
      List.expProd ((covPathGens e W Z x w).map (I • ·)) t * (pathHolonomy e W x w • (1 : A)) := by
  rw [coe_pathHolonomy_expField_mul_smul, covPathGens_smul, List.expProd]
  simp only [List.map_map, Function.comp_def, smul_comm I, Complex.coe_smul]

/-- **The inverse holonomy of `exp (i t Z) W` along a real line**. -/
theorem coe_pathHolonomy_expField_ofReal_smul_mul_inv (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) (t : ℝ) :
    (((pathHolonomy e (expField ((t : ℂ) • Z) *
        ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x w)⁻¹ : Aˣ) : A) =
      (pathHolonomy e W x w)⁻¹ • (1 : A) *
        List.expProd ((covPathGens e W Z x w).reverse.map ((-I) • ·)) t := by
  rw [coe_pathHolonomy_expField_mul_smul_inv, covPathGens_smul, List.expProd]
  simp only [List.map_map, Function.comp_def, List.map_reverse, smul_comm (-I), Complex.coe_smul]

/-- **The linearised holomorphic imaginary part of a holonomy**: along `t ↦ exp (i t Z) W`, the
imaginary part `(V - V⁻¹) / 2i` of the transport along `w` has derivative
`(T S + S⁻¹ T) / 2` at `0`, `S = W_w • 1` and `T` the covariant linearised transport
(`covPathSum`). -/
theorem hasDerivAt_unitsImPart_pathHolonomy_expField_ofReal_smul_mul (Z : LatticeLink X ι → A)
    (x : X) (w : List (ι × Bool)) :
    HasDerivAt (fun t : ℝ ↦ unitsImPart (A := A) (pathHolonomy e
        (expField ((t : ℂ) • Z) * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x w))
      ((2 : ℂ)⁻¹ • (covPathSum e W Z x w * (pathHolonomy e W x w • (1 : A)) +
        (pathHolonomy e W x w)⁻¹ • (1 : A) * covPathSum e W Z x w)) 0 := by
  set G := covPathGens e W Z x w
  have h₁ := (List.hasDerivAt_expProd (G.map (I • ·)) 0).mul_const (pathHolonomy e W x w • (1 : A))
  have h₂ := (List.hasDerivAt_expProd (G.reverse.map ((-I) • ·)) 0).const_mul
    ((pathHolonomy e W x w)⁻¹ • (1 : A))
  have h := (h₁.sub h₂).const_smul (2 * I)⁻¹
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [unitsImPart_units, coe_pathHolonomy_expField_ofReal_smul_mul,
      coe_pathHolonomy_expField_ofReal_smul_mul_inv, G, Pi.smul_apply, Pi.sub_apply]
  · have e₁ : (G.map (I • ·)).sum = I • covPathSum e W Z x w := by
      rw [← List.smul_sum, sum_covPathGens]
    have e₂ : (G.reverse.map ((-I) • ·)).sum = (-I) • covPathSum e W Z x w := by
      rw [← List.smul_sum, List.sum_reverse, sum_covPathGens]
    have hI : (2 * I)⁻¹ * I = (2 : ℂ)⁻¹ := by field_simp
    rw [List.expProdDeriv_zero, List.expProdDeriv_zero, e₁, e₂, smul_mul_assoc (I : ℂ),
      mul_smul_comm (-I : ℂ), neg_smul, sub_neg_eq_add, ← smul_add, smul_smul, hI]

variable [Fintype ι] (proj : A →L[ℂ] A)

/-- **The linearised current at a background**: along `t ↦ exp (i t Z) W` the current has
derivative `ξ⁻³ ∑_{ν, ±} π ((T S + S⁻¹ T) / 2)` at `0`, `S` the transport around the staple and
`T` its covariant linearised transport (`covPathSum`). -/
theorem hasDerivAt_current_expField_ofReal_smul_mul (ξ : ℝ) (Z : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    HasDerivAt (fun t : ℝ ↦ current e proj ξ (expField ((t : ℂ) • Z) *
        ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l)
      ((ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, proj ((2 : ℂ)⁻¹ •
        (covPathSum e W Z l.site (stapleWord l.dir ν b) *
            (pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A)) +
          (pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) *
            covPathSum e W Z l.site (stapleWord l.dir ν b)))) 0 := by
  unfold current
  refine HasDerivAt.const_smul _ (HasDerivAt.fun_sum fun ν _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_)
  exact (proj.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
    (hasDerivAt_unitsImPart_pathHolonomy_expField_ofReal_smul_mul e W Z _ _)

variable [LinearOrder ι]

/-- **The derivative of the current at a background, explicitly**: `B Z + F₁ Z`
(`hasDerivAt_current_expField_smul_mul`) is `ξ⁻³ ∑_{ν, ±} π ((T S + S⁻¹ T) / 2)`. -/
theorem curlAdjointCurl_add_fderiv_currentRemainder_eq [Finite X] (ξ : ℝ)
    (Z : LatticeLink X ι → A) (l : LatticeLink X ι) :
    curlAdjointCurl e W ξ Z l + fderiv ℂ (fun Z ↦ currentRemainder e proj W ξ Z l) 0 Z =
      (ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, proj ((2 : ℂ)⁻¹ •
        (covPathSum e W Z l.site (stapleWord l.dir ν b) *
            (pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A)) +
          (pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) *
            covPathSum e W Z l.site (stapleWord l.dir ν b))) := by
  have h := (hasDerivAt_current_expField_smul_mul e proj W ξ Z l).scomp_of_eq (0 : ℝ)
    (hasDerivAt_id (0 : ℝ)).ofReal_comp (by simp)
  simp only [Function.comp_def, id_eq, Complex.ofReal_one, one_smul] at h
  exact h.unique (hasDerivAt_current_expField_ofReal_smul_mul e W proj ξ Z l)

end CurrentDeriv

/-! ### The curvature row of one staple -/

section Algebra

/-- **The curvature row of a staple, exactly** (the polarised rs19 (R4-6) at one occurrence): for
`q p = 1`, the staple row `(T′ p + q T′) / 2 - [a, p - q] / 4` of `T′ = a + b + p c q` differs
from `T = a + b + c` by
`((p - 1) T + (q - 1) T + T (p - 1) + T (q - 1)) / 4 + [p - q, c] / 4 + [b, p - q] / 4`, i.e.
`M_{R-1} T + [E, c] / 2 + [b, E] / 2` with `R = (p + q) / 2`, `E = (p - q) / 2`. -/
theorem stapleRow_sub_eq (p q a b c : A) (hqp : q * p = 1) :
    (2 : ℂ)⁻¹ • ((a + b + p * c * q) * p + q * (a + b + p * c * q)) -
        (4 : ℂ)⁻¹ • (a * (p - q) - (p - q) * a) - (a + b + c) =
      (4 : ℂ)⁻¹ • (((p - 1) * (a + b + c) + (q - 1) * (a + b + c) + (a + b + c) * (p - 1) +
        (a + b + c) * (q - 1)) + ((p - q) * c - c * (p - q)) + (b * (p - q) - (p - q) * b)) := by
  have key : 2 • ((a + b + p * c * q) * p + q * (a + b + p * c * q)) -
      (a * (p - q) - (p - q) * a) - 4 • (a + b + c) - (((p - 1) * (a + b + c) +
        (q - 1) * (a + b + c) + (a + b + c) * (p - 1) + (a + b + c) * (q - 1)) +
        ((p - q) * c - c * (p - q)) + (b * (p - q) - (p - q) * b)) =
      2 • (p * c * (q * p - 1) + (q * p - 1) * c * q) := by noncomm_ring
  simp only [hqp, sub_self, mul_zero, zero_mul, add_zero, smul_zero, sub_eq_zero] at key
  rw [← key]
  module

/-- **The staple row in a conjugated frame**: for `g` in `ConjAct Aˣ` and `q p = 1`, the staple
row of `g • (a + p c q)` at `g • p`, `g • q`, `g • a`, plus `g • T_p` with `T_p = -(a + c)`, is
`g` applied to the right side of `stapleRow_sub_eq` with `b = 0`. -/
theorem smul_stapleRow_add_eq (g : ConjAct Aˣ) (p q a c : A) (hqp : q * p = 1) :
    (2 : ℂ)⁻¹ • (g • (a + p * c * q) * g • p + g • q * g • (a + p * c * q)) -
        (4 : ℂ)⁻¹ • (g • a * (g • p - g • q) - (g • p - g • q) * g • a) + g • -(a + c) =
      g • ((4 : ℂ)⁻¹ • (((p - 1) * (a + 0 + c) + (q - 1) * (a + 0 + c) + (a + 0 + c) * (p - 1) +
        (a + 0 + c) * (q - 1)) + ((p - q) * c - c * (p - q)) + (0 * (p - q) - (p - q) * 0))) := by
  rw [← stapleRow_sub_eq p q a 0 c hqp]
  simp only [smul_sub, smul_add, smul_mul', smul_neg, smul_comm g (2 : ℂ)⁻¹,
    smul_comm g (4 : ℂ)⁻¹, add_zero]
  abel

/-- **The rows of the staples of a link, summed**: the bookkeeping of
`fderiv_currentRemainder_sub_commutator_eq` (`c = ξ⁻³`, `E₁ J₀ = -(i / 2) [z, J₀]` with
`J₀ = c ∑ (S - S⁻¹) / 2i`), for abstract staple data `N` (linearised transports), `S`, `Si`
(transports and their inverses) and curl terms `B`. -/
theorem sum_stapleRow_eq {κ : Type*} [Fintype κ] (c : ℝ) (z : A) (N S Si : κ → Bool → A)
    (B : κ → A) :
    c • ∑ ν, ∑ b, (2 : ℂ)⁻¹ • (N ν b * S ν b + Si ν b * N ν b) - c • ∑ ν, B ν -
        (I / 2) • (z * (c • ∑ ν, ∑ b, (2 * I)⁻¹ • (S ν b - Si ν b)) -
          (c • ∑ ν, ∑ b, (2 * I)⁻¹ • (S ν b - Si ν b)) * z) =
      c • ∑ ν, (∑ b, ((2 : ℂ)⁻¹ • (N ν b * S ν b + Si ν b * N ν b) -
        (4 : ℂ)⁻¹ • (z * (S ν b - Si ν b) - (S ν b - Si ν b) * z)) - B ν) := by
  simp only [← Complex.coe_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum, ← Finset.sum_sub_distrib, Fintype.sum_bool, mul_sub, sub_mul, mul_add,
    add_mul, smul_sub, smul_add, smul_smul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  match_scalars <;> field_simp <;> ring

/-- **The curvature row of a staple in the trace seminorm** (rs19 §25.2): for a positive trace
`τ : A →ₚ[ℂ] ℂ` and `‖p - 1‖, ‖q - 1‖ ≤ ε`, the right side of
`stapleRow_sub_eq` has trace seminorm at most `ε (‖T‖_τ + ‖c‖_τ + ‖b‖_τ)`, `‖z‖_τ = √(Re τ (z⋆ z))`:
`‖M_{R-1} T‖_τ ≤ ε ‖T‖_τ` and `‖[E, z]‖_τ ≤ 2 ‖E‖ ‖z‖_τ ≤ 2 ε ‖z‖_τ`
(`PositiveLinearMap.sqrt_re_map_star_commutator_le`). -/
theorem sqrt_trace_stapleRow_le [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) {p q : A} {ε : ℝ} (hp : ‖p - 1‖ ≤ ε) (hq : ‖q - 1‖ ≤ ε)
    (T b c : A) :
    √(τ (star ((4 : ℂ)⁻¹ • (((p - 1) * T + (q - 1) * T + T * (p - 1) + T * (q - 1)) +
        ((p - q) * c - c * (p - q)) + (b * (p - q) - (p - q) * b))) *
      ((4 : ℂ)⁻¹ • (((p - 1) * T + (q - 1) * T + T * (p - 1) + T * (q - 1)) +
        ((p - q) * c - c * (p - q)) + (b * (p - q) - (p - q) * b))))).re ≤
      ε * (√(τ (star T * T)).re + √(τ (star c * c)).re + √(τ (star b * b)).re) := by
  have hadd := τ.sqrt_re_map_star_add_mul_add_le
  have hl := τ.sqrt_re_map_star_mul_mul_le
  have hr := τ.sqrt_re_map_star_mul_mul_le_right htr
  have hpq : ‖p - q‖ ≤ 2 * ε := by
    rw [show p - q = (p - 1) - (q - 1) by abel, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hp hq)
  have hε : 0 ≤ ε := (norm_nonneg _).trans hp
  set nT := √(τ (star T * T)).re
  have h4 : (4 : ℂ)⁻¹ • (((p - 1) * T + (q - 1) * T + T * (p - 1) + T * (q - 1)) +
      ((p - q) * c - c * (p - q)) + (b * (p - q) - (p - q) * b)) =
      ((4 : ℝ)⁻¹ : ℝ) • (((p - 1) * T + (q - 1) * T + T * (p - 1) + T * (q - 1)) +
      ((p - q) * c - c * (p - q)) + (b * (p - q) - (p - q) * b)) := by
    rw [← Complex.coe_smul]
    push_cast
    rfl
  rw [h4, PositiveLinearMap.sqrt_re_map_star_smul_mul_smul, abs_of_pos (by norm_num)]
  have e₁ : √(τ (star ((p - 1) * T + (q - 1) * T + T * (p - 1) + T * (q - 1)) *
      ((p - 1) * T + (q - 1) * T + T * (p - 1) + T * (q - 1)))).re ≤ 4 * ε * nT := by
    refine (hadd _ _).trans ?_
    refine (add_le_add (hadd _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (hadd _ _) le_rfl) le_rfl).trans ?_
    have := hl (p - 1) T
    have := hl (q - 1) T
    have := hr T (p - 1)
    have := hr T (q - 1)
    have : 0 ≤ nT := Real.sqrt_nonneg _
    nlinarith
  have e₂ : √(τ (star ((p - q) * c - c * (p - q)) * ((p - q) * c - c * (p - q)))).re ≤
      4 * ε * √(τ (star c * c)).re := by
    refine (τ.sqrt_re_map_star_commutator_le htr _ c).trans ?_
    have : 0 ≤ √(τ (star c * c)).re := Real.sqrt_nonneg _
    nlinarith
  have e₃ : √(τ (star (b * (p - q) - (p - q) * b) * (b * (p - q) - (p - q) * b))).re ≤
      4 * ε * √(τ (star b * b)).re := by
    rw [show b * (p - q) - (p - q) * b = -((p - q) * b - b * (p - q)) by abel,
      PositiveLinearMap.sqrt_re_map_star_neg_mul_neg]
    refine (τ.sqrt_re_map_star_commutator_le htr _ b).trans ?_
    have : 0 ≤ √(τ (star b * b)).re := Real.sqrt_nonneg _
    nlinarith
  have := (hadd (((p - 1) * T + (q - 1) * T + T * (p - 1) + T * (q - 1)) +
      ((p - q) * c - c * (p - q))) (b * (p - q) - (p - q) * b)).trans
    (add_le_add (hadd ((p - 1) * T + (q - 1) * T + T * (p - 1) + T * (q - 1))
      ((p - q) * c - c * (p - q))) le_rfl)
  nlinarith

end Algebra

/-! ### The two staples of a link at a background -/

section Staple

variable [AddCommGroup X] (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A]
  [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ) [PartialOrder A] [StarOrderedRing A]
  (τ : A →ₚ[ℂ] ℂ)

omit [PartialOrder A] [StarOrderedRing A] in
theorem smul_inv_one_mul_smul_one (g : Γ) : g⁻¹ • (1 : A) * (g • (1 : A)) = 1 := by
  rw [smul_one_mul, smul_smul, inv_mul_cancel, one_smul]

/-- **The curvature row of the staple along `+ν`** (rs19 (R4-4) at the occurrence of `⟨x, μ⟩` in
the square at `x`): with `S` the transport around the staple (the square's holonomy), `T′` the
covariant linearised transport of `Z` around it and `T = T_p Z` the covariant curl (J9), the staple
row `(T′ S + S⁻¹ T′) / 2 - [Z(x, μ), S - S⁻¹] / 4` differs from `T` by at most
`7 κ² ε h` in the trace seminorm, if `‖S^{±1} - 1‖ ≤ ε`, `Ad_{W(x, μ)}`, `Ad_{W(x, ν)}` have
trace-seminorm norm at most `κ ≥ 1`, and `Z` has trace seminorm at most `h` on the four links. -/
theorem sqrt_trace_stapleRow_true_sub_le
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (Z : LatticeLink X ι → A) (x : X) (μ ν : ι) {κ ε h : ℝ} (hκ : 1 ≤ κ)
    (hS : ‖pathHolonomy e W x (stapleWord μ ν true) • (1 : A) - 1‖ ≤ ε)
    (hSi : ‖(pathHolonomy e W x (stapleWord μ ν true))⁻¹ • (1 : A) - 1‖ ≤ ε)
    (hAd₁ : ∀ z : A, √(τ (star (ConjAct.smulOneHom A (W ⟨x, μ⟩) • z) *
      (ConjAct.smulOneHom A (W ⟨x, μ⟩) • z))).re ≤ κ * √(τ (star z * z)).re)
    (hAd₄ : ∀ z : A, √(τ (star (ConjAct.smulOneHom A (W ⟨x, ν⟩) • z) *
      (ConjAct.smulOneHom A (W ⟨x, ν⟩) • z))).re ≤ κ * √(τ (star z * z)).re)
    (h₁ : √(τ (star (Z ⟨x, μ⟩) * Z ⟨x, μ⟩)).re ≤ h)
    (h₂ : √(τ (star (Z ⟨x + e μ, ν⟩) * Z ⟨x + e μ, ν⟩)).re ≤ h)
    (h₃ : √(τ (star (Z ⟨x + e ν, μ⟩) * Z ⟨x + e ν, μ⟩)).re ≤ h)
    (h₄ : √(τ (star (Z ⟨x, ν⟩) * Z ⟨x, ν⟩)).re ≤ h) :
    √(τ (star ((2 : ℂ)⁻¹ • (covPathSum e W Z x (stapleWord μ ν true) *
          (pathHolonomy e W x (stapleWord μ ν true) • (1 : A)) +
        (pathHolonomy e W x (stapleWord μ ν true))⁻¹ • (1 : A) *
          covPathSum e W Z x (stapleWord μ ν true)) -
        (4 : ℂ)⁻¹ • (Z ⟨x, μ⟩ * (pathHolonomy e W x (stapleWord μ ν true) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν true))⁻¹ • (1 : A)) -
          (pathHolonomy e W x (stapleWord μ ν true) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν true))⁻¹ • (1 : A)) * Z ⟨x, μ⟩) -
        covariantSquareCurl e W Z x μ ν) *
      ((2 : ℂ)⁻¹ • (covPathSum e W Z x (stapleWord μ ν true) *
          (pathHolonomy e W x (stapleWord μ ν true) • (1 : A)) +
        (pathHolonomy e W x (stapleWord μ ν true))⁻¹ • (1 : A) *
          covPathSum e W Z x (stapleWord μ ν true)) -
        (4 : ℂ)⁻¹ • (Z ⟨x, μ⟩ * (pathHolonomy e W x (stapleWord μ ν true) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν true))⁻¹ • (1 : A)) -
          (pathHolonomy e W x (stapleWord μ ν true) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν true))⁻¹ • (1 : A)) * Z ⟨x, μ⟩) -
        covariantSquareCurl e W Z x μ ν))).re ≤ 7 * κ ^ 2 * ε * h := by
  have hadd := τ.sqrt_re_map_star_add_mul_add_le
  set S := pathHolonomy e W x (stapleWord μ ν true)
  set b := ConjAct.smulOneHom A (W ⟨x, μ⟩) • Z ⟨x + e μ, ν⟩
  set D := -(Z ⟨x, ν⟩ + ConjAct.smulOneHom A (W ⟨x, ν⟩) • Z ⟨x + e ν, μ⟩)
  have hT : covariantSquareCurl e W Z x μ ν = Z ⟨x, μ⟩ + b + D := by
    rw [covariantSquareCurl_apply_smul]
    simp only [b, D]
    abel
  have hT' : covPathSum e W Z x (stapleWord μ ν true) =
      Z ⟨x, μ⟩ + b + S • (1 : A) * D * (S⁻¹ • (1 : A)) := by
    have := covPathSum_stapleWord_true_sub_smul e W Z x μ ν
    rw [hT, ConjAct.smulOneHom_smul, sub_eq_iff_eq_add] at this
    rw [this]
    simp only [b, D, S]
    abel
  rw [hT', hT, stapleRow_sub_eq _ _ _ _ _ (smul_inv_one_mul_smul_one S)]
  refine (sqrt_trace_stapleRow_le τ htr hS hSi _ _ _).trans ?_
  have hD : √(τ (star D * D)).re ≤ h + κ * h := by
    simp only [D, PositiveLinearMap.sqrt_re_map_star_neg_mul_neg]
    exact (hadd _ _).trans (add_le_add h₄ ((hAd₄ _).trans (by gcongr)))
  have hb : √(τ (star b * b)).re ≤ κ * h := (hAd₁ _).trans (by gcongr)
  have hTx : √(τ (star (Z ⟨x, μ⟩ + b + D) * (Z ⟨x, μ⟩ + b + D))).re ≤ h + κ * h + (h + κ * h) :=
    (hadd _ _).trans (add_le_add ((hadd _ _).trans (add_le_add h₁ hb)) hD)
  have hε : 0 ≤ ε := (norm_nonneg _).trans hS
  have hh : 0 ≤ h := (Real.sqrt_nonneg _).trans h₁
  have k₁ := mul_nonneg hε hh
  have k₂ := mul_nonneg k₁ (sub_nonneg.2 hκ)
  calc _ ≤ ε * (h + κ * h + (h + κ * h) + (h + κ * h) + κ * h) := by gcongr
    _ ≤ 7 * κ ^ 2 * ε * h := by nlinarith

omit [PartialOrder A] [StarOrderedRing A] in
/-- **The staple along `-ν` is a conjugate of the inverse square**: from `x`, the transport around
`⟨x, μ⟩, ⟨x + e μ - e ν, ν⟩⁻¹, ⟨x - e ν, μ⟩⁻¹, ⟨x - e ν, ν⟩` is `V⁻¹ Q⁻¹ V`, `Q` the holonomy of
the square at `x - e ν` spanned by `μ` then `ν` and `V = U(x - e ν, ν)`. -/
theorem pathHolonomy_stapleWord_false_eq_conj {G : Type*} [Group G] (U : LatticeLink X ι → G)
    (x : X) (μ ν : ι) :
    pathHolonomy e U x (stapleWord μ ν false) = (U ⟨x - e ν, ν⟩)⁻¹ *
      (pathHolonomy e U (x - e ν) (stapleWord μ ν true))⁻¹ * U ⟨x - e ν, ν⟩ := by
  have s₁ : x + e μ - e ν - e μ = x - e ν := by abel
  have s₂ : x - e ν + e μ = x + e μ - e ν := by abel
  have s₃ : x + e μ - e ν + e ν - e μ = x := by abel
  simp only [stapleWord, pathHolonomy, stepTransport, stepTarget, ↓reduceIte, Bool.false_eq_true,
    Bool.not_false, Bool.not_true, s₁, s₂, s₃, mul_one, mul_inv_rev, inv_inv]
  group

/-- **The curvature row of the staple along `-ν`** (rs19 (R4-4) at the occurrence of `⟨x, μ⟩` in
the square at `x - e ν`, transpose `-Ad_V⁻¹`, `V = W(x - e ν, ν)`): the staple row
`(T′ S′ + S′⁻¹ T′) / 2 - [Z(x, μ), S′ - S′⁻¹] / 4` plus `Ad_V⁻¹ T_p Z` has trace seminorm at most
`7 κ² ε h`, if the holonomy `Q` of that square has `‖Q^{±1} - 1‖ ≤ ε`, `Ad_{W(x - e ν, μ)}`,
`Ad_V^{±1}` have trace-seminorm norm at most `κ ≥ 1`, and `Z` has trace seminorm at most `h` on
its four links. In the frame `Ad_V` the staple is the square read backwards from its third link
(`pathHolonomy_stapleWord_false_eq_conj`), and `stapleRow_sub_eq` applies with `b = 0`. -/
theorem sqrt_trace_stapleRow_false_add_le
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (Z : LatticeLink X ι → A) (x : X) (μ ν : ι) {κ ε h : ℝ} (hκ : 1 ≤ κ)
    (hQ : ‖pathHolonomy e W (x - e ν) (stapleWord μ ν true) • (1 : A) - 1‖ ≤ ε)
    (hQi : ‖(pathHolonomy e W (x - e ν) (stapleWord μ ν true))⁻¹ • (1 : A) - 1‖ ≤ ε)
    (hAd₁ : ∀ z : A, √(τ (star (ConjAct.smulOneHom A (W ⟨x - e ν, μ⟩) • z) *
      (ConjAct.smulOneHom A (W ⟨x - e ν, μ⟩) • z))).re ≤ κ * √(τ (star z * z)).re)
    (hAd₄ : ∀ z : A, √(τ (star (ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩) • z) *
      (ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩) • z))).re ≤ κ * √(τ (star z * z)).re)
    (hAd₄i : ∀ z : A, √(τ (star (ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ • z) *
      (ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ • z))).re ≤ κ * √(τ (star z * z)).re)
    (h₁ : √(τ (star (Z ⟨x - e ν, μ⟩) * Z ⟨x - e ν, μ⟩)).re ≤ h)
    (h₂ : √(τ (star (Z ⟨x + e μ - e ν, ν⟩) * Z ⟨x + e μ - e ν, ν⟩)).re ≤ h)
    (h₃ : √(τ (star (Z ⟨x, μ⟩) * Z ⟨x, μ⟩)).re ≤ h)
    (h₄ : √(τ (star (Z ⟨x - e ν, ν⟩) * Z ⟨x - e ν, ν⟩)).re ≤ h) :
    √(τ (star ((2 : ℂ)⁻¹ • (covPathSum e W Z x (stapleWord μ ν false) *
          (pathHolonomy e W x (stapleWord μ ν false) • (1 : A)) +
        (pathHolonomy e W x (stapleWord μ ν false))⁻¹ • (1 : A) *
          covPathSum e W Z x (stapleWord μ ν false)) -
        (4 : ℂ)⁻¹ • (Z ⟨x, μ⟩ * (pathHolonomy e W x (stapleWord μ ν false) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν false))⁻¹ • (1 : A)) -
          (pathHolonomy e W x (stapleWord μ ν false) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν false))⁻¹ • (1 : A)) * Z ⟨x, μ⟩) +
        ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ • covariantSquareCurl e W Z (x - e ν) μ ν) *
      ((2 : ℂ)⁻¹ • (covPathSum e W Z x (stapleWord μ ν false) *
          (pathHolonomy e W x (stapleWord μ ν false) • (1 : A)) +
        (pathHolonomy e W x (stapleWord μ ν false))⁻¹ • (1 : A) *
          covPathSum e W Z x (stapleWord μ ν false)) -
        (4 : ℂ)⁻¹ • (Z ⟨x, μ⟩ * (pathHolonomy e W x (stapleWord μ ν false) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν false))⁻¹ • (1 : A)) -
          (pathHolonomy e W x (stapleWord μ ν false) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν false))⁻¹ • (1 : A)) * Z ⟨x, μ⟩) +
        ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ • covariantSquareCurl e W Z (x - e ν) μ ν))).re ≤
      7 * κ ^ 2 * ε * h := by
  have hadd := τ.sqrt_re_map_star_add_mul_add_le
  set V := W ⟨x - e ν, ν⟩
  set Q := pathHolonomy e W (x - e ν) (stapleWord μ ν true)
  set g := ConjAct.smulOneHom A V⁻¹
  set a₀ := ConjAct.smulOneHom A V • Z ⟨x, μ⟩
  set c₀ := Z ⟨x - e ν, ν⟩ - Z ⟨x - e ν, μ⟩ -
    ConjAct.smulOneHom A (W ⟨x - e ν, μ⟩) • Z ⟨x + e μ - e ν, ν⟩
  have s₁ : x - e ν + e μ = x + e μ - e ν := by abel
  have s₂ : x - e ν + e ν = x := by abel
  have hTy : covariantSquareCurl e W Z (x - e ν) μ ν = -(a₀ + c₀) := by
    rw [covariantSquareCurl_apply_smul, s₁, s₂]
    simp only [a₀, c₀, V]
    abel
  have hgg (z : A) : g • ConjAct.smulOneHom A V • z = z := by
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hconj (k : Γ) : (V⁻¹ * k * V) • (1 : A) = g • (k • (1 : A)) := by
    rw [ConjAct.smulOneHom_smul, inv_inv, mul_smul, mul_smul, mul_assoc, smul_one_mul,
      smul_one_mul]
  have hS' := pathHolonomy_stapleWord_false_eq_conj e W x μ ν
  have hp : pathHolonomy e W x (stapleWord μ ν false) • (1 : A) = g • (Q⁻¹ • (1 : A)) := by
    rw [hS', hconj]
  have hq : (pathHolonomy e W x (stapleWord μ ν false))⁻¹ • (1 : A) = g • (Q • (1 : A)) := by
    rw [hS', show (V⁻¹ * Q⁻¹ * V)⁻¹ = V⁻¹ * Q * V by group, hconj]
  have hZ : Z ⟨x, μ⟩ = g • a₀ := (hgg _).symm
  have hT' : covPathSum e W Z x (stapleWord μ ν false) =
      g • (a₀ + Q⁻¹ • (1 : A) * c₀ * (Q • (1 : A))) := by
    have h : covPathSum e W Z x (stapleWord μ ν false) =
        ConjAct.smulOneHom A (pathHolonomy e W x (stapleWord μ ν false)) • (g • c₀) - g • c₀ -
          g • -(a₀ + c₀) := by
      have h := covPathSum_stapleWord_false_add_smul e W Z x μ ν
      rw [hTy] at h
      exact eq_sub_of_add_eq h
    rw [h, ConjAct.smulOneHom_smul (pathHolonomy e W x (stapleWord μ ν false)), hp, hq, smul_add,
      smul_mul', smul_mul']
    simp only [smul_neg, smul_add]
    abel
  have hqp : Q • (1 : A) * (Q⁻¹ • (1 : A)) = 1 := by simp
  rw [hT', hp, hq, hZ, hTy, smul_stapleRow_add_eq g _ _ a₀ c₀ hqp]
  refine (hAd₄i _).trans ?_
  have hε : 0 ≤ ε := (norm_nonneg _).trans hQ
  have hh : 0 ≤ h := (Real.sqrt_nonneg _).trans h₁
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hc : √(τ (star c₀ * c₀)).re ≤ h + h + κ * h :=
    (τ.sqrt_re_map_star_sub_mul_sub_le _ _).trans (add_le_add
      ((τ.sqrt_re_map_star_sub_mul_sub_le _ _).trans (add_le_add h₄ h₁))
      ((hAd₁ _).trans (by gcongr)))
  have ha : √(τ (star a₀ * a₀)).re ≤ κ * h := (hAd₄ _).trans (by gcongr)
  have hT : √(τ (star (a₀ + 0 + c₀) * (a₀ + 0 + c₀))).re ≤ κ * h + (h + h + κ * h) := by
    rw [add_zero]
    exact (hadd _ _).trans (add_le_add ha hc)
  have h0 : √(τ (star (0 : A) * 0)).re = 0 := by simp
  have k₁ := mul_nonneg (mul_nonneg hε hh) hκ0
  have k₂ := mul_nonneg k₁ (sub_nonneg.2 hκ)
  calc _ ≤ κ * (ε * (√(τ (star (a₀ + 0 + c₀) * (a₀ + 0 + c₀))).re + √(τ (star c₀ * c₀)).re +
          √(τ (star (0 : A) * 0)).re)) := by
        gcongr
        exact sqrt_trace_stapleRow_le τ htr hQi hQ _ _ _
    _ ≤ κ * (ε * (κ * h + (h + h + κ * h) + (h + h + κ * h) + 0)) := by
        rw [h0]
        gcongr
    _ ≤ 7 * κ ^ 2 * ε * h := by nlinarith

end Staple

/-! ### The curvature row of the Hessian at a link -/

section Row

variable [AddCommGroup X] (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A]
  [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ) [Fintype ι] [LinearOrder ι]

/-- **The curvature row of the Hessian at a link, exactly** (rs19 (R4-6) polarised at the link
`l = ⟨x, μ⟩`): the Hessian at the background minus `D⋆D` (`B = curlAdjointCurl`), i.e.
`F₁ Z - (i / 2) [Z(l), J₀(l)]` (`fderiv_fderiv_wilsonActionC_zero_apply_eq`, with `π = id`), is
`ξ⁻³ ∑_ν (Y₊ + Y₋)`: on the staple along `±ν`, with transport `S` and covariant linearised
transport `T′`, the staple row `(T′ S + S⁻¹ T′) / 2 - [Z(l), S - S⁻¹] / 4` minus the transposed
curl `T_p Z` (along `+ν`) or plus `Ad_{W(x - e ν, ν)}⁻¹ T_p Z` (along `-ν`). -/
theorem fderiv_currentRemainder_sub_commutator_eq [Finite X] (ξ : ℝ) (Z : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    fderiv ℂ (fun Z ↦ currentRemainder e (ContinuousLinearMap.id ℂ A) W ξ Z l) 0 Z -
        (I / 2) • (Z l * current e (ContinuousLinearMap.id ℂ A) ξ W l -
          current e (ContinuousLinearMap.id ℂ A) ξ W l * Z l) =
      (ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, ((2 : ℂ)⁻¹ •
          (covPathSum e W Z l.site (stapleWord l.dir ν b) *
              (pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A)) +
            (pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) *
              covPathSum e W Z l.site (stapleWord l.dir ν b)) -
          (4 : ℂ)⁻¹ • (Z l * (pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) -
              (pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A)) -
            (pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) -
              (pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A)) * Z l) -
          if b then covariantSquareCurl e W Z l.site l.dir ν else
            -(ConjAct.smulOneHom A (W ⟨l.site - e ν, ν⟩)⁻¹ •
              covariantSquareCurl e W Z (l.site - e ν) l.dir ν)) := by
  have hB := curlAdjointCurl_add_fderiv_currentRemainder_eq e W (ContinuousLinearMap.id ℂ A) ξ Z l
  rw [← eq_sub_iff_add_eq'] at hB
  rw [hB, curlAdjointCurl_eq_smul]
  simp only [current, unitsImPart, ContinuousLinearMap.id_apply]
  refine (sum_stapleRow_eq _ (Z l)
    (fun ν b ↦ covPathSum e W Z l.site (stapleWord l.dir ν b))
    (fun ν b ↦ pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A))
    (fun ν b ↦ (pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A))
    (fun ν ↦ covariantSquareCurl e W Z l.site l.dir ν -
      (ConjAct.smulOneHom A (W ⟨l.site - e ν, ν⟩))⁻¹ •
        covariantSquareCurl e W Z (l.site - e ν) l.dir ν)).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, map_inv]
  abel

/-- **rs19 (R4-4), the curvature row of the Wilson Hessian at a background, in the trace
seminorm**: at the link `l = ⟨x, μ⟩`, the Hessian of the holomorphic Wilson action at `W` minus
`D⋆D` (`F₁ Z - (i / 2) [Z(l), J₀(l)]`, `fderiv_fderiv_wilsonActionC_zero_apply_eq` with
`π = id`) has `‖·‖_τ = √(Re τ (·⋆ ·))` at most `14 (d - 1) κ² ε h / |ξ|³` (`d = card ι`), if on
every square incident to `l` (at `y = x` and `y = x - e ν`, spanned by `μ` then `ν`, `ν ≠ μ`) the
holonomy `P` has `‖P^{±1} - 1‖ ≤ ε`, `Ad_{W(y, μ)}^{±1}`, `Ad_{W(y, ν)}^{±1}` have
trace-seminorm norm at most `κ ≥ 1`, and `Z` has `‖Z(l′)‖_τ ≤ h` on the links `l′` of the square.
Each of the `2 (d - 1)` occurrences costs `7 κ² ε h` (`sqrt_trace_stapleRow_true_sub_le`,
`sqrt_trace_stapleRow_false_add_le`); the staples along `μ` itself vanish. -/
theorem sqrt_trace_fderiv_currentRemainder_sub_commutator_le [Finite X] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (ξ : ℝ)
    (Z : LatticeLink X ι → A) (l : LatticeLink X ι) {κ ε h : ℝ} (hκ : 1 ≤ κ)
    (hP : ∀ ν, ν ≠ l.dir → ∀ y ∈ ({l.site, l.site - e ν} : Set X),
      ‖pathHolonomy e W y (stapleWord l.dir ν true) • (1 : A) - 1‖ ≤ ε ∧
        ‖(pathHolonomy e W y (stapleWord l.dir ν true))⁻¹ • (1 : A) - 1‖ ≤ ε)
    (hAd : ∀ ν, ν ≠ l.dir → ∀ y ∈ ({l.site, l.site - e ν} : Set X), ∀ j ∈ ({l.dir, ν} : Set ι),
      ∀ z : A, √(τ (star (ConjAct.smulOneHom A (W ⟨y, j⟩) • z) *
          (ConjAct.smulOneHom A (W ⟨y, j⟩) • z))).re ≤ κ * √(τ (star z * z)).re ∧
        √(τ (star (ConjAct.smulOneHom A (W ⟨y, j⟩)⁻¹ • z) *
          (ConjAct.smulOneHom A (W ⟨y, j⟩)⁻¹ • z))).re ≤ κ * √(τ (star z * z)).re)
    (hZ : ∀ ν, ν ≠ l.dir → ∀ y ∈ ({l.site, l.site - e ν} : Set X),
      ∀ l' ∈ ({⟨y, l.dir⟩, ⟨y + e l.dir, ν⟩, ⟨y + e ν, l.dir⟩, ⟨y, ν⟩} : Set (LatticeLink X ι)),
        √(τ (star (Z l') * Z l')).re ≤ h) :
    √(τ (star (fderiv ℂ (fun Z ↦ currentRemainder e (ContinuousLinearMap.id ℂ A) W ξ Z l) 0 Z -
          (I / 2) • (Z l * current e (ContinuousLinearMap.id ℂ A) ξ W l -
            current e (ContinuousLinearMap.id ℂ A) ξ W l * Z l)) *
        (fderiv ℂ (fun Z ↦ currentRemainder e (ContinuousLinearMap.id ℂ A) W ξ Z l) 0 Z -
          (I / 2) • (Z l * current e (ContinuousLinearMap.id ℂ A) ξ W l -
            current e (ContinuousLinearMap.id ℂ A) ξ W l * Z l)))).re ≤
      14 * (Fintype.card ι - 1) * κ ^ 2 * ε * h / |ξ| ^ 3 := by
  have hadd := τ.sqrt_re_map_star_add_mul_add_le
  obtain ⟨x, μ⟩ := l
  rw [fderiv_currentRemainder_sub_commutator_eq, PositiveLinearMap.sqrt_re_map_star_smul_mul_smul]
  set C := 14 * κ ^ 2 * ε * h
  have hterm : ∀ ν, √(τ (star (∑ b : Bool, ((2 : ℂ)⁻¹ •
        (covPathSum e W Z x (stapleWord μ ν b) * (pathHolonomy e W x (stapleWord μ ν b) • (1 : A)) +
          (pathHolonomy e W x (stapleWord μ ν b))⁻¹ • (1 : A) *
            covPathSum e W Z x (stapleWord μ ν b)) -
        (4 : ℂ)⁻¹ • (Z ⟨x, μ⟩ * (pathHolonomy e W x (stapleWord μ ν b) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν b))⁻¹ • (1 : A)) -
          (pathHolonomy e W x (stapleWord μ ν b) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν b))⁻¹ • (1 : A)) * Z ⟨x, μ⟩) -
        if b then covariantSquareCurl e W Z x μ ν else
          -(ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ •
            covariantSquareCurl e W Z (x - e ν) μ ν))) * (∑ b : Bool, ((2 : ℂ)⁻¹ •
        (covPathSum e W Z x (stapleWord μ ν b) * (pathHolonomy e W x (stapleWord μ ν b) • (1 : A)) +
          (pathHolonomy e W x (stapleWord μ ν b))⁻¹ • (1 : A) *
            covPathSum e W Z x (stapleWord μ ν b)) -
        (4 : ℂ)⁻¹ • (Z ⟨x, μ⟩ * (pathHolonomy e W x (stapleWord μ ν b) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν b))⁻¹ • (1 : A)) -
          (pathHolonomy e W x (stapleWord μ ν b) • (1 : A) -
            (pathHolonomy e W x (stapleWord μ ν b))⁻¹ • (1 : A)) * Z ⟨x, μ⟩) -
        if b then covariantSquareCurl e W Z x μ ν else
          -(ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ •
            covariantSquareCurl e W Z (x - e ν) μ ν))))).re ≤ C - if ν = μ then C else 0 := by
    intro ν
    by_cases hν : ν = μ
    · subst hν
      simp [pathHolonomy_stapleWord_self, covPathSum_stapleWord_self_smul]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hν, sub_zero,
      sub_neg_eq_add]
    have hx : x ∈ ({x, x - e ν} : Set X) := by simp
    have hy : x - e ν ∈ ({x, x - e ν} : Set X) := by simp
    have hμ : μ ∈ ({μ, ν} : Set ι) := by simp
    have hν' : ν ∈ ({μ, ν} : Set ι) := by simp
    have s₁ : x - e ν + e μ = x + e μ - e ν := by abel
    have s₂ : x - e ν + e ν = x := by abel
    have h₁ := hZ ν hν x hx ⟨x, μ⟩ (by simp)
    have h₂ := hZ ν hν x hx ⟨x + e μ, ν⟩ (by simp)
    have h₃ := hZ ν hν x hx ⟨x + e ν, μ⟩ (by simp)
    have h₄ := hZ ν hν x hx ⟨x, ν⟩ (by simp)
    have k₁ := hZ ν hν (x - e ν) hy ⟨x - e ν, μ⟩ (by simp)
    have k₂ := hZ ν hν (x - e ν) hy ⟨x - e ν + e μ, ν⟩ (by simp)
    have k₄ := hZ ν hν (x - e ν) hy ⟨x - e ν, ν⟩ (by simp)
    rw [s₁] at k₂
    have ht := sqrt_trace_stapleRow_true_sub_le e W τ htr Z x μ ν hκ
      (hP ν hν x hx).1 (hP ν hν x hx).2 (fun z ↦ (hAd ν hν x hx μ hμ z).1)
      (fun z ↦ (hAd ν hν x hx ν hν' z).1) h₁ h₂ h₃ h₄
    have hf := sqrt_trace_stapleRow_false_add_le e W τ htr Z x μ ν hκ
      (hP ν hν (x - e ν) hy).1 (hP ν hν (x - e ν) hy).2
      (fun z ↦ (hAd ν hν (x - e ν) hy μ hμ z).1) (fun z ↦ (hAd ν hν (x - e ν) hy ν hν' z).1)
      (fun z ↦ (hAd ν hν (x - e ν) hy ν hν' z).2) k₁ k₂ h₁ k₄
    refine (hadd _ _).trans ?_
    simp only [C]
    linarith
  refine mul_le_mul_of_nonneg_left ((Finset.le_sum_of_subadditive
    (fun z : A ↦ √(τ (star z * z)).re) (by simp) hadd _ _).trans (Finset.sum_le_sum
      fun ν _ ↦ hterm ν)) (abs_nonneg _) |>.trans (le_of_eq ?_)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, abs_inv, abs_pow, C]
  field_simp

/-- **Reduction of rs19 (R4-4) to a contraction `π`**: at fine spacing `η > 0` (`ξ = η`,
increments `Z = η Y`), for a projection `π` contracting the trace seminorm (at the
trace-orthogonal projection onto `𝔤^c`:
`sqrt_trace_starProjection_fderiv_currentRemainder_sub_commutator_le_spacing`), the row at `l`
of `Δ_U - D_U⋆ D_U` on `𝔤^c` (`π` of the row of `sqrt_trace_fderiv_currentRemainder_
sub_commutator_le`; it represents the Hessian minus `D⋆D` on `𝔤`-valued directions,
`fderiv_fderiv_wilsonActionC_sub_curlAdjointCurl_eq`) has
`‖·‖_τ ≤ 14 (d - 1) κ² ε η⁻² h`, `h ≥ max_{e ∈ S_b} ‖Y(e)‖_τ` over the links of the squares
incident to `l`, under (R4-3) on those squares. -/
theorem sqrt_trace_proj_fderiv_currentRemainder_sub_commutator_le_spacing [Finite X]
    [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (π : A →L[ℂ] A)
    (hπ : ∀ z : A, √(τ (star (π z) * π z)).re ≤ √(τ (star z * z)).re) {η : ℝ} (hη : 0 < η)
    (Y : LatticeLink X ι → A) (l : LatticeLink X ι) {κ ε h : ℝ} (hκ : 1 ≤ κ)
    (hP : ∀ ν, ν ≠ l.dir → ∀ y ∈ ({l.site, l.site - e ν} : Set X),
      ‖pathHolonomy e W y (stapleWord l.dir ν true) • (1 : A) - 1‖ ≤ ε ∧
        ‖(pathHolonomy e W y (stapleWord l.dir ν true))⁻¹ • (1 : A) - 1‖ ≤ ε)
    (hAd : ∀ ν, ν ≠ l.dir → ∀ y ∈ ({l.site, l.site - e ν} : Set X), ∀ j ∈ ({l.dir, ν} : Set ι),
      ∀ z : A, √(τ (star (ConjAct.smulOneHom A (W ⟨y, j⟩) • z) *
          (ConjAct.smulOneHom A (W ⟨y, j⟩) • z))).re ≤ κ * √(τ (star z * z)).re ∧
        √(τ (star (ConjAct.smulOneHom A (W ⟨y, j⟩)⁻¹ • z) *
          (ConjAct.smulOneHom A (W ⟨y, j⟩)⁻¹ • z))).re ≤ κ * √(τ (star z * z)).re)
    (hY : ∀ ν, ν ≠ l.dir → ∀ y ∈ ({l.site, l.site - e ν} : Set X),
      ∀ l' ∈ ({⟨y, l.dir⟩, ⟨y + e l.dir, ν⟩, ⟨y + e ν, l.dir⟩, ⟨y, ν⟩} : Set (LatticeLink X ι)),
        √(τ (star (Y l') * Y l')).re ≤ h) :
    √(τ (star (π (fderiv ℂ (fun Z ↦ currentRemainder e (ContinuousLinearMap.id ℂ A) W η Z l) 0
            (η • Y) - (I / 2) • ((η • Y) l * current e (ContinuousLinearMap.id ℂ A) η W l -
              current e (ContinuousLinearMap.id ℂ A) η W l * (η • Y) l))) *
        π (fderiv ℂ (fun Z ↦ currentRemainder e (ContinuousLinearMap.id ℂ A) W η Z l) 0
            (η • Y) - (I / 2) • ((η • Y) l * current e (ContinuousLinearMap.id ℂ A) η W l -
              current e (ContinuousLinearMap.id ℂ A) η W l * (η • Y) l)))).re ≤
      14 * (Fintype.card ι - 1) * κ ^ 2 * ε / η ^ 2 * h := by
  refine (hπ _).trans ((sqrt_trace_fderiv_currentRemainder_sub_commutator_le e W τ htr
    η (η • Y) l (h := η * h) hκ hP hAd fun ν hν y hy l' hl' ↦ ?_).trans (le_of_eq ?_))
  · rw [Pi.smul_apply, PositiveLinearMap.sqrt_re_map_star_smul_mul_smul, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left (hY ν hν y hy l' hl') hη.le
  · rw [abs_of_pos hη]
    field_simp

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **rs19 (R4-4) as printed**: at fine spacing `η > 0` (`ξ = η`, increments `Z = η Y`), for a
closed subgroup `G` of the unitaries and `π` the trace-orthogonal projection onto
`𝔤^c = Unitary.complexLieAlgebra G hG` (`PositiveLinearMap.starProjection`, faithful `τ`, finite
dimension), the row at `l` of `Δ_U - D_U⋆ D_U` on `𝔤^c` has
`‖·‖_τ ≤ 14 (d - 1) κ² ε η⁻² h`, `h ≥ max_{e ∈ S_b} ‖Y(e)‖_τ` over the links of the squares
incident to `l`, under (R4-3) on those squares. -/
theorem sqrt_trace_starProjection_fderiv_currentRemainder_sub_commutator_le_spacing [Finite X]
    [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A] [Nontrivial A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a)) (hf : ∀ a, τ (star a * a) = 0 → a = 0)
    (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A))) {η : ℝ} (hη : 0 < η)
    (Y : LatticeLink X ι → A) (l : LatticeLink X ι) {κ ε h : ℝ} (hκ : 1 ≤ κ)
    (hP : ∀ ν, ν ≠ l.dir → ∀ y ∈ ({l.site, l.site - e ν} : Set X),
      ‖pathHolonomy e W y (stapleWord l.dir ν true) • (1 : A) - 1‖ ≤ ε ∧
        ‖(pathHolonomy e W y (stapleWord l.dir ν true))⁻¹ • (1 : A) - 1‖ ≤ ε)
    (hAd : ∀ ν, ν ≠ l.dir → ∀ y ∈ ({l.site, l.site - e ν} : Set X), ∀ j ∈ ({l.dir, ν} : Set ι),
      ∀ z : A, √(τ (star (ConjAct.smulOneHom A (W ⟨y, j⟩) • z) *
          (ConjAct.smulOneHom A (W ⟨y, j⟩) • z))).re ≤ κ * √(τ (star z * z)).re ∧
        √(τ (star (ConjAct.smulOneHom A (W ⟨y, j⟩)⁻¹ • z) *
          (ConjAct.smulOneHom A (W ⟨y, j⟩)⁻¹ • z))).re ≤ κ * √(τ (star z * z)).re)
    (hY : ∀ ν, ν ≠ l.dir → ∀ y ∈ ({l.site, l.site - e ν} : Set X),
      ∀ l' ∈ ({⟨y, l.dir⟩, ⟨y + e l.dir, ν⟩, ⟨y + e ν, l.dir⟩, ⟨y, ν⟩} : Set (LatticeLink X ι)),
        √(τ (star (Y l') * Y l')).re ≤ h) :
    √(τ (star (τ.starProjection hf (Unitary.complexLieAlgebra G hG).toSubmodule
            (fderiv ℂ (fun Z ↦ currentRemainder e (ContinuousLinearMap.id ℂ A) W η Z l) 0
              (η • Y) - (I / 2) • ((η • Y) l * current e (ContinuousLinearMap.id ℂ A) η W l -
                current e (ContinuousLinearMap.id ℂ A) η W l * (η • Y) l))) *
        τ.starProjection hf (Unitary.complexLieAlgebra G hG).toSubmodule
            (fderiv ℂ (fun Z ↦ currentRemainder e (ContinuousLinearMap.id ℂ A) W η Z l) 0
              (η • Y) - (I / 2) • ((η • Y) l * current e (ContinuousLinearMap.id ℂ A) η W l -
                current e (ContinuousLinearMap.id ℂ A) η W l * (η • Y) l)))).re ≤
      14 * (Fintype.card ι - 1) * κ ^ 2 * ε / η ^ 2 * h :=
  sqrt_trace_proj_fderiv_currentRemainder_sub_commutator_le_spacing e W τ htr _
    (PositiveLinearMap.sqrt_re_map_star_starProjection_le hf _) hη Y l hκ hP hAd hY

omit [LinearOrder ι] in
/-- **Witness of the conjugation hypothesis**: at a unitary background the conjugations are
isometries of the trace seminorm (`κ = 1` in
`sqrt_trace_fderiv_currentRemainder_sub_commutator_le`), for any trace. -/
theorem sqrt_trace_smulOneHom_unitary_smul [PartialOrder A] (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (u : unitary A) (z : A) :
    √(τ (star (ConjAct.smulOneHom A u • z) * (ConjAct.smulOneHom A u • z))).re =
      √(τ (star z * z)).re := by
  rw [ConjAct.smulOneHom_unitary_smul, τ.map_star_unitary_conj_mul htr u.2]

end Row

/-! ### The row represents the Hessian minus `D⋆D` -/

section Identification

variable [AddCommGroup X] [Fintype X] (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A]
  [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ) [Fintype ι] [LinearOrder ι]

open PositiveContinuousLinearMap in
/-- **The curvature row is the operator of `Δ_U - D_U⋆ D_U` on `𝔤`-valued directions**: for a
trace `τ`, `ξ ≠ 0`, a projection `π` self-transpose on a subspace `𝔤` (`τ (x π z) = τ (x z)`,
`x ∈ 𝔤`; the trace-orthogonal projection onto a star-closed `𝔤`,
`PositiveLinearMap.map_mul_starProjection`) and `𝔤`-valued `h`, the Hessian of the holomorphic
Wilson action at `W` minus the curl-curl form is `ξ³ ∑_l τ (h(l) π(row(l)))`,
`row = F₁ Z - (i / 2) [Z, J₀]` at `π = id` (rs19 (R5-4),
`fderiv_fderiv_wilsonActionC_zero_apply_eq`, all directions at `π = id`). -/
theorem fderiv_fderiv_wilsonActionC_sub_curlAdjointCurl_eq [Nontrivial A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {ξ : ℝ} (hξ : ξ ≠ 0) (π : A →L[ℂ] A)
    {𝔤 : Submodule ℂ A} (hτπ : ∀ x ∈ 𝔤, ∀ z, τ (x * π z) = τ (x * z))
    (Z h : LatticeLink X ι → A) (hh : ∀ l, h l ∈ 𝔤) :
    fderiv ℂ (fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W)) 0 Z h -
        (ξ : ℂ) ^ 3 * ∑ l, τ (h l * curlAdjointCurl e W ξ Z l) =
      (ξ : ℂ) ^ 3 * ∑ l, τ (h l * π (fderiv ℂ (fun Z ↦
          currentRemainder e (ContinuousLinearMap.id ℂ A) W ξ Z l) 0 Z -
        (I / 2) • (Z l * current e (ContinuousLinearMap.id ℂ A) ξ W l -
          current e (ContinuousLinearMap.id ℂ A) ξ W l * Z l))) := by
  rw [fderiv_fderiv_wilsonActionC_zero_apply_eq e (ContinuousLinearMap.id ℂ A) W τ hτ hξ ⊤
    (fun _ _ _ _ _ _ ↦ rfl) Submodule.mem_top Submodule.mem_top, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hτπ _ (hh l), add_sub_assoc, mul_add, map_add, add_sub_cancel_left]

attribute [local instance 100] LieRing.ofAssociativeRing in
open PositiveContinuousLinearMap in
/-- **The curvature row on `𝔤^c` at its trace-orthogonal projection**: for a closed subgroup `G`
of the unitaries, `𝔤^c = Unitary.complexLieAlgebra G hG` and `π` the `τ`-orthogonal projection
onto it (`PositiveLinearMap.starProjection`, faithful trace `τ`, finite dimension), the Hessian
of the holomorphic Wilson action at `W` minus the curl-curl form on `𝔤^c`-valued `h` is
`ξ³ ∑_l τ (h(l) π(row(l)))`: `π` is self-transpose on the star-closed `𝔤^c`
(`PositiveLinearMap.map_mul_starProjection`, `Unitary.star_mem_complexLieAlgebra`). -/
theorem fderiv_fderiv_wilsonActionC_sub_curlAdjointCurl_eq_starProjection [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A] (τ : A →ₚ[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hf : ∀ a, τ (star a * a) = 0 → a = 0) {ξ : ℝ}
    (hξ : ξ ≠ 0) (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (Z h : LatticeLink X ι → A) (hh : ∀ l, h l ∈ Unitary.complexLieAlgebra G hG) :
    fderiv ℂ (fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W)) 0 Z h -
        (ξ : ℂ) ^ 3 * ∑ l, τ (h l * curlAdjointCurl e W ξ Z l) =
      (ξ : ℂ) ^ 3 * ∑ l, τ (h l * τ.starProjection hf (Unitary.complexLieAlgebra G hG).toSubmodule
        (fderiv ℂ (fun Z ↦ currentRemainder e (ContinuousLinearMap.id ℂ A) W ξ Z l) 0 Z -
          (I / 2) • (Z l * current e (ContinuousLinearMap.id ℂ A) ξ W l -
            current e (ContinuousLinearMap.id ℂ A) ξ W l * Z l))) :=
  fderiv_fderiv_wilsonActionC_sub_curlAdjointCurl_eq e W τ hτ hξ _
    (fun _ hx z ↦ PositiveLinearMap.map_mul_starProjection hf _
      (fun _ hy ↦ Unitary.star_mem_complexLieAlgebra hy) hx z) Z h hh

end Identification

end LatticeGauge
