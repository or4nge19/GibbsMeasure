/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurl

/-!
# The Wilson Hessian at a unitary background in curvature form

The exact plaquette form of the Hessian of the plaquette action at a background `W`
(rs19 (R4-5)–(R4-6), the derivation of T. Bałaban, CMP 99 (1985), 389, (3.10) with its `Re` and
`Im` made explicit). For a plaquette with edge values `u₁ = W(x, μ)`, `u₂ = W(x + e_μ, ν)`,
`u₃ = W(x + e_ν, μ)`, `u₄ = W(x, ν)`, holonomy `P = u₁ u₂ u₃⁻¹ u₄⁻¹`, and a self-adjoint field
`Y`, the four transported increments (R4-2) (`curlIncrements`) are
`a₁ = -Ad_{u₄} Y₃`, `a₂ = -Y₄`, `a₃ = Y₁`, `a₄ = Ad_{u₁} Y₂`; their sum is the covariant curl
`T_p Y` (`sum_curlIncrements`, `covariantSquareCurl`).

* `trace_expProdDeriv₂_unitaryConj_rotate`: inside a trace, the last two generators of the
  carrier's word (`backgroundGenerators`, `Ad_P a₁`, `Ad_P a₂`) rotate to the front: (R4-5).
* `backgroundHessian_eq_sum_curvature` (**rs19 (R4-6)**): for a cyclic, star-invariant `τ`,
  `H_W(Y) = ∑_p [τ((T_p Y)² R_p) + τ(K_p E_p)]`, `R_p = (P + P⋆)/2`, `E_p = (P - P⋆)/2`,
  `K_p = f″ - (T_p Y)² = ∑_{i<j} [a_i, a_j]` (`expProdDeriv₂_sub_sum_mul_sum_eq`): the flat
  part `τ((T_p Y)²)` and the curvature operator `Δ′_U` of CMP 99b (3.10).

**Elsewhere.** The row bound (R4-4) of the polarised `Δ_U - D_U⋆ D_U` in the trace norm, at any
background (complex included, the holomorphic continuation along `wilsonActionC`), and the
polarised (R4-6) at a link: `HessianCurvatureRow.lean`
(`sqrt_trace_proj_fderiv_currentRemainder_sub_commutator_le_spacing`,
`fderiv_currentRemainder_sub_commutator_eq`). The quadratic-form bound with the linearised
holonomy `C_p` is `abs_backgroundHessian_sub_sum_covariantCurlC_le`.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### Algebra of the second derivative -/

/-- `f″(0) - (∑ a)² = ∑_{i<j} [a_i, a_j]` for `f(t) = e^{t a₁} ⋯ e^{t aₘ}`, in recursive form. -/
theorem expProdDeriv₂_sub_sum_mul_sum_eq (x : A) (L : List A) :
    List.expProdDeriv₂ (x :: L) - (x :: L).sum * (x :: L).sum =
      (x * L.sum - L.sum * x) + (List.expProdDeriv₂ L - L.sum * L.sum) := by
  simp only [List.expProdDeriv₂, List.sum_cons]
  noncomm_ring

/-- For self-adjoint generators the commutator part `f″(0) - (∑ a)²` is skew-adjoint. -/
theorem star_expProdDeriv₂_sub_sum_mul_sum {L : List A} (hL : ∀ a ∈ L, IsSelfAdjoint a) :
    star (List.expProdDeriv₂ L - L.sum * L.sum) = -(List.expProdDeriv₂ L - L.sum * L.sum) := by
  induction L with
  | nil => simp [List.expProdDeriv₂]
  | cons x L ih =>
    have hx : star x = x := hL x (List.mem_cons_self ..)
    have hS : star L.sum = L.sum :=
      (isSelfAdjoint_list_sum fun a ha ↦ hL a (List.mem_cons_of_mem _ ha)).star_eq
    rw [expProdDeriv₂_sub_sum_mul_sum_eq, star_add,
      ih fun a ha ↦ hL a (List.mem_cons_of_mem _ ha), star_sub, star_mul, star_mul, hx, hS]
    abel

/-- **The cyclic rotation of (R4-5)**: inside a cyclic trace, the generators `Ad_P v₁`,
`Ad_P v₂` at the end of a word based at `P` rotate to the front:
`τ(f″[w₁, w₂, Ad_P v₁, Ad_P v₂] P) = τ(f″[v₁, v₂, w₁, w₂] P)`. -/
theorem trace_expProdDeriv₂_unitaryConj_rotate (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : unitary A) (w₁ w₂ v₁ v₂ : A) :
    τ (List.expProdDeriv₂ [w₁, w₂, unitaryConj P v₁, unitaryConj P v₂] * P) =
      τ (List.expProdDeriv₂ [v₁, v₂, w₁, w₂] * P) := by
  have hPP : star (P : A) * P = 1 := Unitary.coe_star_mul_self P
  have k (Z v : A) : τ (Z * unitaryConj P v * P) = τ (v * Z * P) := by
    rw [unitaryConj_apply, show Z * (P * v * star (P : A)) * P = Z * P * v by
      rw [mul_assoc, mul_assoc, mul_assoc, hPP, mul_one, ← mul_assoc]]
    rw [hτ (Z * P) v, mul_assoc]
  simp only [List.expProdDeriv₂, List.sum_cons, List.sum_nil, add_zero, mul_add, add_mul,
    map_add, k, mul_zero]
  ring

/-! ### The four transported increments of a plaquette -/

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The four transported increments of a plaquette** (rs19 (R4-2)):
`a₁ = -Ad_{u₄} Y(x + e_ν, μ)`, `a₂ = -Y(x, ν)`, `a₃ = Y(x, μ)`, `a₄ = Ad_{u₁} Y(x + e_μ, ν)`,
`u₁ = W(x, μ)`, `u₄ = W(x, ν)`, for `p = (x, μ, ν)`; their sum is the covariant curl
(`sum_curlIncrements`). -/
noncomputable def curlIncrements (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) : List A :=
  [-unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩), -(Y ⟨p.site, p.dir2⟩ : A),
    (Y ⟨p.site, p.dir1⟩ : A), unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩)]

theorem sum_curlIncrements (Y : LatticeLink X ι → selfAdjoint A) (p : LatticePlaquette X ι) :
    (curlIncrements e W Y p).sum =
      covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 := by
  simp only [curlIncrements, List.sum_cons, List.sum_nil, add_zero, covariantSquareCurl_apply]
  abel

theorem isSelfAdjoint_of_mem_curlIncrements (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) : ∀ a ∈ curlIncrements e W Y p, IsSelfAdjoint a := by
  simp only [curlIncrements, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl | rfl)
  · exact (isSelfAdjoint_unitaryConj _ (Y _).2).neg
  · exact (Y _).2.neg
  · exact (Y _).2
  · exact isSelfAdjoint_unitaryConj _ (Y _).2

/-- **The carrier's generators of a plaquette word in rotated form**: the generators of the word
`(μ, +), (ν, +), (μ, -), (ν, -)` (`backgroundGenerators`) are `i a₃, i a₄, i Ad_P a₁, i Ad_P a₂`
in terms of the increments (R4-2) and the holonomy `P` (`plaquetteHolonomy`). -/
theorem backgroundGenerators_squareWord_eq (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    backgroundGenerators e W Y p.site (squareWord p) =
      [(Y ⟨p.site, p.dir1⟩ : A), unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩),
        unitaryConj (plaquetteHolonomy e W p)
          (-unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩)),
        unitaryConj (plaquetteHolonomy e W p) (-(Y ⟨p.site, p.dir2⟩ : A))].map (I • ·) := by
  obtain ⟨x, μ, ν, h⟩ := p
  have hs₁ : x + e μ + e ν - e μ = x + e ν := by abel
  have hs₂ : x + e ν - e ν = x := by abel
  simp only [squareWord, backgroundGenerators, stepTarget, ↓reduceIte, Bool.false_eq_true,
    List.map_cons, List.map_nil, stepTransportDeriv, stepTransport, unitaryConj_I_smul, map_neg,
    hs₁, hs₂, plaquetteHolonomy, squareHolonomy, ← unitaryConj_mul_apply, List.cons.injEq,
    true_and, and_true]
  constructor <;> congr 1 <;> group

/-- **The Wilson Hessian at a unitary background in curvature form** (rs19 (R4-6); CMP 99b
(3.10)): for a cyclic, star-invariant `τ`, `H_W(Y) = ∑_p [τ((T_p Y)² R_p) + τ(K_p E_p)]`, with
`T_p Y` the covariant curl (`covariantSquareCurl`, the sum of the increments (R4-2)),
`R_p = (P + P⋆)/2`, `E_p = (P - P⋆)/2` for the plaquette holonomy `P`, and
`K_p = f″[a₁, …, a₄] - (T_p Y)² = ∑_{i<j} [a_i, a_j]` the commutator part. The cyclic rotation
of (R4-5) moves the generators of the last two edges to the front
(`trace_expProdDeriv₂_unitaryConj_rotate`); `(T_p Y)²` is self-adjoint and `K_p` skew-adjoint
(`star_expProdDeriv₂_sub_sum_mul_sum`), which selects `R_p` and `E_p`. At `P = 1` the second
term vanishes and the first is the flat `τ((T_p Y)²)`. -/
theorem backgroundHessian_eq_sum_curvature (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hτs : ∀ a, τ (star a) = τ a) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) :
    backgroundHessian e W τ P Y = ∑ p ∈ P,
      (τ (covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
          covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 *
          ((2 : ℝ)⁻¹ • (((plaquetteHolonomy e W p : unitary A) : A) +
            star ((plaquetteHolonomy e W p : unitary A) : A)))) +
        τ ((List.expProdDeriv₂ (curlIncrements e W Y p) -
            (curlIncrements e W Y p).sum * (curlIncrements e W Y p).sum) *
          ((2 : ℝ)⁻¹ • (((plaquetteHolonomy e W p : unitary A) : A) -
            star ((plaquetteHolonomy e W p : unitary A) : A))))) := by
  rw [backgroundHessian_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  set Q : unitary A := plaquetteHolonomy e W p with hQ
  set L := curlIncrements e W Y p with hL
  set T := covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 with hT
  -- the rotated word
  have hrot : -τ (List.expProdDeriv₂ (backgroundGenerators e W Y p.site (squareWord p)) * Q) =
      τ (List.expProdDeriv₂ L * Q) := by
    rw [backgroundGenerators_squareWord_eq, expProdDeriv₂_map_I_smul, neg_mul, map_neg, neg_neg,
      trace_expProdDeriv₂_unitaryConj_rotate τ hτ]
    rfl
  rw [hrot]
  have hLs : L.sum = T := sum_curlIncrements e W Y p
  have hTs : star T = T := by
    rw [← hLs]
    exact (isSelfAdjoint_list_sum (isSelfAdjoint_of_mem_curlIncrements e W Y p)).star_eq
  have hK := star_expProdDeriv₂_sub_sum_mul_sum (isSelfAdjoint_of_mem_curlIncrements e W Y p)
  set K := List.expProdDeriv₂ L - L.sum * L.sum with hK_def
  -- the symmetrisations
  have hR : τ (T * T * ((2 : ℝ)⁻¹ • ((Q : A) + star (Q : A)))) = τ (T * T * Q) := by
    have h : τ (T * T * star (Q : A)) = τ (T * T * Q) := by
      rw [← hτs, star_mul, star_star, star_mul, hTs, hτ]
    rw [mul_smul_comm, map_smul, mul_add, map_add, h, smul_eq_mul]
    ring
  have hE : τ (K * ((2 : ℝ)⁻¹ • ((Q : A) - star (Q : A)))) = τ (K * Q) := by
    have h : τ (K * star (Q : A)) = -τ (K * Q) := by
      rw [← hτs, star_mul, star_star, hK, mul_neg, map_neg, hτ]
    rw [mul_smul_comm, map_smul, mul_sub, map_sub, h, smul_eq_mul]
    ring
  rw [hR, hE, ← map_add, ← add_mul, hK_def, hLs]
  congr 2
  abel

end LatticeGauge
