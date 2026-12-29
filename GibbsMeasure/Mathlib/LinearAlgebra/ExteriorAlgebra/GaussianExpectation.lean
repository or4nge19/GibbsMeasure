/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.HalfSlab
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PartialBerezinNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEven

/-!
# The weighted Gaussian partial integral on even elements

Integrate out generator pairs `ψₜ = e (t, 0)`, `ψ̄ₜ = e (t, 1)` of `κ ×ₗ Fin 2 → ℂ` against the
normalized weighted identity Gaussian, keeping external generators `N`:

`gaussianPartialIntegral ν x = ∏ₜ νₜ⁻¹ ∫_P exp (-∑ₜ νₜ ψ̄ₜ ψₜ) x`.

* `CliffordAlgebra.mem_evenOdd_zero_of_involute_eq`: over a ring where `2` is invertible, the even
  elements are the fixed points of the grade involution.
* `ExteriorAlgebra.berezinPartial_involute`: `∫_P ∘ involute = (-1)^{#gen} • involute ∘ ∫_P`, so
  `ExteriorAlgebra.berezinPartial_mem_even`: with an even number of integration generators the
  partial integral of an even element is even.
* `ExteriorAlgebra.map_gaussianPartialIntegral`: naturality in the external generators,
  `f_* ∫ dμ_ν x = ∫ dμ_ν (id × f)_* x` (the identification of two tori on the external legs
  commutes with the fluctuation integral, [CV1, §5.4]).
* `ExteriorAlgebra.WeightedEven.gaussianIntegral`: the partial Gaussian integral as a linear map
  between the even Grassmann Banach algebras `WeightedEven` (weight `w_W` on every integration
  generator, `w` on the external ones), and `ExteriorAlgebra.WeightedEven.norm_gaussianIntegral_le`:
  it does not increase the weighted coefficient norm when `‖νₜ⁻¹‖ ≤ w_W²` (C9's weighted
  integration bound, FBM1 Proposition 5.1).

This is the additive, norm nonincreasing integration `ℐ` of
`SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum` for the fermion fluctuations of NLM1 §6.1. Its
factorization over disjoint sets of modes is not proved here.
-/

@[expose] public section

noncomputable section

open Module Matrix

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- **Even elements are the fixed points of the grade involution** when `2` is invertible. -/
theorem mem_evenOdd_zero_of_involute_eq [Invertible (2 : R)] {x : CliffordAlgebra Q}
    (h : involute x = x) : x ∈ evenOdd Q 0 := by
  have hx : x ∈ evenOdd Q 0 ⊔ evenOdd Q 1 := by
    rw [(evenOdd_isCompl Q).sup_eq_top]; exact Submodule.mem_top
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, involute_eq_of_mem_even hx₀, involute_eq_of_mem_odd hx₁] at h
  have h1 : -x₁ = x₁ := add_left_cancel h
  have h2 : (2 : R) • x₁ = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.1 h1
  have hx₁0 : x₁ = 0 := by
    rw [← one_smul R x₁, ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]
  simpa [hx₁0] using hx₀

end CliffordAlgebra

namespace ExteriorAlgebra

section Parity

variable {R P N I : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup N]
  [Module R N] [Fintype I] [LinearOrder I] (b : Basis I R P)

/-- **The partial integral and the grade involution**: `∫_P (involute x) = (-1)^{#I} • involute
(∫_P x)`. -/
theorem berezinPartial_involute (x : ExteriorAlgebra R (P × N)) :
    berezinPartial b (CliffordAlgebra.involute x) =
      (-1 : R) ^ Fintype.card I • CliffordAlgebra.involute (berezinPartial b x) := by
  have key : (berezinPartial b).comp (CliffordAlgebra.involute :
      ExteriorAlgebra R (P × N) →ₐ[R] _).toLinearMap =
      ((-1 : R) ^ Fintype.card I) • (CliffordAlgebra.involute :
        ExteriorAlgebra R N →ₐ[R] _).toLinearMap.comp (berezinPartial b) := by
    refine linearMap_ext_map_inl_mul_map_inr fun a c => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, LinearMap.smul_apply,
      berezinPartial_map_inl_mul_map_inr, map_smul]
    have ha := map_involute_iterate (LinearMap.inl R P N) 1 a
    have hc := map_involute_iterate (LinearMap.inr R P N) 1 c
    simp only [Function.iterate_one] at ha hc
    rw [← ha, ← hc, berezinPartial_map_inl_mul_map_inr, berezin_involute, smul_smul,
      mul_comm, ← smul_eq_mul, smul_assoc]
  exact LinearMap.congr_fun key x

variable [Invertible (2 : R)]

/-- **The partial integral of an even element is even** when the number of integration generators
is even. -/
theorem berezinPartial_mem_even (hI : Even (Fintype.card I)) {x : ExteriorAlgebra R (P × N)}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R (P × N))) :
    berezinPartial b x ∈ CliffordAlgebra.even (0 : QuadraticForm R N) := by
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
  refine CliffordAlgebra.mem_evenOdd_zero_of_involute_eq ?_
  have hx' : CliffordAlgebra.involute x = x := CliffordAlgebra.involute_eq_of_mem_even
    (by rwa [← CliffordAlgebra.even_toSubmodule])
  have h := berezinPartial_involute b x
  rw [hx', hI.neg_one_pow, one_smul] at h
  exact h.symm

end Parity

section Gaussian

variable {κ N : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]

/-- The **normalized weighted Gaussian partial integral**
`x ↦ ∏ₜ νₜ⁻¹ ∫_P exp (-∑ₜ νₜ ψ̄ₜ ψₜ) x` over the pairs of `κ ×ₗ Fin 2 → ℂ`. -/
def gaussianPartialIntegral (ν : κ → ℂˣ) :
    ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N) →ₗ[ℂ] ExteriorAlgebra ℂ N :=
  (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) • (berezinPartial (Pi.basisFun ℂ (κ ×ₗ Fin 2))).comp
    (LinearMap.mulLeft ℂ (map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N)
      (IsNilpotent.exp (gaussianForm (diagonal fun t ↦ (ν t : ℂ))))))

theorem gaussianPartialIntegral_apply (ν : κ → ℂˣ) (x : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    gaussianPartialIntegral ν x = (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) •
      berezinPartial (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N)
          (IsNilpotent.exp (gaussianForm (diagonal fun t ↦ (ν t : ℂ)))) * x) :=
  rfl

/-- **The Gaussian partial integral of an even element is even.** -/
theorem gaussianPartialIntegral_mem_even (ν : κ → ℂˣ)
    {x : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ ((κ ×ₗ Fin 2 → ℂ) × N))) :
    gaussianPartialIntegral ν x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ N) := by
  have hA : IsNilpotent (gaussianForm (diagonal fun t ↦ (ν t : ℂ))) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower _)
  have hG : CliffordAlgebra.involute (gaussianForm (diagonal fun t ↦ (ν t : ℂ))) =
      gaussianForm (diagonal fun t ↦ (ν t : ℂ)) := by
    simp only [gaussianForm, map_neg, map_sum, map_smul, map_mul, CliffordAlgebra.involute_ι,
      neg_mul_neg]
  have hE : CliffordAlgebra.involute (IsNilpotent.exp (gaussianForm
      (diagonal fun t ↦ (ν t : ℂ)))) = IsNilpotent.exp (gaussianForm
        (diagonal fun t ↦ (ν t : ℂ))) := by
    rw [IsNilpotent.map_exp hA, hG]
  have hmap : map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N)
      (IsNilpotent.exp (gaussianForm (diagonal fun t ↦ (ν t : ℂ)))) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) := by
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
    refine CliffordAlgebra.mem_evenOdd_zero_of_involute_eq ?_
    have h := map_involute_iterate (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N) 1
      (IsNilpotent.exp (gaussianForm (diagonal fun t ↦ (ν t : ℂ))))
    simp only [Function.iterate_one] at h
    rw [← h, hE]
  have hcard : Even (Fintype.card (κ ×ₗ Fin 2)) := ⟨Fintype.card κ, by simp; ring⟩
  rw [gaussianPartialIntegral_apply]
  exact Subalgebra.smul_mem _ (berezinPartial_mem_even _ hcard (Subalgebra.mul_mem _ hmap hx)) _

/-- **Naturality of the Gaussian partial integral in the external generators**: for a linear map
`f` of the external generators, `f_* ∫ dμ_ν x = ∫ dμ_ν (id × f)_* x`. -/
theorem map_gaussianPartialIntegral {N' : Type*} [AddCommGroup N'] [Module ℂ N'] (ν : κ → ℂˣ)
    (f : N →ₗ[ℂ] N') (x : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    map f (gaussianPartialIntegral ν x) =
      gaussianPartialIntegral ν (map ((LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap f) x) := by
  have hl : (LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap f ∘ₗ
      LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N = LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N' :=
    LinearMap.ext fun _ ↦ by simp
  rw [gaussianPartialIntegral_apply, gaussianPartialIntegral_apply, map_smul, map_berezinPartial,
    map_mul, ← AlgHom.comp_apply (map _) (map _), map_comp_map, hl]

end Gaussian

namespace WeightedEven

variable {κ N J : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N] [Fintype J]
  [LinearOrder J] (b₂ : Basis J ℂ N) (w : J → ℝ) (wW : ℝ) (ν : κ → ℂˣ)

/-- **The Gaussian partial integral between even Grassmann Banach algebras**: the even elements
of the Grassmann algebra of the pairs and the external generators, with the weight `w_W` on every
integration generator and `w` on the external ones, are integrated to the even elements of the
external Grassmann algebra. -/
def gaussianIntegral :
    WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) →ₗ[ℂ] WeightedEven b₂ w where
  toFun x := ⟨gaussianPartialIntegral ν (val _ _ x),
    gaussianPartialIntegral_mem_even ν (Subtype.property (p := fun y => y ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ ((κ ×ₗ Fin 2 → ℂ) × N))) x)⟩
  map_add' x y := Subtype.ext (by simp only [map_add]; rfl)
  map_smul' c x := Subtype.ext (by simp only [map_smul]; rfl)

omit [Fintype J] [LinearOrder J] in
theorem val_gaussianIntegral (x : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex
    toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :
    val b₂ w (gaussianIntegral b₂ w wW ν x) = gaussianPartialIntegral ν (val _ _ x) :=
  rfl

/-- **The Gaussian partial integral does not increase the weighted norm** (FBM1 Proposition 5.1)
if `‖νₜ⁻¹‖ ≤ w_W²` for every mode. -/
theorem norm_gaussianIntegral_le [Fact (∀ j, 0 < w j)]
    [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
    (hwW : 0 ≤ wW) (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2)
    (x : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :
    ‖gaussianIntegral b₂ w wW ν x‖ ≤ ‖x‖ := by
  rw [norm_def, norm_def, val_gaussianIntegral, gaussianPartialIntegral_apply]
  exact weightedCoeffNorm_smul_berezinPartial_exp_gaussianForm_diagonal_mul_le b₂
    (fun j => (Fact.out : ∀ j, 0 < w j) j |>.le) ν hwW hν _

end WeightedEven

end ExteriorAlgebra
