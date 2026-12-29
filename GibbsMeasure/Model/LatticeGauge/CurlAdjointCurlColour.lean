/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurl
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLaplacianCost
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColourConjRep
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointBasis
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointSpan

/-!
# The curl-curl at a background on the coordinates of an orthonormal basis

At the colour field `Ad W` of a unitary background, on the complex coordinates `v` of
`h(l) = ∑_a v(l, a) b_a` in a trace-orthonormal basis `b` of a stable real subspace, the
transported shift, the covariant curl `C` and `½ Cᴴ C` are the conjugations, the curls of the
squares and the curl-curl `D⋆ T h`. The full self-adjoint part gives the unrestricted identities.
-/

@[expose] public section

open Finset _root_.Matrix

namespace LatticeGauge.Multiscale

variable {X ι A κ : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [CStarAlgebra A]
  [Fintype κ] [DecidableEq κ]

/-- **`½ Cᴴ C` through the curls of the squares**, at every unitary colour field `U`:
`(½ Cᴴ C v)((y, μ), a) = ∑_ν ((C v)_{μ ν} - S_νᴴ (C v)_{μ ν})(y, a)`, with
`(C v)_{μ ν}(z, a) = (C v)((z, (μ, ν)), a)` and `S_ν` the transported shift. -/
theorem half_curl_mulVec_apply_eq_sum_sub [Fintype ι] [DecidableEq ι] (e : ι → X)
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (v : (X × ι) × κ → ℂ) (y : X) (μ : ι) (a : κ) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U)) *ᵥ v)
        ((y, μ), a) =
      ∑ ν, ((covariantCurlMatrix e U *ᵥ v) ((y, (μ, ν)), a) -
        ((transportShift e U ν)ᴴ *ᵥ fun r ↦ (covariantCurlMatrix e U *ᵥ v) ((r.1, (μ, ν)), r.2))
          (y, a)) := by
  have hF : ∀ ν, (fun r : X × κ ↦ (covariantCurlMatrix e U *ᵥ v) ((r.1, (ν, μ)), r.2) -
      (covariantCurlMatrix e U *ᵥ v) ((r.1, (μ, ν)), r.2)) =
      (-2 : ℂ) • fun r : X × κ ↦ (covariantCurlMatrix e U *ᵥ v) ((r.1, (μ, ν)), r.2) :=
    fun ν ↦ by
      funext r
      simp only [covariantCurlMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
      ring
  rw [smul_mulVec, ← mulVec_mulVec, Pi.smul_apply, conjTranspose_covariantCurlMatrix_mulVec,
    smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [hF ν, mulVec_smul]
  simp only [covariantStep, conjTranspose_sub, conjTranspose_one, sub_mulVec, one_mulVec,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  ring

section Subspace

open ComplexStarModule

variable {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) {τ : A →L[ℝ] ℝ}
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)

local notation "𝒰" W:arg h:arg => fun l ↦
  LinearMap.toEuclideanUnitary (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (h l)) b
    (Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb (h l))

/-- **The transported shift at `Ad W` on complex coordinates**:
`∑_a (S_ν v)(x, a) b_a = W(x, ν) (∑_a v(x + e_ν, a) b_a) W(x, ν)⋆`. -/
theorem sum_smul_transportShift_conjRep (e : ι → X)
    (W : LatticeLink X ι → unitary A)
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) (ν : ι) (v : X × κ → ℂ) (x : X) :
    ∑ a, (transportShift e (𝒰 W hW) ν *ᵥ v) (x, a) •
        (b a : A) =
      unitaryConj (W ⟨x, ν⟩) (∑ a, v (x + e ν, a) • (b a : A)) := by
  let U := 𝒰 W hW
  have he := euclideanField_transportShift_mulVec e U ν v x
  have hc (z : EuclideanSpace ℂ κ) :
      ∑ a, (U ⟨x, ν⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) z a • (b a : A) =
        unitaryConj (W ⟨x, ν⟩) (∑ a, z a • (b a : A)) :=
    Unitary.sum_smul_toEuclideanUnitary_of_apply
      ((Unitary.conjRep ℝ A (W ⟨x, ν⟩)).restrict (hW ⟨x, ν⟩)) (W ⟨x, ν⟩) (fun _ ↦ rfl) b
      (Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb (hW ⟨x, ν⟩)) z
  change ∑ a, euclideanField (transportShift e U ν *ᵥ v) x a • (b a : A) = _
  rw [he]
  exact hc _

/-- **The adjoint of the transported shift at `Ad W` on complex coordinates**:
`∑_a (S_νᴴ v)(x, a) b_a = W(x - e_ν, ν)⁻¹ (∑_a v(x - e_ν, a) b_a) W(x - e_ν, ν)`. -/
theorem sum_smul_conjTranspose_transportShift_conjRep (e : ι → X)
    (W : LatticeLink X ι → unitary A)
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) (ν : ι) (v : X × κ → ℂ) (x : X) :
    ∑ a, ((transportShift e (𝒰 W hW) ν)ᴴ *ᵥ v)
        (x, a) • (b a : A) =
      unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (∑ a, v (x - e ν, a) • (b a : A)) := by
  let U := 𝒰 W hW
  have he := euclideanField_conjTranspose_transportShift_mulVec e U ν v x
  have hc (z : EuclideanSpace ℂ κ) :
      ∑ a, (U ⟨x - e ν, ν⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) z a • (b a : A) =
        unitaryConj (W ⟨x - e ν, ν⟩) (∑ a, z a • (b a : A)) :=
    Unitary.sum_smul_toEuclideanUnitary_of_apply
      ((Unitary.conjRep ℝ A (W ⟨x - e ν, ν⟩)).restrict (hW ⟨x - e ν, ν⟩))
      (W ⟨x - e ν, ν⟩) (fun _ ↦ rfl) b
      (Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb (hW ⟨x - e ν, ν⟩)) z
  change ∑ a, euclideanField ((transportShift e U ν)ᴴ *ᵥ v) x a • (b a : A) = _
  rw [he]
  have hi := hc (star (U ⟨x - e ν, ν⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (euclideanField v (x - e ν)))
  have hm (z : EuclideanSpace ℂ κ) :
      (U ⟨x - e ν, ν⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (star (U ⟨x - e ν, ν⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) z) = z :=
    congrArg (fun T : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ ↦ T z)
      (Unitary.mul_star_self_of_mem (U ⟨x - e ν, ν⟩).2)
  rw [hm] at hi
  have he' := congrArg (unitaryConj (W ⟨x - e ν, ν⟩)⁻¹) hi
  rw [unitaryConj_inv_unitaryConj] at he'
  exact he'.symm

/-- **The covariant curl at `Ad W` on complex coordinates is the curl of the squares**:
`∑_a (C v)((x, (μ, ν)), a) b_a = T_{x μ ν}(h)` for `h(l) = ∑_a v(l, a) b_a`. -/
theorem sum_smul_covariantCurlMatrix_conjRep [Fintype ι] [DecidableEq ι]
    (e : ι → X) (W : LatticeLink X ι → unitary A)
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) (v : (X × ι) × κ → ℂ) (x : X) (μ ν : ι) :
    ∑ a, (covariantCurlMatrix e (𝒰 W hW) *ᵥ v)
        ((x, (μ, ν)), a) • (b a : A) =
      covariantSquareCurl e W (fun l ↦ ∑ a, v ((l.site, l.dir), a) • (b a : A)) x μ ν := by
  simp only [covariantCurlMatrix_mulVec, covariantStep, sub_mulVec, one_mulVec, Pi.sub_apply,
    sub_smul, sum_sub_distrib]
  rw [sum_smul_transportShift_conjRep b hτ hb e W hW μ,
    sum_smul_transportShift_conjRep b hτ hb e W hW ν, covariantSquareCurl_apply]
  dsimp only
  abel

/-- **`½ Cᴴ C` at `Ad W` is the curl-curl**: on the complex coordinates `v(l, a)` of a field `h` in
the complex span of `𝔤`,
`∑_a (½ Cᴴ C v)(l, a) b_a = D⋆ (T h)(l)`, the
curl-curl `curlAdjointCurl` at unit spacing. -/
theorem sum_smul_half_curl_conjRep (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    [Fintype ι] [LinearOrder ι]
    (e : ι → X) (W : LatticeLink X ι → unitary A)
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)))
    (h : LatticeLink X ι → A) (hh : ∀ l, h l ∈ Submodule.span ℂ (𝔤 : Set A))
    (l : LatticeLink X ι) :
    let hm := fun l ↦ (Submodule.mem_span_complex_iff_of_selfAdjoint h𝔤).1 (hh l)
    let v := fun (l : LatticeLink X ι) a ↦ (b.repr ⟨ℜ (h l), (hm l).1⟩ a : ℂ) +
      Complex.I * (b.repr ⟨ℑ (h l), (hm l).2⟩ a : ℂ)
    ∑ a, ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e
        (𝒰 W hW))ᴴ *
          covariantCurlMatrix e (𝒰 W hW))) *ᵥ
        fun q : (X × ι) × κ ↦ v ⟨q.1.1, q.1.2⟩ q.2)
        ((l.site, l.dir), a) • (b a : A) =
      curlAdjointCurl e W 1 h l := by
  intro hm v
  have he : h = fun p ↦ ∑ a, v p a • (b a : A) :=
    funext fun p ↦ (Submodule.sum_repr_smul_of_mem_span_complex b h𝔤 (hh p)).symm
  conv_rhs => rw [he]
  rw [curlAdjointCurl_eq, one_pow, inv_one, one_smul]
  simp only [half_curl_mulVec_apply_eq_sum_sub, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp only [sub_smul, sum_sub_distrib]
  rw [sum_smul_conjTranspose_transportShift_conjRep b hτ hb e W hW ν]
  dsimp only
  rw [sum_smul_covariantCurlMatrix_conjRep b hτ hb e W hW,
    sum_smul_covariantCurlMatrix_conjRep b hτ hb e W hW]

end Subspace

variable (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)

open Submodule

local notation "hAd" W:arg => fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)
local notation "B" => @id (Module.Basis κ ℝ (selfAdjoint.submodule ℝ A)) b

/-- **The transported shift at `Ad W` on complex coordinates**:
`∑_a (S_ν v)(x, a) b_a = W(x, ν) (∑_a v(x + e_ν, a) b_a) W(x, ν)⋆`. -/
theorem sum_smul_transportShift_adjointColour_mulVec (e : ι → X)
    (W : LatticeLink X ι → unitary A) (ν : ι) (v : X × κ → ℂ) (x : X) :
    ∑ a, (transportShift e (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) ν *ᵥ v) (x, a) •
        (b a : A) =
      unitaryConj (W ⟨x, ν⟩) (∑ a, v (x + e ν, a) • (b a : A)) :=
  sum_smul_transportShift_conjRep B hτ hb e W (hAd W) ν v x

/-- **The adjoint of the transported shift at `Ad W` on complex coordinates**:
`∑_a (S_νᴴ v)(x, a) b_a = W(x - e_ν, ν)⁻¹ (∑_a v(x - e_ν, a) b_a) W(x - e_ν, ν)`. -/
theorem sum_smul_conjTranspose_transportShift_adjointColour_mulVec (e : ι → X)
    (W : LatticeLink X ι → unitary A) (ν : ι) (v : X × κ → ℂ) (x : X) :
    ∑ a, ((transportShift e (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) ν)ᴴ *ᵥ v)
        (x, a) • (b a : A) =
      unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (∑ a, v (x - e ν, a) • (b a : A)) :=
  sum_smul_conjTranspose_transportShift_conjRep B hτ hb e W (hAd W) ν v x

/-- **The covariant curl at `Ad W` on complex coordinates is the curl of the squares**:
`∑_a (C v)((x, (μ, ν)), a) b_a = T_{x μ ν}(h)` for `h(l) = ∑_a v(l, a) b_a`. -/
theorem sum_smul_covariantCurlMatrix_adjointColour_mulVec [Fintype ι] [DecidableEq ι]
    (e : ι → X) (W : LatticeLink X ι → unitary A) (v : (X × ι) × κ → ℂ) (x : X) (μ ν : ι) :
    ∑ a, (covariantCurlMatrix e (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) *ᵥ v)
        ((x, (μ, ν)), a) • (b a : A) =
      covariantSquareCurl e W (fun l ↦ ∑ a, v ((l.site, l.dir), a) • (b a : A)) x μ ν :=
  sum_smul_covariantCurlMatrix_conjRep B hτ hb e W (hAd W) v x μ ν

/-- **`½ Cᴴ C` at `Ad W` is the curl-curl**: on the complex coordinates `v(l, a)` of a field `h` in
the basis `b` (`Module.Basis.ofSelfAdjoint`), `∑_a (½ Cᴴ C v)(l, a) b_a = D⋆ (T h)(l)`, the
curl-curl `curlAdjointCurl` at unit spacing. -/
theorem sum_smul_half_curl_adjointColour_mulVec_eq_curlAdjointCurl [Fintype ι] [LinearOrder ι]
    (e : ι → X) (W : LatticeLink X ι → unitary A) (h : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    ∑ a, ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
          covariantCurlMatrix e (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))) *ᵥ
        fun q : (X × ι) × κ ↦ b.ofSelfAdjoint.repr (h ⟨q.1.1, q.1.2⟩) q.2)
        ((l.site, l.dir), a) • (b a : A) =
      curlAdjointCurl e W 1 h l :=
  sum_smul_half_curl_conjRep B hτ hb le_rfl e W (hAd W) h
    (fun p ↦ Submodule.eq_top_iff'.mp span_selfAdjoint (h p)) l

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.sum_smul_transportShift_adjointColour_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_smul_transportShift_adjointColour_mulVec

/-- info:
'LatticeGauge.Multiscale.sum_smul_conjTranspose_transportShift_adjointColour_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_smul_conjTranspose_transportShift_adjointColour_mulVec

/-- info:
'LatticeGauge.Multiscale.sum_smul_covariantCurlMatrix_adjointColour_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_smul_covariantCurlMatrix_adjointColour_mulVec

/-- info:
'LatticeGauge.Multiscale.half_curl_mulVec_apply_eq_sum_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.half_curl_mulVec_apply_eq_sum_sub

/-- info:
'LatticeGauge.Multiscale.sum_smul_half_curl_adjointColour_mulVec_eq_curlAdjointCurl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_smul_half_curl_adjointColour_mulVec_eq_curlAdjointCurl
