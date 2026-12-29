/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrection
public import GibbsMeasure.Model.LatticeGauge.TowerLineEnergy
public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurlColour
public import GibbsMeasure.Model.LatticeGauge.LinearisedAverage
public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauFibre
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverage
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwise

/-!
# First properties of the part of the Hessian beyond the curl

T. Bałaban, CMP 99 (1985), 389. The source's operators are on the `1`-forms of a domain `Ω₀` with
Dirichlet conditions on its complement (p. 417); here all links of the torus, the first domain, at
unit spacing, with the objects of `MultiscaleHessianCorrection`.

* `isHermitian_hessianCurlCorrection`: `E = Δ_π - ½ Cᴴ C` is Hermitian, as the Hessian matrix is
  (`isHermitian_torusHessianMatrix`).
* `multiscaleOneFormOperator_add_hessianCurlCorrection`: `multiscaleOneFormOperator` plus `E` is
  the compression of `Δ_π + D R Dᴴ + Qᴴ W Q`, the operator `G⁻¹` of (3.122), p. 420, at these
  objects.
* the two properties of `Δ_π` (p. 419): it vanishes on the gauge directions `D λ` with `Q' λ = 0`
  (`add_hessianCurlCorrection_mulVec_torusDiff_eq_zero`), and its form is that of `Δ` on the
  configurations with `R D* A = 0`
  (`star_dotProduct_add_hessianCurlCorrection_mulVec_eq_of_landau`).
* the curl form at the colour field `Ad W`
  (`sum_norm_covariantCurlMatrix_adjointColour_mulVec_sq_eq_sum_trace`,
  `star_dotProduct_half_curl_mulVec_eq_sum_trace`): on the coordinates of a field `Y`,
  `½ ‖C Y‖² = ∑_p re τ (T_p(Y)²)`, `T_p` the square curl `covariantSquareCurl`, the curl of (3.4),
  p. 391, transported by `W`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

attribute [local instance] instDecidableEqLevelBondRows

section Subspace

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {𝔤 : Submodule ℝ A}
  (b : Module.Basis κ ℝ 𝔤) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
  (e : ι → X) (W : LatticeLink X ι → unitary A)
  (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)))

local notation "𝒱" => fun l ↦
  LinearMap.toEuclideanUnitary (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (hW l)) b
    (Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb (hW l))

omit [Fintype ι] [Fintype X] in
/-- The complexified curl has real entries in any real orthonormal colour basis. -/
theorem im_covariantCurlMatrix_conjRep_apply (i : (X × (ι × ι)) × κ) (j : (X × ι) × κ) :
    (covariantCurlMatrix e 𝒱 i j).im = 0 := by
  simp only [covariantCurlMatrix, covariantStep, transportShift, of_apply, Matrix.sub_apply,
    Matrix.one_apply, LinearMap.toEuclideanUnitary_apply_single, Complex.sub_im, apply_ite
      Complex.im, Complex.ofReal_im, Complex.zero_im, Complex.one_im, ite_self, sub_zero]

/-- The squared norm of the curl counts each plaquette twice. Conjugation need only
preserve the colour space at the individual links of the background. -/
theorem sum_norm_covariantCurlMatrix_conjRep_mulVec_sq_eq_sum_trace
    (Y : LatticeLink X ι → 𝔤) :
    ∑ q, ‖(covariantCurlMatrix e 𝒱 *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) q‖ ^ 2 =
      2 * ∑ p : LatticePlaquette X ι, τ (covariantSquareCurl e W
        (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2) := by
  let v : (X × ι) × κ → ℂ := fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)
  let C := covariantCurlMatrix e 𝒱
  have hre (q) : ((C *ᵥ v) q).im = 0 := by
    simp only [C, v, mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
      im_covariantCurlMatrix_conjRep_apply b hτ hb e W hW, Complex.ofReal_im, mul_zero,
      zero_mul, add_zero, sum_const_zero]
  let G (x : X) (μ ν : ι) := ∑ a, ‖(C *ᵥ v) ((x, (μ, ν)), a)‖ ^ 2
  have hsymm (x : X) (μ ν : ι) : G x μ ν = G x ν μ := by
    refine sum_congr rfl fun α _ ↦ ?_
    unfold C
    rw [covariantCurlMatrix_mulVec, covariantCurlMatrix_mulVec, norm_sub_rev]
  have hdiag (x : X) (μ : ι) : G x μ μ = 0 := by simp [G, C, covariantCurlMatrix_mulVec]
  have hpairs : ∑ x, ∑ μ, ∑ ν, G x μ ν =
      2 * ∑ p : LatticePlaquette X ι, G p.site p.dir1 p.dir2 := by
    calc ∑ x, ∑ μ, ∑ ν, G x μ ν
        = ∑ x, 2 * ∑ q : {q : ι × ι // q.1 < q.2}, G x q.1.1 q.1.2 :=
          sum_congr rfl fun x _ ↦ Abelian.sum_sum_eq_two_mul_sum_lt (G x) (hsymm x) (hdiag x)
      _ = 2 * ∑ q : {q : ι × ι // q.1 < q.2}, ∑ x, G x q.1.1 q.1.2 := by
          rw [← mul_sum, sum_comm]
      _ = _ := by
          rw [Abelian.sum_latticePlaquette_eq (fun p : LatticePlaquette X ι ↦
            G p.site p.dir1 p.dir2)]
  change ∑ q, ‖(C *ᵥ v) q‖ ^ 2 = _
  simp only [Fintype.sum_prod_type]
  change ∑ x, ∑ μ, ∑ ν, G x μ ν = _
  rw [hpairs]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  let z : 𝔤 := ∑ a, ((C *ᵥ v) ((p.site, (p.dir1, p.dir2)), a)).re • b a
  have hs (t : ℝ) (a : A) : (t : ℂ) • a = t • a := IsScalarTower.algebraMap_smul ℂ t a
  have hi (l : LatticeLink X ι) : ∑ a, v ((l.site, l.dir), a) • (b a : A) = (Y l : A) := by
    simpa only [v, hs, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] using
      congrArg (fun y : 𝔤 ↦ (y : A)) (b.sum_repr (Y l))
  have hz : (z : A) = covariantSquareCurl e W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 := by
    have hc (q) : (((C *ᵥ v) q).re : ℂ) = (C *ᵥ v) q :=
      Complex.ext rfl (by rw [Complex.ofReal_im, hre])
    simp only [z, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, ← hs, hc]
    simpa only [hi] using
      sum_smul_covariantCurlMatrix_conjRep b hτ hb e W hW v p.site p.dir1 p.dir2
  rw [← hz, sq (z : A), Submodule.trace_mul_eq_sum_repr_mul hb]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [z, b.repr_sum_self]
  rw [← Complex.abs_re_eq_norm.2 (hre _), sq_abs, sq]

/-- The factor one half converts the ordered curl energy to the trace sum over plaquettes. -/
theorem star_dotProduct_half_curl_conjRep_mulVec_eq_sum_trace
    (Y : LatticeLink X ι → 𝔤) :
    star (fun r : (X × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e 𝒱)ᴴ * covariantCurlMatrix e 𝒱)) *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      ((∑ p : LatticePlaquette X ι, τ (covariantSquareCurl e W
        (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2) : ℝ) : ℂ) := by
  have hn (z : (X × (ι × ι)) × κ → ℂ) :
      star z ⬝ᵥ z = ((∑ q, ‖z q‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hn,
    sum_norm_covariantCurlMatrix_conjRep_mulVec_sq_eq_sum_trace b hτ hb e W hW Y,
    smul_eq_mul]
  push_cast
  ring

end Subspace

variable [PartialOrder A] [StarOrderedRing A] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)
  (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- **`E` is Hermitian** (the source's operator is on a domain with Dirichlet conditions,
T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): `𝖲ᴴ H 𝖲` and `½ Cᴴ C` are. -/
theorem isHermitian_hessianCurlCorrection :
    (hessianCurlCorrection L k Ω b τ htr hb W Q' a).IsHermitian := by
  have hc : IsSelfAdjoint ((1 / 2 : ℝ) : ℂ) := by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  exact IsHermitian.sub (isHermitian_conjTranspose_mul_mul _ (isHermitian_torusHessianMatrix b _ W))
    (IsHermitian.smul (isHermitian_conjTranspose_mul_self _) hc)

/-- **The operator of the `1`-forms plus `E` is the compression of `Δ_π + D R Dᴴ + Qᴴ W Q`**
(the source's operator is on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
p. 417; here the torus is the first domain): `multiscaleOneFormOperator` at the colour field
`Ad W` plus `E` is `(𝖲ᴴ H 𝖲 + D R Dᴴ + Qᴴ W Q)` on `BondOn univ κ`, the form of
`G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122), p. 420, at these objects (a rearrangement). -/
theorem multiscaleOneFormOperator_add_hessianCurlCorrection
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    multiscaleOneFormOperator univ L k Ω (𝒰 W) Q' Q a +
        (hessianCurlCorrection L k Ω b τ htr hb W Q' a).submatrix Subtype.val Subtype.val =
      (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
        (torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *
          multiscaleLandauProjection univ L k Ω (𝒰 W) Q' a *
            ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val)ᴴ +
        Qᴴ * diagonal (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L c.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
        Subtype.val Subtype.val := by
  ext i j
  simp only [multiscaleOneFormOperator, hessianCurlCorrection, Matrix.add_apply,
    Matrix.sub_apply, submatrix_apply]
  ring

/-- **`Δ_π` is `Δ` on the Landau gauge** (T. Bałaban, CMP 99 (1985), 389, p. 419: `Δ_π` extends
`⟨A, Δ A⟩` from `{A : R D* A = 0}`; the source's operator is on a domain with Dirichlet
conditions, p. 417, here all links of the torus): if `R D* v = 0` then
`v* (½ Cᴴ C + E) v = v* H v`, since `𝖲 v = v`. -/
theorem star_dotProduct_add_hessianCurlCorrection_mulVec_eq_of_landau
    {v : ((ι → ZMod n) × ι) × κ → ℂ}
    (hv : multiscaleLandauProjection univ L k Ω (𝒰 W) Q' a *ᵥ
      (((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val)ᴴ *ᵥ v) = 0) :
    star v ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 W)) +
          hessianCurlCorrection L k Ω b τ htr hb W Q' a) *ᵥ v) =
      star v ⬝ᵥ (torusHessianMatrix b τᵣ W *ᵥ v) := by
  have hS : (1 - (torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *
      multiscaleLandauGauge univ L k Ω (𝒰 W) Q' a) *ᵥ v = v := by
    rw [sub_mulVec, one_mulVec, multiscaleLandauGauge]
    simp only [← mulVec_mulVec, hv, mulVec_zero, sub_zero]
  simp only [hessianCurlCorrection, gaugeComplementHessian, add_sub_cancel]
  rw [← mulVec_mulVec, hS, ← mulVec_mulVec,
    dotProduct_mulVec (star v) _ (torusHessianMatrix b τᵣ W *ᵥ v), ← star_mulVec, hS]

/-- **`Δ_π` vanishes on the gauge directions of `N(Q')`** (T. Bałaban, CMP 99 (1985), 389, p. 419:
the form of `Δ_π` is invariant under the gauge transformations `λ ∈ N(Q')`; the source's operator
is on a domain with Dirichlet conditions, p. 417, here the torus is the first domain): if
`Q' λ = 0`, `G'` and `Q' G'² Q'*` are invertible and the averaging reads each cell on its sites,
then `(½ Cᴴ C + E) (D λ) = 0`, since `𝖵 (D λ) = λ` (`eq_multiscaleLandauGauge_mulVec`). -/
theorem add_hessianCurlCorrection_mulVec_torusDiff_eq_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω (𝒰 W) Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω (𝒰 W) Q' a))
    {l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ}
    (hl : averageOn univ L k Ω Q' *ᵥ l = 0) :
    (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 W)) +
          hessianCurlCorrection L k Ω b τ htr hb W Q' a) *ᵥ
      ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *ᵥ l) = 0 := by
  have hR : multiscaleLandauProjection univ L k Ω (𝒰 W) Q' a *ᵥ
      (laplacianOn univ (𝒰 W) *ᵥ l) = laplacianOn univ (𝒰 W) *ᵥ l :=
    (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp univ (fun _ _ ↦ mem_univ _) hB hK
      _).2 ⟨l, hl, rfl⟩
  have hl' := eq_multiscaleLandauGauge_mulVec hgeom hsupp univ (fun _ _ ↦ mem_univ _) hB
    (v := (torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *ᵥ l) hl
    (by rw [mulVec_mulVec l, ← laplacianOn_eq_conjTranspose_mul, hR])
  have hS : (1 - (torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *
      multiscaleLandauGauge univ L k Ω (𝒰 W) Q' a) *ᵥ
        ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *ᵥ l) = 0 := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← hl', sub_self]
  simp only [hessianCurlCorrection, gaugeComplementHessian, add_sub_cancel]
  rw [← mulVec_mulVec, hS, mulVec_zero]

omit [Fintype ι] [NeZero n] in
include hb in
/-- **The coordinates of the colour curl and the square curl** (the source's operator is on a
domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the
torus): for `b` orthonormal for the real part of `τ`, the sum of the squares of the coordinates of
`Ad W(x, μ) Y(x + e_μ, ν) - Y(x, ν) - (Ad W(x, ν) Y(x + e_ν, μ) - Y(x, μ))` is
`re τ (T²)`, `T` the square curl `covariantSquareCurl` at `(x, μ, ν)`. -/
theorem sum_repr_curl_sq_eq_re_trace_covariantSquareCurl
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) (x : ι → ZMod n) (μ ν : ι) :
    ∑ α, b.repr (selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩) (Y ⟨x + Pi.single μ 1, ν⟩) -
        Y ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (W ⟨x, ν⟩) (Y ⟨x + Pi.single ν 1, μ⟩) -
          Y ⟨x, μ⟩)) α ^ 2 =
      (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Y l : A)) x μ ν ^ 2)).re := by
  set z : selfAdjoint A := selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩) (Y ⟨x + Pi.single μ 1, ν⟩) -
    Y ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (W ⟨x, ν⟩) (Y ⟨x + Pi.single ν 1, μ⟩) - Y ⟨x, μ⟩)
    with hz
  have hT : covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Y l : A)) x μ ν = (z : A) := by
    rw [covariantSquareCurl_apply, hz]
    simp only [AddSubgroupClass.coe_sub, selfAdjoint.coe_unitaryConjLinear_apply,
      unitaryConj_apply]
    abel
  rw [hT]
  simp only [sq]
  exact (selfAdjoint.trace_mul_eq_sum_repr_mul hb z z).symm

/-- **The curl form at the colour field `Ad W` is twice the sum of the squares of the square
curl** (the source's operator is on a domain with Dirichlet conditions, T. Bałaban, CMP 99
(1985), 389, p. 417; here all links of the torus): for `b` orthonormal for the real part of `τ`,
`‖C Y‖² = 2 ∑_p re τ (T_p(Y)²)` on the coordinates of `Y`, `C` the covariant curl at `Ad W` on
ordered pairs of directions and `T_p` the square curl `covariantSquareCurl` of the plaquette `p`
(each plaquette once). -/
theorem sum_norm_covariantCurlMatrix_adjointColour_mulVec_sq_eq_sum_trace
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    ∑ q, ‖(covariantCurlMatrix (Pi.single · 1) (𝒰 W) *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) q‖ ^ 2 =
      2 * ∑ p : LatticePlaquette (ι → ZMod n) ι, (τ (covariantSquareCurl (Pi.single · 1) W
        (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re :=
  sum_norm_covariantCurlMatrix_conjRep_mulVec_sq_eq_sum_trace
    (𝔤 := selfAdjoint.submodule ℝ A) b (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb
    (Pi.single · 1) W (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) Y

/-- **The curl form at the colour field `Ad W` is the sum of the squares of the square curl**
(the source's operator is on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
p. 417; here all links of the torus): for `b` orthonormal for the real part of `τ`, on the
coordinates `v` of a field `Y`, `v* (½ Cᴴ C) v = ∑_p re τ (T_p(Y)²)`; at `W = 1` the right side
is the Hessian of the plaquette action (`backgroundHessian_one`). -/
theorem star_dotProduct_half_curl_mulVec_eq_sum_trace
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 W))) *ᵥ
          fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      ((∑ p : LatticePlaquette (ι → ZMod n) ι, (τ (covariantSquareCurl (Pi.single · 1) W
        (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re : ℝ) : ℂ) :=
  star_dotProduct_half_curl_conjRep_mulVec_eq_sum_trace
    (𝔤 := selfAdjoint.submodule ℝ A) b (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb
    (Pi.single · 1) W (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) Y

end LatticeGauge.Multiscale
