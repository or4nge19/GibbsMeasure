/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionForm
public import GibbsMeasure.Model.LatticeGauge.FlatPath
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurl
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Symmetric
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlockKernel

/-!
# The Hessian beyond the curl as a matrix: realness, the complex form bound, flat backgrounds

T. Bałaban, CMP 99 (1985), 389. The source's operators are on the `1`-forms of a domain `Ω₀` with
Dirichlet conditions on its complement (p. 417); here all links of the torus, at unit spacing,
with the objects of `MultiscaleHessianCorrection` at the colour field `Ad W`.

* `im_covariantCurlMatrix_adjointColour_apply`: the covariant curl at `Ad W` has real entries, on
  every torus (`im_covariantCurlMatrix_adjointColour_mulVec` is its action on real vectors at the
  sizes of the tower);
* `im_hessianCurlDefect_apply`, `isHermitian_hessianCurlDefect`,
  `map_re_map_ofRealHom_hessianCurlDefect`: `Δ' = H - ½ Cᴴ C` ((3.10), p. 392) is a real
  symmetric matrix; `dotProduct_map_re_hessianCurlDefect_mulVec`: its real form is the real part
  of its form on the real vector;
* `norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq`: the FORM bound of `Δ'` on
  COMPLEX vectors under the smallness of the plaquette defects of the field `W` itself,
  `|v* Δ' v| ≤ 8 (d - 1) L² κ₁ ∑_l ℓ(l)⁻² ∑_c |v(l, c)|²`;
* `hessianCurlDefect_eq_zero_of_flat`: `Δ' = 0` as a MATRIX when every plaquette holonomy of `W`
  is one;
* `covariantCurlMatrix_mul_torusDiffMatrix_eq_zero`: `C D = 0` for a colour field whose square
  holonomies are all one (the curl of a gradient is a commutator);
* `hessianCurlCorrection_eq_zero_of_flat`, `hessianCurlCorrection_one`: `E = 0` as a MATRIX when
  every plaquette holonomy of `W` is one, and at the unit background;
* `star_dotProduct_hessianCurlDefect_mulVec_eq_sum_plaquette`,
  `abs_backgroundHessian_singleton_sub_le`: the form of `Δ'` is a sum of single-plaquette forms,
  each at most `16 s² ‖W(∂p) - 1‖` when every link carries trace norm at most `s`;
* `norm_hessianCurlDefect_apply_le_sum_plaquette`,
  `exists_mem_pathLinks_of_hessianCurlDefect_apply_ne_zero`: the ENTRIES of `Δ'`:
  `‖Δ'(r, r')‖ ≤ 48 ∑_p ‖W(∂p) - 1‖` over the plaquettes whose boundary contains both links, and
  `0` if there is none (no smallness assumed);
* `layerDist_layerCorner_le_of_mem_pathLinks_squareWord`,
  `layerDist_layerCorner_le_add_two_of_hessianCurlDefect_ne_zero`,
  `sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_mul`: range `2 d + 2` between the corners
  and rows `∑_{r'} ‖Δ'(r, r')‖ ℓ(r')² ≤ 384 (d - 1) #κ L² κ₁` under `‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²`:
  the locality and row premises on the local part `E_loc = Δ'`;
* `hessianGaugeDefect_mulVec_torusDiff_eq`: `Δ'_π (D λ) = H (D λ)` on the gauge directions with
  `Q' λ = 0` (p. 419): on them `Δ'_π` is the Hessian response, with no averaging gain;
* the `example` after the namespace: the range and row bounds above at a CURVED, non-constant
  background (`U(1)` as `M₁(ℂ)` with the trace and its Hermitian basis, one link at `-1`, a
  plaquette with holonomy `-1 ≠ 1`), every premise of the two lemmas holding together.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- **The covariant curl at `Ad W` has real entries** (the source's operator is on a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): for a
trace `τ` and a basis `b` of `selfAdjoint A` orthonormal for it, every entry of the covariant curl
at the colour field `Ad W` has imaginary part `0`; its column at `((y, ν), c)` is the curl of the
one-link field `δ_{(y, ν)} b_c` (`covariantCurlMatrix_adjointColour_mulVec`). -/
theorem im_covariantCurlMatrix_adjointColour_apply (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (i : ((ι → ZMod n) × (ι × ι)) × κ)
    (j : ((ι → ZMod n) × ι) × κ) :
    (covariantCurlMatrix (Pi.single · 1) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))
      i j).im = 0 :=
  im_covariantCurlMatrix_conjRep_apply (𝔤 := selfAdjoint.submodule ℝ A) b hτ hb
    (Pi.single · 1) W (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) i j

/-- **The curl of a gradient vanishes at a flat colour field** (the source's operator is on a
domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the
torus): if every square holonomy of the unitary colour field `U` is one, then `C D = 0`:
`C (D w) = [∇_μ, ∇_ν] w` (`covariantCurlMatrix_mulVec_covariantDiffMatrix_mulVec`) and the
commutator is bounded by the defect of the square holonomy
(`norm_euclideanField_commutator_covariantStep_le`). -/
theorem covariantCurlMatrix_mul_torusDiffMatrix_eq_zero
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (hU : ∀ x μ ν, squareHolonomy (Pi.single · 1) U x μ ν = 1) :
    covariantCurlMatrix (Pi.single · 1) U * torusDiffMatrix U = 0 := by
  ext i j
  obtain ⟨⟨x, μ, ν⟩, α⟩ := i
  have h := covariantCurlMatrix_mulVec_covariantDiffMatrix_mulVec (Pi.single · 1) U
    (Pi.single j 1) x μ ν α
  have hc := norm_euclideanField_commutator_covariantStep_le (Pi.single · 1) U (Pi.single j 1)
    x μ ν
  rw [hU x μ ν] at hc
  simp only [OneMemClass.coe_one, sub_self, norm_zero, zero_mul] at hc
  have h2 := congrArg (fun z : EuclideanSpace ℂ κ ↦ z α) (norm_le_zero_iff.1 hc)
  simp only [euclideanField, PiLp.toLp_apply, PiLp.zero_apply] at h2
  rw [Matrix.zero_apply]
  refine Eq.trans ?_ h2
  rw [← h, mulVec_mulVec, mulVec_single_one]
  rfl

section Subspace

variable [PartialOrder A] [StarOrderedRing A] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
  {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
  (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)
  (hAd : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)))

local notation "𝒱" => fun l ↦
  LinearMap.toEuclideanUnitary (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (hAd l)) b
    (Unitary.transpose_toMatrix_restrict_conjRep_mul_self (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (hAd l))

/-- The weighted bound for the curvature term of (3.10) on complexified real colours.
The constant is uniform in the volume, depth and background. Only the directions in
`𝔤` have to be orthonormal, and only the actual link conjugations must preserve them. -/
theorem norm_star_dotProduct_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le
    {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    let C := covariantCurlMatrix (Pi.single · 1) 𝒱
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    ‖star v ⬝ᵥ ((H - ((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v)‖ ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ l : LatticeLink (ι → ZMod n) ι,
          (∑ c, ‖v ((l.site, l.dir), c)‖ ^ 2) / layerScale L k Ω l.site ^ 2 := by
  intro C H
  let D := H - ((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)
  have hc : IsSelfAdjoint ((1 / 2 : ℝ) : ℂ) := by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  have hD : D.IsHermitian := IsHermitian.sub (isHermitian_torusHessianMatrixOfFamily _ _ _ _)
    (IsHermitian.smul (isHermitian_conjTranspose_mul_self _) hc)
  have hC (i j) : (C i j).im = 0 :=
    im_covariantCurlMatrix_conjRep_apply b (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y))
      hb (Pi.single · 1) W hAd i j
  have hH (i j) : (H i j).im = 0 := rfl
  have hmap : (D.map Complex.re).map Complex.ofRealHom = D := by
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    refine Complex.ext (Complex.ofReal_re _) ?_
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hH, Matrix.mul_apply,
      conjTranspose_apply, Complex.im_sum, Complex.star_def, Complex.conj_im, Complex.conj_re,
      hC, mul_zero, zero_mul, neg_zero, add_zero, Finset.sum_const_zero, sub_self]
  have key (x : ((ι → ZMod n) × ι) × κ → ℝ) :
      |x ⬝ᵥ (D.map Complex.re *ᵥ x)| ≤
        8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
          ∑ l : LatticeLink (ι → ZMod n) ι,
            (∑ c, x ((l.site, l.dir), c) ^ 2) / layerScale L k Ω l.site ^ 2 := by
    let Y : LatticeLink (ι → ZMod n) ι → 𝔤 := fun l ↦ ∑ i, x ((l.site, l.dir), i) • b i
    let Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A := fun l ↦ Submodule.inclusion h𝔤 (Y l)
    have hZ (l : LatticeLink (ι → ZMod n) ι) :
        (τ ((Z l : A) ^ 2)).re = ∑ i, x ((l.site, l.dir), i) ^ 2 := by
      change τᵣ ((Y l : A) ^ 2) = _
      rw [sq, Submodule.trace_mul_eq_sum_repr_mul hb]
      simp only [Y, b.repr_sum_self, sq]
    have hform := abs_backgroundHessian_sub_sum_covariantSquareCurl_le_of_plaquette L k Ω τ htr
      W univ hκ₁ hL hΩ hsep hϱ (fun p _ ↦ hW p) Z
    simp only [hZ] at hform
    have he := star_dotProduct_half_curl_conjRep_mulVec_eq_sum_trace b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (Pi.single · 1) W hAd Y
    simp only [Y, b.repr_sum_self, Prod.mk.eta] at he
    have hre := Matrix.re_star_dotProduct_map_ofReal_mulVec (D.map Complex.re)
      (fun r ↦ (x r : ℂ))
    rw [hmap, RCLike.re_to_complex] at hre
    simp only [Complex.ofReal_re, Complex.ofReal_im, ← Pi.zero_def, mulVec_zero, dotProduct_zero,
      add_zero] at hre
    rw [← hre]
    have hh := star_dotProduct_torusHessianMatrixOfFamily_mulVec
      (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W x
    have hsyn : (fun l : LatticeLink (ι → ZMod n) ι ↦
        (∑ i, x ((l.site, l.dir), i) • Submodule.inclusion h𝔤 (b i) : selfAdjoint A)) = Z := by
      funext l
      have hm := map_sum (Submodule.inclusion h𝔤)
        (fun i ↦ x ((l.site, l.dir), i) • b i) univ
      simp only [map_smul] at hm
      exact hm.symm
    have hev := hh.trans (congrArg (fun t ↦
      (backgroundHessian (Pi.single · 1) W τᵣ univ t : ℂ)) hsyn)
    unfold D H C
    rw [sub_mulVec, dotProduct_sub, hev, he, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_re]
    exact hform
  have him : (star v ⬝ᵥ (D *ᵥ v)).im = 0 := hD.im_star_dotProduct_mulVec_self v
  have hre := Matrix.re_star_dotProduct_map_ofReal_mulVec (D.map Complex.re) v
  rw [hmap, RCLike.re_to_complex] at hre
  change ‖star v ⬝ᵥ (D *ᵥ v)‖ ≤ _
  rw [← Complex.abs_re_eq_norm.2 him, hre]
  refine (abs_add_le _ _).trans ((add_le_add (key _) (key _)).trans (le_of_eq ?_))
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Complex.sq_norm, Complex.normSq_apply]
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

/-- **`Δ'` has real entries** (the source's operator is on a domain with Dirichlet conditions,
T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): the Hessian matrix has real
entries (`torusHessianMatrix_apply`) and so has the covariant curl at `Ad W`
(`im_covariantCurlMatrix_adjointColour_apply`). -/
theorem im_hessianCurlDefect_apply (i j : ((ι → ZMod n) × ι) × κ) :
    (hessianCurlDefect b τ htr hb W i j).im = 0 := by
  have hC := im_covariantCurlMatrix_adjointColour_apply b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb W
  have hH (i j : ((ι → ZMod n) × ι) × κ) : (torusHessianMatrix b τᵣ W i j).im = 0 := by
    rw [torusHessianMatrix_apply]
    exact Complex.ofReal_im _
  simp only [hessianCurlDefect, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hH, Matrix.mul_apply,
    conjTranspose_apply, Complex.im_sum, Complex.star_def, Complex.conj_im, Complex.conj_re, hC,
    mul_zero, zero_mul, neg_zero, add_zero, Finset.sum_const_zero, sub_self]

/-- **`Δ'` is Hermitian** (the source's operator is on a domain with Dirichlet conditions,
T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus). -/
theorem isHermitian_hessianCurlDefect : (hessianCurlDefect b τ htr hb W).IsHermitian := by
  have hc : IsSelfAdjoint ((1 / 2 : ℝ) : ℂ) := by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  exact IsHermitian.sub (isHermitian_torusHessianMatrix b _ W)
    (IsHermitian.smul (isHermitian_conjTranspose_mul_self _) hc)

/-- **`Δ'` is the complexification of its real part** (the source's operator is on a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus). -/
theorem map_re_map_ofRealHom_hessianCurlDefect :
    ((hessianCurlDefect b τ htr hb W).map Complex.re).map Complex.ofRealHom =
      hessianCurlDefect b τ htr hb W := by
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  exact Complex.ext (Complex.ofReal_re _)
    ((Complex.ofReal_im _).trans (im_hessianCurlDefect_apply b τ htr hb W i j).symm)

/-- **The real form of `Δ'`** (the source's operator is on a domain with Dirichlet conditions,
T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): on a real vector `x`,
`x · (Re Δ') x` is the real part of `x* Δ' x`. -/
theorem dotProduct_map_re_hessianCurlDefect_mulVec (x : ((ι → ZMod n) × ι) × κ → ℝ) :
    x ⬝ᵥ ((hessianCurlDefect b τ htr hb W).map Complex.re *ᵥ x) =
      (star (fun r ↦ ((x r : ℝ) : ℂ)) ⬝ᵥ
        (hessianCurlDefect b τ htr hb W *ᵥ fun r ↦ ((x r : ℝ) : ℂ))).re := by
  have h := Matrix.re_star_dotProduct_map_ofReal_mulVec
    ((hessianCurlDefect b τ htr hb W).map Complex.re) (fun r ↦ ((x r : ℝ) : ℂ))
  rw [map_re_map_ofRealHom_hessianCurlDefect, RCLike.re_to_complex] at h
  rw [h]
  simp only [Complex.ofReal_re, Complex.ofReal_im, ← Pi.zero_def, mulVec_zero, dotProduct_zero,
    add_zero]

/-- **The FORM bound of `Δ'` on complex vectors** (the source's operator is on a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus; the
hypothesis is the smallness of the plaquette defects of the field `W` itself, not the source's
(3.35)): for `b` orthonormal for the real part of `τ`, nested domains with separation `ϱ ≥ 4 L`
and `‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` for every plaquette, for every complex vector `v`,
`|v* Δ' v| ≤ 8 (d - 1) L² κ₁ ∑_l ℓ(l)⁻² ∑_c |v(l, c)|²` (`Δ = D*D + Δ'`, (3.10), p. 392). The
form is real (`Δ'` is Hermitian), its real part is the form on the real part of `v` plus the form
on its imaginary part, each bounded by
`norm_star_dotProduct_hessianCurlDefect_mulVec_le_of_plaquette`. -/
theorem norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ‖star v ⬝ᵥ (hessianCurlDefect b τ htr hb W *ᵥ v)‖ ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ l : LatticeLink (ι → ZMod n) ι,
          (∑ c, ‖v ((l.site, l.dir), c)‖ ^ 2) / layerScale L k Ω l.site ^ 2 :=
  norm_star_dotProduct_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le L k Ω
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hκ₁ hL hΩ hsep hϱ hW v

/-- **`Δ' = 0` at flat holonomies, as a MATRIX** (the source's operator is on a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): if
every plaquette holonomy of `W` is one, the Hessian matrix is `½ Cᴴ C`. Its real part is
symmetric with a vanishing form on real vectors (the form vanishes on the coordinates of every
field, `star_dotProduct_hessianCurlDefect_mulVec_eq_zero_of_flat`), hence zero
(`Matrix.IsSymm.eq_zero_of_forall_dotProduct_mulVec_self_eq_zero`). -/
theorem hessianCurlDefect_eq_zero_of_flat
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι, plaquetteHolonomy (Pi.single · 1) W p = 1) :
    hessianCurlDefect b τ htr hb W = 0 := by
  have hsymm : ((hessianCurlDefect b τ htr hb W).map Complex.re).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by
      rw [Matrix.map_apply, Matrix.map_apply,
        ← (isHermitian_hessianCurlDefect b τ htr hb W).apply i j, Complex.star_def,
        Complex.conj_re]
  have h0 : (hessianCurlDefect b τ htr hb W).map Complex.re = 0 :=
    hsymm.eq_zero_of_forall_dotProduct_mulVec_self_eq_zero fun x ↦ by
      rw [dotProduct_map_re_hessianCurlDefect_mulVec]
      let Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A := fun l ↦
        ∑ c, x ((l.site, l.dir), c) • b c
      have hY : (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
          fun r ↦ ((x r : ℝ) : ℂ) :=
        funext fun r ↦ by simp only [Y, b.repr_sum_self, Prod.mk.eta]
      have h := star_dotProduct_hessianCurlDefect_mulVec_eq_zero_of_flat b τ htr hb W hW Y
      rw [hY] at h
      rw [h, Complex.zero_re]
  rw [← map_re_map_ofRealHom_hessianCurlDefect b τ htr hb W, h0]
  ext i j
  simp

/-- **`Δ' = 0` at the unit background, as a matrix.** -/
theorem hessianCurlDefect_one :
    hessianCurlDefect b τ htr hb (1 : LatticeLink (ι → ZMod n) ι → unitary A) = 0 :=
  hessianCurlDefect_eq_zero_of_flat b τ htr hb 1 fun _ ↦ by
    simp [plaquetteHolonomy, squareHolonomy]

/-- **`E = 0` at flat holonomies, as a MATRIX** (the source's operator is on a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus, at
the operator's own `D`, `G'`, `R`, for every averaging `Q'` and weight `a`): if every plaquette
holonomy of `W` is one, then `H = ½ Cᴴ C` (`hessianCurlDefect_eq_zero_of_flat`), `C D = 0`
(`covariantCurlMatrix_mul_torusDiffMatrix_eq_zero`), so `C 𝖲 = C` and
`Δ_π = 𝖲ᴴ H 𝖲 = ½ (C 𝖲)ᴴ (C 𝖲) = ½ Cᴴ C`. -/
theorem hessianCurlCorrection_eq_zero_of_flat
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι, plaquetteHolonomy (Pi.single · 1) W p = 1) :
    hessianCurlCorrection L k Ω b τ htr hb W Q' a = 0 := by
  have hH : torusHessianMatrix b τᵣ W = ((1 / 2 : ℝ) : ℂ) •
      ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 W)) :=
    sub_eq_zero.1 (hessianCurlDefect_eq_zero_of_flat b τ htr hb W hW)
  have hU : ∀ x μ ν, squareHolonomy (Pi.single · 1) (𝒰 W) x μ ν = 1 := fun x μ ν ↦ by
    have e : squareHolonomy (Pi.single · 1) (𝒰 W) x μ ν =
        selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb
          (squareHolonomy (Pi.single · 1) W x μ ν) := by
      simp only [squareHolonomy, map_mul, map_inv]
    rw [e, squareHolonomy_eq_one_of_flat hW, map_one]
  have hCD : covariantCurlMatrix (Pi.single · 1) (𝒰 W) *
      (torusDiffMatrix (𝒰 W)).submatrix id (Subtype.val : {x : (ι → ZMod n) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod n))} → _) = 0 := by
    have h := covariantCurlMatrix_mul_torusDiffMatrix_eq_zero (𝒰 W) hU
    ext i j
    have h' := congrFun (congrFun h i) j.1
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.zero_apply] using h'
  have hCS : covariantCurlMatrix (Pi.single · 1) (𝒰 W) *
      (1 - (torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *
        multiscaleLandauGauge univ L k Ω (𝒰 W) Q' a :
          Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) =
      covariantCurlMatrix (Pi.single · 1) (𝒰 W) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hCD, Matrix.zero_mul, sub_zero]
  rw [hessianCurlCorrection, gaugeComplementHessian, hH, Matrix.mul_smul, Matrix.smul_mul]
  set C := covariantCurlMatrix (Pi.single · 1) (𝒰 W) with hC
  set S : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    1 - (torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *
      multiscaleLandauGauge univ L k Ω (𝒰 W) Q' a with hS
  have key : Sᴴ * (Cᴴ * C) * S = Cᴴ * C := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Sᴴ * Cᴴ), ← conjTranspose_mul, hCS]
  rw [key, sub_self]

/-- **`E = 0` at the unit background, as a matrix.** -/
theorem hessianCurlCorrection_one : hessianCurlCorrection L k Ω b τ htr hb 1 Q' a = 0 :=
  hessianCurlCorrection_eq_zero_of_flat L k Ω b τ htr hb 1 Q' a fun _ ↦ by
    simp [plaquetteHolonomy, squareHolonomy]

/-- **The form of `Δ'` is a sum of single-plaquette forms** (the source's operator is on a domain
with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus):
for `b` orthonormal for the real part of `τ`, on the coordinates `v` of a field `Y`,
`v* Δ' v = ∑_p (Δ_p(Y) - re τ (T_p(Y)²))`, `Δ_p(Y)` the Hessian of the action of the plaquette
`p` alone along `Y` (`backgroundHessian` on `{p}`) and `T_p` the square curl
(`star_dotProduct_hessianCurlDefect_mulVec`, `backgroundHessian_eq_sum_curlIncrements`). -/
theorem star_dotProduct_hessianCurlDefect_mulVec_eq_sum_plaquette
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      (hessianCurlDefect b τ htr hb W *ᵥ fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      ((∑ p : LatticePlaquette (ι → ZMod n) ι,
        (backgroundHessian (Pi.single · 1) W τᵣ {p} Y -
          (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^
            2)).re) : ℝ) : ℂ) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have h : backgroundHessian (Pi.single · 1) W τᵣ univ Y =
      ∑ p : LatticePlaquette (ι → ZMod n) ι, backgroundHessian (Pi.single · 1) W τᵣ {p} Y := by
    rw [backgroundHessian_eq_sum_curlIncrements _ W _ hτ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [backgroundHessian_eq_sum_curlIncrements _ W _ hτ, Finset.sum_singleton]
  rw [star_dotProduct_hessianCurlDefect_mulVec, h, Finset.sum_sub_distrib]

omit [Fintype ι] [NeZero n] in
include htr in
/-- **The single-plaquette part of the form of `Δ'`** (the source's operator is on a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): if
`re τ (Y_l²) ≤ s²` on every link, then
`|Δ_p(Y) - re τ (T_p(Y)²)| ≤ 16 s² ‖W(∂p) - 1‖`, `Δ_p(Y)` the Hessian of the action of the
plaquette `p` alone along `Y` and `T_p` the square curl: the bound
`abs_backgroundHessian_sub_sum_covariantSquareCurl_le` on `{p}`, whose four boundary slots
(`pathLinks_squareWord`) carry at most `s` each. -/
theorem abs_backgroundHessian_singleton_sub_le (p : LatticePlaquette (ι → ZMod n) ι)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) {s : ℝ} (hs : 0 ≤ s)
    (hY : ∀ l, (τ ((Y l : A) ^ 2)).re ≤ s ^ 2) :
    |backgroundHessian (Pi.single · 1) W τᵣ {p} Y -
        (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^
          2)).re| ≤
      16 * s ^ 2 * ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ := by
  have h := abs_backgroundHessian_sub_sum_covariantSquareCurl_le (Pi.single · 1) W τ htr {p} Y
  simp only [Finset.sum_singleton, sum_sqrt_trace_curlIncrements (Pi.single · 1) W τ htr Y p] at h
  have h4 : (pathLinks (Pi.single · 1) p.site (squareWord p)).length = 4 := by
    simp [pathLinks_squareWord]
  have hle : ((pathLinks (Pi.single · 1) p.site (squareWord p)).map fun l ↦
      Real.sqrt (τ ((Y l : A) ^ 2)).re).sum ≤ 4 * s := by
    have h' := List.sum_le_length_nsmul ((pathLinks (Pi.single · 1) p.site (squareWord p)).map
      fun l ↦ Real.sqrt (τ ((Y l : A) ^ 2)).re) s fun x hx ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
        exact (Real.sqrt_le_sqrt (hY l)).trans_eq (Real.sqrt_sq hs)
    rw [List.length_map, h4] at h'
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h'
  have h0 : 0 ≤ ((pathLinks (Pi.single · 1) p.site (squareWord p)).map fun l ↦
      Real.sqrt (τ ((Y l : A) ^ 2)).re).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      exact Real.sqrt_nonneg _
  calc _ ≤ _ := h
    _ ≤ ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ * (4 * s) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2) (norm_nonneg _)
    _ = 16 * s ^ 2 * ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ := by ring

/-- **The entries of `Δ'` live on the plaquettes containing both links** (the source's operator is
on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of
the torus): for `b` orthonormal for the real part of `τ`, every entry of `Δ' = H - ½ Cᴴ C`
((3.10), p. 392) satisfies `‖Δ'(r, r')‖ ≤ 48 ∑_p ‖W(∂p) - 1‖`, the sum over the plaquettes `p`
whose boundary (`pathLinks`) contains the link of `r` and the link of `r'`; the diagonal is
included. Polarisation at the unit vectors (`Δ'` is Hermitian with real entries) of the
single-plaquette forms (`star_dotProduct_hessianCurlDefect_mulVec_eq_sum_plaquette`): the
increments of a plaquette read its four links, so the polar term of a plaquette is `0` unless
both links are on its boundary, and at most `96 ‖W(∂p) - 1‖` otherwise
(`abs_backgroundHessian_singleton_sub_le` at the fields with coordinates `e_r + e_{r'}`, `e_r`,
`e_{r'}`). No smallness of the plaquette defects is assumed. -/
theorem norm_hessianCurlDefect_apply_le_sum_plaquette (i j : ((ι → ZMod n) × ι) × κ) :
    ‖hessianCurlDefect b τ htr hb W i j‖ ≤
      48 * ∑ p ∈ univ.filter (fun p : LatticePlaquette (ι → ZMod n) ι ↦
          (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
              pathLinks (Pi.single · 1) p.site (squareWord p) ∧
            (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
              pathLinks (Pi.single · 1) p.site (squareWord p)),
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ := by
  have hsq2 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
    nlinarith [sq_nonneg (x - y)]
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  -- the single-plaquette part through the increments
  have hG (p : LatticePlaquette (ι → ZMod n) ι)
      (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
      backgroundHessian (Pi.single · 1) W τᵣ {p} Y -
          (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^
            2)).re =
        τᵣ (List.expProdDeriv₂ (curlIncrements (Pi.single · 1) W Y p) *
            ((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A)) -
          (τ ((curlIncrements (Pi.single · 1) W Y p).sum ^ 2)).re := by
    rw [backgroundHessian_eq_sum_curlIncrements _ W _ hτ, Finset.sum_singleton,
      sum_curlIncrements]
  have hG0 (p : LatticePlaquette (ι → ZMod n) ι) :
      τᵣ (List.expProdDeriv₂ (curlIncrements (Pi.single · 1) W 0 p) *
          ((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A)) -
        (τ ((curlIncrements (Pi.single · 1) W 0 p).sum ^ 2)).re = 0 := by
    simp [curlIncrements, List.expProdDeriv₂]
  -- the increments of a plaquette read its four links
  have hcong (p : LatticePlaquette (ι → ZMod n) ι)
      (Y Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
      (h : ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), Y l = Z l) :
      curlIncrements (Pi.single · 1) W Y p = curlIncrements (Pi.single · 1) W Z p := by
    rw [pathLinks_squareWord] at h
    have h1 : Y ⟨p.site, p.dir1⟩ = Z ⟨p.site, p.dir1⟩ := h _ (by simp)
    have h2 : Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ = Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ :=
      h _ (by simp)
    have h3 : Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ = Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ :=
      h _ (by simp)
    have h4 : Y ⟨p.site, p.dir2⟩ = Z ⟨p.site, p.dir2⟩ := h _ (by simp)
    simp only [curlIncrements, h1, h2, h3, h4]
  -- the fields with given coordinates
  let Yf : (((ι → ZMod n) × ι) × κ → ℝ) → LatticeLink (ι → ZMod n) ι → selfAdjoint A :=
    fun x l ↦ ∑ c, x ((l.site, l.dir), c) • b c
  have hrepr (x : ((ι → ZMod n) × ι) × κ → ℝ) (l : LatticeLink (ι → ZMod n) ι) (c : κ) :
      b.repr (Yf x l) c = x ((l.site, l.dir), c) := by
    simp only [Yf, b.repr_sum_self]
  have hF (x : ((ι → ZMod n) × ι) × κ → ℝ) :
      star (fun r ↦ ((x r : ℝ) : ℂ)) ⬝ᵥ
          (hessianCurlDefect b τ htr hb W *ᵥ fun r ↦ ((x r : ℝ) : ℂ)) =
        ((∑ p : LatticePlaquette (ι → ZMod n) ι,
          (backgroundHessian (Pi.single · 1) W τᵣ {p} (Yf x) -
            (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Yf x l : A)) p.site p.dir1
              p.dir2 ^ 2)).re) : ℝ) : ℂ) := by
    have hc : (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Yf x ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
        fun r ↦ ((x r : ℝ) : ℂ) := funext fun r ↦ by simp only [Yf, b.repr_sum_self, Prod.mk.eta]
    rw [← hc]
    exact star_dotProduct_hessianCurlDefect_mulVec_eq_sum_plaquette b τ htr hb W (Yf x)
  -- polarisation at the unit vectors
  have hsym : hessianCurlDefect b τ htr hb W j i = hessianCurlDefect b τ htr hb W i j := by
    rw [← (isHermitian_hessianCurlDefect b τ htr hb W).apply i j, Complex.star_def]
    exact (Complex.conj_eq_iff_im.2 (im_hessianCurlDefect_apply b τ htr hb W j i)).symm
  have hsingle' (a r : ((ι → ZMod n) × ι) × κ) :
      ((Pi.single (M := fun _ ↦ ℝ) a 1 r : ℝ) : ℂ) = Pi.single (M := fun _ ↦ ℂ) a 1 r := by
    by_cases h : r = a
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  have hsingle (a : ((ι → ZMod n) × ι) × κ) :
      (fun r ↦ ((Pi.single (M := fun _ ↦ ℝ) a 1 r : ℝ) : ℂ)) = Pi.single (M := fun _ ↦ ℂ) a 1 :=
    funext (hsingle' a)
  have hstar (a : ((ι → ZMod n) × ι) × κ) :
      star (Pi.single (M := fun _ ↦ ℂ) a 1) = Pi.single a 1 := by
    funext r
    by_cases h : r = a
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  have hent (a a' : ((ι → ZMod n) × ι) × κ) :
      star (Pi.single (M := fun _ ↦ ℂ) a 1) ⬝ᵥ (hessianCurlDefect b τ htr hb W *ᵥ Pi.single a' 1) =
        hessianCurlDefect b τ htr hb W a a' := by
    rw [hstar, single_one_dotProduct, mulVec_single_one]
    rfl
  have hpol : hessianCurlDefect b τ htr hb W i j = ((1 / 2 : ℝ) : ℂ) *
      (star (Pi.single (M := fun _ ↦ ℂ) i 1 + Pi.single j 1) ⬝ᵥ
          (hessianCurlDefect b τ htr hb W *ᵥ (Pi.single i 1 + Pi.single j 1)) -
        star (Pi.single (M := fun _ ↦ ℂ) i 1) ⬝ᵥ (hessianCurlDefect b τ htr hb W *ᵥ Pi.single i 1) -
        star (Pi.single (M := fun _ ↦ ℂ) j 1) ⬝ᵥ
          (hessianCurlDefect b τ htr hb W *ᵥ Pi.single j 1)) := by
    rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [hent]
    rw [hsym]
    push_cast
    ring
  have h1 := hF (Pi.single i 1 + Pi.single j 1)
  have h2 := hF (Pi.single i 1)
  have h3 := hF (Pi.single j 1)
  have hw : (fun r ↦ (((Pi.single i 1 + Pi.single j 1 : ((ι → ZMod n) × ι) × κ → ℝ) r : ℝ) :
      ℂ)) = Pi.single (M := fun _ ↦ ℂ) i 1 + Pi.single j 1 :=
    funext fun r ↦ by simp only [Pi.add_apply, Complex.ofReal_add, hsingle']
  rw [hw] at h1
  rw [hsingle] at h2 h3
  rw [hpol, h1, h2, h3, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  -- the polar term of a plaquette
  have hsplit (l : LatticeLink (ι → ZMod n) ι) :
      Yf (Pi.single i 1 + Pi.single j 1) l = Yf (Pi.single i 1) l + Yf (Pi.single j 1) l := by
    simp only [Yf, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hzero (a : ((ι → ZMod n) × ι) × κ) (p : LatticePlaquette (ι → ZMod n) ι)
      (ha : (⟨a.1.1, a.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∉
        pathLinks (Pi.single · 1) p.site (squareWord p)) :
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), Yf (Pi.single a 1) l = 0 := by
    intro l hl
    simp only [Yf]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hne : ((l.site, l.dir), c) ≠ a := by
      rintro rfl
      exact ha hl
    rw [Pi.single_eq_of_ne hne, zero_smul]
  have hvan (p : LatticePlaquette (ι → ZMod n) ι)
      (hp : ¬ ((⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p) ∧
        (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p))) :
      backgroundHessian (Pi.single · 1) W τᵣ {p} (Yf (Pi.single i 1 + Pi.single j 1)) -
          (τ (covariantSquareCurl (Pi.single · 1) W
            (fun l ↦ (Yf (Pi.single i 1 + Pi.single j 1) l : A)) p.site p.dir1 p.dir2 ^ 2)).re -
        (backgroundHessian (Pi.single · 1) W τᵣ {p} (Yf (Pi.single i 1)) -
          (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Yf (Pi.single i 1) l : A)) p.site
            p.dir1 p.dir2 ^ 2)).re) -
        (backgroundHessian (Pi.single · 1) W τᵣ {p} (Yf (Pi.single j 1)) -
          (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Yf (Pi.single j 1) l : A)) p.site
            p.dir1 p.dir2 ^ 2)).re) = 0 := by
    rw [hG, hG, hG]
    rcases not_and_or.1 hp with hi | hj
    · have e1 : curlIncrements (Pi.single · 1) W (Yf (Pi.single i 1 + Pi.single j 1)) p =
          curlIncrements (Pi.single · 1) W (Yf (Pi.single j 1)) p :=
        hcong p _ _ fun l hl ↦ by rw [hsplit, hzero i p hi l hl, zero_add]
      have e2 : curlIncrements (Pi.single · 1) W (Yf (Pi.single i 1)) p =
          curlIncrements (Pi.single · 1) W 0 p :=
        hcong p _ _ fun l hl ↦ hzero i p hi l hl
      rw [e1, e2, hG0]
      ring
    · have e1 : curlIncrements (Pi.single · 1) W (Yf (Pi.single i 1 + Pi.single j 1)) p =
          curlIncrements (Pi.single · 1) W (Yf (Pi.single i 1)) p :=
        hcong p _ _ fun l hl ↦ by rw [hsplit, hzero j p hj l hl, add_zero]
      have e2 : curlIncrements (Pi.single · 1) W (Yf (Pi.single j 1)) p =
          curlIncrements (Pi.single · 1) W 0 p :=
        hcong p _ _ fun l hl ↦ hzero j p hj l hl
      rw [e1, e2, hG0]
      ring
  -- the bound of the polar term of a plaquette
  have hY (x : ((ι → ZMod n) × ι) × κ → ℝ) {s : ℝ} (hx : ∀ a, ∑ c, x (a, c) ^ 2 ≤ s ^ 2) :
      ∀ l, (τ ((Yf x l : A) ^ 2)).re ≤ s ^ 2 := fun l ↦ by
    have ht : (τ ((Yf x l : A) ^ 2)).re = ∑ c, b.repr (Yf x l) c ^ 2 := by
      simp only [sq]
      exact selfAdjoint.trace_mul_eq_sum_repr_mul hb (Yf x l) (Yf x l)
    rw [ht]
    simp only [hrepr]
    exact hx (l.site, l.dir)
  have hfib (x : ((ι → ZMod n) × ι) × κ → ℝ) (a : (ι → ZMod n) × ι) :
      ∑ c, x (a, c) ^ 2 ≤ ∑ r, x r ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun a ↦ ∑ c, x (a, c) ^ 2)
      (fun a _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg _) (mem_univ a)
  have hone (a : ((ι → ZMod n) × ι) × κ) : ∑ r, (Pi.single (M := fun _ ↦ ℝ) a 1 r) ^ 2 = 1 := by
    rw [Finset.sum_eq_single a (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr])
      (fun h ↦ absurd (mem_univ a) h)]
    simp
  have hx1 (a : ((ι → ZMod n) × ι) × κ) :
      ∀ a', ∑ c, (Pi.single (M := fun _ ↦ ℝ) a 1) (a', c) ^ 2 ≤ 1 ^ 2 := fun a' ↦
    (hfib _ a').trans_eq (by rw [hone, one_pow])
  have hx2 : ∀ a', ∑ c, (Pi.single i 1 + Pi.single j 1 : ((ι → ZMod n) × ι) × κ → ℝ) (a', c) ^ 2 ≤
      2 ^ 2 := by
    intro a'
    refine (hfib _ a').trans ?_
    calc ∑ r, (Pi.single i 1 + Pi.single j 1 : ((ι → ZMod n) × ι) × κ → ℝ) r ^ 2 ≤
          ∑ r, (2 * (Pi.single (M := fun _ ↦ ℝ) i 1 r) ^ 2 +
            2 * (Pi.single (M := fun _ ↦ ℝ) j 1 r) ^ 2) :=
        Finset.sum_le_sum fun r _ ↦ by rw [Pi.add_apply]; exact hsq2 _ _
      _ = 2 ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hone, hone]
        norm_num
  have hbd (p : LatticePlaquette (ι → ZMod n) ι) :
      |backgroundHessian (Pi.single · 1) W τᵣ {p} (Yf (Pi.single i 1 + Pi.single j 1)) -
          (τ (covariantSquareCurl (Pi.single · 1) W
            (fun l ↦ (Yf (Pi.single i 1 + Pi.single j 1) l : A)) p.site p.dir1 p.dir2 ^ 2)).re -
        (backgroundHessian (Pi.single · 1) W τᵣ {p} (Yf (Pi.single i 1)) -
          (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Yf (Pi.single i 1) l : A)) p.site
            p.dir1 p.dir2 ^ 2)).re) -
        (backgroundHessian (Pi.single · 1) W τᵣ {p} (Yf (Pi.single j 1)) -
          (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Yf (Pi.single j 1) l : A)) p.site
            p.dir1 p.dir2 ^ 2)).re)| ≤
        96 * ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ := by
    have b1 := abs_backgroundHessian_singleton_sub_le τ htr W p
      (Yf (Pi.single i 1 + Pi.single j 1)) (s := 2) (by norm_num) (hY _ hx2)
    have b2 := abs_backgroundHessian_singleton_sub_le τ htr W p (Yf (Pi.single i 1)) (s := 1)
      (by norm_num) (hY _ (hx1 i))
    have b3 := abs_backgroundHessian_singleton_sub_le τ htr W p (Yf (Pi.single j 1)) (s := 1)
      (by norm_num) (hY _ (hx1 j))
    have e1 := abs_le.1 (b1.trans_eq (by norm_num : 16 * (2 : ℝ) ^ 2 *
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ =
        64 * ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖))
    have e2 := abs_le.1 (b2.trans_eq (by norm_num : 16 * (1 : ℝ) ^ 2 *
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ =
        16 * ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖))
    have e3 := abs_le.1 (b3.trans_eq (by norm_num : 16 * (1 : ℝ) ^ 2 *
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ =
        16 * ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖))
    exact abs_le.2 ⟨by linarith only [e1.1, e2.2, e3.2], by linarith only [e1.2, e2.1, e3.1]⟩
  have hterm (p : LatticePlaquette (ι → ZMod n) ι) :
      |backgroundHessian (Pi.single · 1) W τᵣ {p} (Yf (Pi.single i 1 + Pi.single j 1)) -
          (τ (covariantSquareCurl (Pi.single · 1) W
            (fun l ↦ (Yf (Pi.single i 1 + Pi.single j 1) l : A)) p.site p.dir1 p.dir2 ^ 2)).re -
        (backgroundHessian (Pi.single · 1) W τᵣ {p} (Yf (Pi.single i 1)) -
          (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Yf (Pi.single i 1) l : A)) p.site
            p.dir1 p.dir2 ^ 2)).re) -
        (backgroundHessian (Pi.single · 1) W τᵣ {p} (Yf (Pi.single j 1)) -
          (τ (covariantSquareCurl (Pi.single · 1) W (fun l ↦ (Yf (Pi.single j 1) l : A)) p.site
            p.dir1 p.dir2 ^ 2)).re)| ≤
        if (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
              pathLinks (Pi.single · 1) p.site (squareWord p) ∧
            (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
              pathLinks (Pi.single · 1) p.site (squareWord p) then
          96 * ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ else 0 := by
    by_cases hp : (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p) ∧
        (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p)
    · rw [ite_eq_left hp]
      exact hbd p
    · rw [ite_eq_right hp, hvan p hp, abs_zero]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hterm p) (by norm_num)).trans_eq ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  ring

/-- **An entry of `Δ'` vanishes unless one plaquette contains both links** (the source's operator
is on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links
of the torus): for `b` orthonormal for the real part of `τ`, if `Δ'(r, r') ≠ 0` then some
plaquette has the links of `r` and of `r'` on its boundary
(`norm_hessianCurlDefect_apply_le_sum_plaquette`). -/
theorem exists_mem_pathLinks_of_hessianCurlDefect_apply_ne_zero (i j : ((ι → ZMod n) × ι) × κ)
    (h : hessianCurlDefect b τ htr hb W i j ≠ 0) :
    ∃ p : LatticePlaquette (ι → ZMod n) ι,
      (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p) ∧
        (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p) := by
  by_contra hne
  have hD := norm_hessianCurlDefect_apply_le_sum_plaquette b τ htr hb W i j
  have hempty : univ.filter (fun p : LatticePlaquette (ι → ZMod n) ι ↦
      (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p) ∧
        (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun p _ hp ↦ hne ⟨p, hp⟩
  rw [hempty, Finset.sum_empty, mul_zero] at hD
  exact h (norm_le_zero_iff.1 hD)

/-- **Two links of one plaquette have corners within layer distance `2 d + 2`**: for nested
domains made of blocks, if the links `l`, `l'` are on the boundary of the plaquette `p`, the
corners of their base sites are within `2 #ι + 2` in the layer distance. The base sites are `p`'s
site or one step from it (`site_eq_or_of_mem_pathLinks_squareWord`), a step costs at most `1`
(`layerDist_add_single_le`), and a site is within `#ι` of its corner
(`layerDist_layerCorner_le`). -/
theorem layerDist_layerCorner_le_of_mem_pathLinks_squareWord (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j)
    (p : LatticePlaquette (ι → ZMod n) ι) {l l' : LatticeLink (ι → ZMod n) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) p.site (squareWord p))
    (hl' : l' ∈ pathLinks (Pi.single · 1) p.site (squareWord p)) :
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω l.site) (layerCorner L k Ω l'.site) ≤
      2 * Fintype.card ι + 2 := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hstep (m : LatticeLink (ι → ZMod n) ι)
      (hm : m ∈ pathLinks (Pi.single · 1) p.site (squareWord p)) :
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω p.site m.site ≤ 1 := by
    have h1 (μ : ι) : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω p.site (p.site + Pi.single μ 1) ≤ 1 :=
      (layerDist_add_single_le hL p.site μ).1.trans
        (inv_le_one_of_one_le₀ (one_le_layerScale hL p.site))
    rcases site_eq_or_of_mem_pathLinks_squareWord (Pi.single · 1) p hm with h | h | h
    · rw [h, layerDist_self hL0]
      norm_num
    · rw [h]
      exact h1 p.dir1
    · rw [h]
      exact h1 p.dir2
  have c1 := layerDist_layerCorner_le hL hΩ hblock l.site
  have c2 := layerDist_layerCorner_le hL hΩ hblock l'.site
  rw [layerDist_comm hL0] at c2
  have s1 := hstep l hl
  rw [layerDist_comm hL0] at s1
  have s2 := hstep l' hl'
  have t1 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0
    (layerCorner L k Ω l.site) l.site (layerCorner L k Ω l'.site)
  have t2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0
    l.site p.site (layerCorner L k Ω l'.site)
  have t3 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0
    p.site l'.site (layerCorner L k Ω l'.site)
  linarith only [c1, c2, s1, s2, t1, t2, t3]

/-- **`Δ'` has range `2 d + 2` between corners** (the source's operator is on a domain with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): for
`b` orthonormal for the real part of `τ` and nested domains made of blocks, if `Δ'(r, r') ≠ 0` the
corners of the base sites of the links of `r` and `r'` are within `2 #ι + 2` in the layer
distance: one plaquette contains both links
(`exists_mem_pathLinks_of_hessianCurlDefect_apply_ne_zero`,
`layerDist_layerCorner_le_of_mem_pathLinks_squareWord`). This is the locality premise on the
local part of `norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local` at
`E_loc = Δ'` and `R = 2 d + 2`. -/
theorem layerDist_layerCorner_le_add_two_of_hessianCurlDefect_ne_zero (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j)
    (i j : ((ι → ZMod n) × ι) × κ) (h : hessianCurlDefect b τ htr hb W i j ≠ 0) :
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω i.1.1) (layerCorner L k Ω j.1.1) ≤
      2 * Fintype.card ι + 2 :=
  (exists_mem_pathLinks_of_hessianCurlDefect_apply_ne_zero b τ htr hb W i j h).elim fun p hp ↦ by
    have h' := layerDist_layerCorner_le_of_mem_pathLinks_squareWord L k Ω hL hΩ hblock p hp.1 hp.2
    dsimp only at h'
    exact h'

/-- **The rows of `Δ'` with the weight `ℓ²`** (the source's operator is on a domain with Dirichlet
conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus; the hypothesis is
the smallness of the plaquette defects of the field `W` itself, not the source's (3.35)): for `b`
orthonormal for the real part of `τ`, nested domains with separation `ϱ ≥ 4 L` and
`‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` for every plaquette, every row of `Δ' = H - ½ Cᴴ C` ((3.10), p. 392)
satisfies `∑_{r'} ‖Δ'(r, r')‖ ℓ(r')² ≤ 384 (d - 1) #κ L² κ₁`, `ℓ(r')` the scale of the base site
of the link of `r'`. The entries live on the plaquettes containing both links
(`norm_hessianCurlDefect_apply_le_sum_plaquette`); a link of `p` has scale at most `L ℓ(p)`
(`layerScale_le_mul_of_torusDist_le_two`); the boundary of `p` carries at most `4 #κ`
coordinates and a link lies on `2 (d - 1)` plaquettes (`sum_count_pathLinks_squareWord`). This is
the row premise on the local part of
`norm_euclideanField_inv_oneFormOperator_add_le_of_cellKernel_local` at `E_loc = Δ'`, linear in
`κ₁`. -/
theorem sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_mul {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (i : ((ι → ZMod n) × ι) × κ) :
    ∑ j, ‖hessianCurlDefect b τ htr hb W i j‖ * layerScale L k Ω j.1.1 ^ 2 ≤
      384 * ((Fintype.card ι - 1 : ℕ) : ℝ) * Fintype.card κ * (L : ℝ) ^ 2 * κ₁ := by
  have hL0 : 0 < L := hL
  have hC : 0 ≤ κ₁ * (L : ℝ) ^ 2 := mul_nonneg hκ₁ (sq_nonneg _)
  -- a link of a plaquette has scale at most `L` times the plaquette's
  have hscale (p : LatticePlaquette (ι → ZMod n) ι) (x : ι → ZMod n) (μ : ι)
      (hl : (⟨x, μ⟩ : LatticeLink (ι → ZMod n) ι) ∈
        pathLinks (Pi.single · 1) p.site (squareWord p)) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
          layerScale L k Ω x ^ 2 ≤ κ₁ * (L : ℝ) ^ 2 := by
    have hs := site_eq_or_of_mem_pathLinks_squareWord (Pi.single · 1) p hl
    dsimp only at hs
    have hd : torusDist x p.site ≤ 2 := by
      rcases hs with h | h | h <;> rw [h]
      · rw [torusDist_self]
        norm_num
      · rw [torusDist_comm]
        exact (torusDist_add_single_le p.site p.dir1).trans (by norm_num)
      · rw [torusDist_comm]
        exact (torusDist_add_single_le p.site p.dir2).trans (by norm_num)
    have h1 := layerScale_le_mul_of_torusDist_le_two hL hΩ hsep hϱ hd
    have hp : 0 < layerScale L k Ω p.site := layerScale_pos hL0 p.site
    have hx : 0 ≤ layerScale L k Ω x := (layerScale_pos hL0 x).le
    calc ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
          layerScale L k Ω x ^ 2 ≤
        κ₁ / layerScale L k Ω p.site ^ 2 * (L * layerScale L k Ω p.site) ^ 2 :=
          mul_le_mul (hW p) (pow_le_pow_left₀ hx h1 2) (sq_nonneg _)
            (div_nonneg hκ₁ (sq_nonneg _))
      _ = κ₁ * (L : ℝ) ^ 2 := by
          rw [mul_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hp.ne')]
          ring
  -- the coordinates on the boundary of a plaquette
  have hcard (p : LatticePlaquette (ι → ZMod n) ι) :
      ((univ.filter fun j : ((ι → ZMod n) × ι) × κ ↦
        (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p)).card : ℝ) ≤ 4 * Fintype.card κ := by
    have h4 : (pathLinks (Pi.single · 1) p.site (squareWord p)).length = 4 := by
      simp [pathLinks_squareWord]
    have h := Finset.card_le_card_of_injOn
      (fun j : ((ι → ZMod n) × ι) × κ ↦ ((⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι), j.2))
      (s := univ.filter fun j : ((ι → ZMod n) × ι) × κ ↦
        (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p))
      (t := (pathLinks (Pi.single · 1) p.site (squareWord p)).toFinset ×ˢ (univ : Finset κ))
      (fun j hj ↦ Finset.mem_product.2 ⟨List.mem_toFinset.2 (Finset.mem_filter.1 hj).2,
        Finset.mem_univ _⟩)
      (fun j _ j' _ hjj ↦ by
        simp only [Prod.mk.injEq, LatticeLink.mk.injEq] at hjj
        exact Prod.ext (Prod.ext hjj.1.1 hjj.1.2) hjj.2)
    rw [Finset.card_product, Finset.card_univ] at h
    have ht := (List.toFinset_card_le
      (l := pathLinks (Pi.single · 1) p.site (squareWord p))).trans_eq h4
    exact_mod_cast h.trans (Nat.mul_le_mul ht le_rfl)
  -- the plaquettes of a link
  have hcount (l : LatticeLink (ι → ZMod n) ι) (C : ℝ) (hC0 : 0 ≤ C) :
      ∑ p : LatticePlaquette (ι → ZMod n) ι,
          (if l ∈ pathLinks (Pi.single · 1) p.site (squareWord p) then C else 0) ≤
        C * ((2 * (Fintype.card ι - 1) : ℕ) : ℝ) := by
    rw [← sum_count_pathLinks_squareWord (Pi.single · 1) l, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases h : l ∈ pathLinks (Pi.single · 1) p.site (squareWord p)
    · rw [ite_eq_left h]
      exact le_mul_of_one_le_right hC0
        (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (List.count_pos_iff.2 h).ne'))
    · rw [ite_eq_right h]
      exact mul_nonneg hC0 (Nat.cast_nonneg _)
  -- one plaquette's share of the row
  have hper (p : LatticePlaquette (ι → ZMod n) ι) :
      ∑ j : ((ι → ZMod n) × ι) × κ,
          (if (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                pathLinks (Pi.single · 1) p.site (squareWord p) ∧
              (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                pathLinks (Pi.single · 1) p.site (squareWord p) then
            ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
              layerScale L k Ω j.1.1 ^ 2 else 0) ≤
        if (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
            pathLinks (Pi.single · 1) p.site (squareWord p) then
          4 * Fintype.card κ * (κ₁ * (L : ℝ) ^ 2) else 0 := by
    by_cases hi : (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
        pathLinks (Pi.single · 1) p.site (squareWord p)
    · rw [ite_eq_left hi]
      calc ∑ j : ((ι → ZMod n) × ι) × κ,
            (if (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                  pathLinks (Pi.single · 1) p.site (squareWord p) ∧
                (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                  pathLinks (Pi.single · 1) p.site (squareWord p) then
              ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
                layerScale L k Ω j.1.1 ^ 2 else 0) ≤
          ∑ j : ((ι → ZMod n) × ι) × κ,
            (if (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                pathLinks (Pi.single · 1) p.site (squareWord p) then
              κ₁ * (L : ℝ) ^ 2 else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hj : (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                pathLinks (Pi.single · 1) p.site (squareWord p)
            · rw [ite_eq_left ⟨hi, hj⟩, ite_eq_left hj]
              exact hscale p j.1.1 j.1.2 hj
            · rw [ite_eq_right (fun h ↦ hj h.2), ite_eq_right hj]
        _ = ((univ.filter fun j : ((ι → ZMod n) × ι) × κ ↦
              (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                pathLinks (Pi.single · 1) p.site (squareWord p)).card : ℝ) *
              (κ₁ * (L : ℝ) ^ 2) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * Fintype.card κ * (κ₁ * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (hcard p) hC
    · rw [ite_eq_right hi]
      exact (Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi h.1).le
  have hD := fun j ↦ norm_hessianCurlDefect_apply_le_sum_plaquette b τ htr hb W i j
  calc ∑ j, ‖hessianCurlDefect b τ htr hb W i j‖ * layerScale L k Ω j.1.1 ^ 2 ≤
        ∑ j : ((ι → ZMod n) × ι) × κ, 48 * ∑ p : LatticePlaquette (ι → ZMod n) ι,
          (if (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                pathLinks (Pi.single · 1) p.site (squareWord p) ∧
              (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                pathLinks (Pi.single · 1) p.site (squareWord p) then
            ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
              layerScale L k Ω j.1.1 ^ 2 else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine (mul_le_mul_of_nonneg_right (hD j) (sq_nonneg _)).trans_eq ?_
        rw [Finset.sum_filter, mul_assoc, Finset.sum_mul]
        simp only [ite_mul, zero_mul]
    _ = 48 * ∑ p : LatticePlaquette (ι → ZMod n) ι, ∑ j : ((ι → ZMod n) × ι) × κ,
          (if (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                pathLinks (Pi.single · 1) p.site (squareWord p) ∧
              (⟨j.1.1, j.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
                pathLinks (Pi.single · 1) p.site (squareWord p) then
            ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
              layerScale L k Ω j.1.1 ^ 2 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 48 * ∑ p : LatticePlaquette (ι → ZMod n) ι,
          (if (⟨i.1.1, i.1.2⟩ : LatticeLink (ι → ZMod n) ι) ∈
              pathLinks (Pi.single · 1) p.site (squareWord p) then
            4 * Fintype.card κ * (κ₁ * (L : ℝ) ^ 2) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hper p) (by norm_num)
    _ ≤ 48 * (4 * Fintype.card κ * (κ₁ * (L : ℝ) ^ 2) *
          ((2 * (Fintype.card ι - 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hcount _ _ (mul_nonneg (by positivity) hC)) (by norm_num)
    _ = 384 * ((Fintype.card ι - 1 : ℕ) : ℝ) * Fintype.card κ * (L : ℝ) ^ 2 * κ₁ := by
        push_cast
        ring

/-- **`Δ'_π` is `H` on the gauge directions of `N(Q')`** (T. Bałaban, CMP 99 (1985), 389, p. 419:
`Δ'_π = H - Δ_π` and `Δ_π` vanishes on the gauge directions `D λ` with `Q' λ = 0`; the source's
operator is on a domain with Dirichlet conditions, p. 417, here the torus is the first domain):
under the hypotheses of `add_hessianCurlCorrection_mulVec_torusDiff_eq_zero` (`Q' λ = 0`, `G'`
and `Q' G'² Q'*` invertible, `Q'` reading each cell on its sites),
`Δ'_π (D λ) = H (D λ)`, `D` the covariant differences at `Ad W`. The size of `Δ'_π` on these
directions is thus that of the Hessian response `H D λ`, the current form of (3.116)–(3.117)
(`torusHessianMatrix_mul_torusDiffMatrix_adjointColour`); it has no averaging gain. -/
theorem hessianGaugeDefect_mulVec_torusDiff_eq (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω (𝒰 W) Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω (𝒰 W) Q' a))
    {l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ}
    (hl : averageOn univ L k Ω Q' *ᵥ l = 0) :
    hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ
        ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *ᵥ l) =
      torusHessianMatrix b τᵣ W *ᵥ ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *ᵥ l) := by
  have h0 := add_hessianCurlCorrection_mulVec_torusDiff_eq_zero L k Ω b τ htr hb W Q' a hgeom
    hsupp hB hK hl
  simp only [hessianCurlCorrection, add_sub_cancel] at h0
  rw [hessianGaugeDefect, sub_mulVec, h0, sub_zero]

end LatticeGauge.Multiscale

open Finset Matrix LatticeGauge LatticeGauge.Multiscale in
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder in
/-- **The range and the rows of `Δ'` at a curved background** (a witness of
`layerDist_layerCorner_le_add_two_of_hessianCurlDefect_ne_zero` and
`sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_mul` at a non-flat field): on the torus
`(ℤ/2)²` at depth `0` (one layer, `ℓ = 1`), for `A = M₁(ℂ)` with the trace
(`Matrix.tracePositiveLinearMap`) and its orthonormal Hermitian basis (`Matrix.hermitianBasis`,
`Matrix.re_trace_hermitianBasis_mul`), the field `W` equal to `-1` on the link `⟨0, 0⟩` and to `1`
on every other link is not constant, has `W(∂p) = -1 ≠ 1` on the plaquette `⟨0, 0, 1⟩`, and
satisfies `‖W(∂p) - 1‖ ≤ 2 ℓ(p)⁻²` on every plaquette (`‖u - 1‖ ≤ 2` for a unitary); the nesting
and separation premises are empty at depth `0`; both lemmas then hold at `W`, every `L ≥ 1`:
range `2 d + 2` and rows `∑_{r'} ‖Δ'(r, r')‖ ℓ(r')² ≤ 384 (d - 1) #κ L² · 2`.
Exercises: (iii) NON-DEGENERACY: the background is curved and not constant, both conjuncts stated
in the same example, with every premise of the two lemmas (i); nothing is claimed about the size of
`Δ'` at `W`. -/
example (L : ℕ) (hL : 1 ≤ L) :
    ∃ W : LatticeLink (Fin 2 → ZMod 2) (Fin 2) → unitary (Matrix (Fin 1) (Fin 1) ℂ),
    W ⟨0, 0⟩ ≠ W ⟨0, 1⟩ ∧
    plaquetteHolonomy (Pi.single · 1) W ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
    (∀ p : LatticePlaquette (Fin 2 → ZMod 2) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 1) (Fin 1) ℂ)) :
          Matrix (Fin 1) (Fin 1) ℂ) - 1‖ ≤
        2 / layerScale L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 2))) p.site ^ 2) ∧
    ∀ i : ((Fin 2 → ZMod 2) × Fin 2) × (Fin 1 × Fin 1),
      (∀ j, hessianCurlDefect hermitianBasis (tracePositiveLinearMap (Fin 1) ℂ ℂ)
          tracePositiveLinearMap_mul_comm (fun c c' ↦ by
            rw [reCLM_comp_tracePositiveLinearMap_eq_reTrace, reTrace_apply]
            exact re_trace_hermitianBasis_mul c c') W i j ≠
            0 →
        layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 2 ↦
            (Pi.single μ 1 : Fin 2 → ZMod 2))) (L : ℝ) 0
            (fun _ ↦ (univ : Finset (Fin 2 → ZMod 2)))
          (layerCorner L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 2))) i.1.1)
          (layerCorner L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 2))) j.1.1) ≤
          2 * Fintype.card (Fin 2) + 2) ∧
      ∑ j, ‖hessianCurlDefect hermitianBasis (tracePositiveLinearMap (Fin 1) ℂ ℂ)
          tracePositiveLinearMap_mul_comm (fun c c' ↦ by
            rw [reCLM_comp_tracePositiveLinearMap_eq_reTrace, reTrace_apply]
            exact re_trace_hermitianBasis_mul c c') W i j‖ *
          layerScale L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 2))) j.1.1 ^ 2 ≤
        384 * ((Fintype.card (Fin 2) - 1 : ℕ) : ℝ) * Fintype.card (Fin 1 × Fin 1) *
          (L : ℝ) ^ 2 * 2 := by
  have hne : (-1 : unitary (Matrix (Fin 1) (Fin 1) ℂ)) ≠ 1 := by
    intro h
    have h' := congrArg (fun u : unitary (Matrix (Fin 1) (Fin 1) ℂ) ↦
      (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
    simp only [Unitary.coe_neg, OneMemClass.coe_one, one_apply_eq] at h'
    norm_num at h'
  have hW : ∀ (W : LatticeLink (Fin 2 → ZMod 2) (Fin 2) → unitary (Matrix (Fin 1) (Fin 1) ℂ))
      (p : LatticePlaquette (Fin 2 → ZMod 2) (Fin 2)),
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 1) (Fin 1) ℂ)) :
          Matrix (Fin 1) (Fin 1) ℂ) - 1‖ ≤
        2 / layerScale L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 2))) p.site ^ 2 := by
    intro W p
    have hl : layerScale L 0 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 2))) p.site = 1 := by
      simp [layerScale, layer]
    rw [hl, one_pow, div_one]
    refine (norm_sub_le _ _).trans ?_
    rw [CStarRing.norm_coe_unitary, CStarRing.norm_one]
    norm_num
  refine ⟨fun l ↦ if l = ⟨0, 0⟩ then -1 else 1, ?_, ?_, hW _, fun i ↦ ⟨fun j hj ↦ ?_, ?_⟩⟩
  · simpa using hne
  · simpa [plaquetteHolonomy, squareHolonomy] using hne
  · exact layerDist_layerCorner_le_add_two_of_hessianCurlDefect_ne_zero L 0 _ _ _ _ _ _ hL
      (fun j _ hj ↦ absurd hj (Nat.not_lt_zero j)) (fun j h1 h0 ↦ absurd h1 (by omega)) i j hj
  · exact sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_mul L 0 _ _ _ _ _ _
      zero_le_two hL (fun j _ hj ↦ absurd hj (Nat.not_lt_zero j)) (ϱ := 4 * L)
      (fun j _ hj ↦ absurd hj (Nat.not_lt_zero j)) le_rfl (hW _) i

/-- info:
'LatticeGauge.Multiscale.star_dotProduct_hessianCurlDefect_mulVec_eq_sum_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.star_dotProduct_hessianCurlDefect_mulVec_eq_sum_plaquette

/-- info:
'LatticeGauge.Multiscale.abs_backgroundHessian_singleton_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.abs_backgroundHessian_singleton_sub_le

/-- info:
'LatticeGauge.Multiscale.norm_hessianCurlDefect_apply_le_sum_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_hessianCurlDefect_apply_le_sum_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_mem_pathLinks_of_hessianCurlDefect_apply_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mem_pathLinks_of_hessianCurlDefect_apply_ne_zero

/-- info:
'LatticeGauge.Multiscale.layerDist_layerCorner_le_of_mem_pathLinks_squareWord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerDist_layerCorner_le_of_mem_pathLinks_squareWord

/-- info:
'LatticeGauge.Multiscale.layerDist_layerCorner_le_add_two_of_hessianCurlDefect_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerDist_layerCorner_le_add_two_of_hessianCurlDefect_ne_zero

/-- info:
'LatticeGauge.Multiscale.sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_mul

/-- info:
'LatticeGauge.Multiscale.hessianGaugeDefect_mulVec_torusDiff_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hessianGaugeDefect_mulVec_torusDiff_eq
