/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.FlatHessian
public import GibbsMeasure.Model.LatticeGauge.Abelian.Landau
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverage
public import GibbsMeasure.Model.LatticeGauge.Abelian.AxialCoercive
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Act
public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The current at the flat field and the Landau trick

T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, CMP 109 (1987),
(3.10)–(3.13), at the flat background.

**The staples are the curl of the curl** (`sum_pathSum_stapleWord`). On the torus `(ℤ/M)^ι` the
loops of the current (`stapleWord`) from a link `l`, summed over the directions and the two
orientations, are `(curlᵀ curl y)(l)`, the lattice `∂* ∂` (`curlMatrix` of
`Abelian/Gaussian.lean`). The proof pairs both sides with a field `y'`:
`⟨y', S y⟩ = ∑_p curl y'(p) curl y(p)` (`sum_mul_sum_pathSum_stapleWord`). It uses the ordered
curls (`ordCurl`), which are antisymmetric, the translation `x ↦ x + e ν` of the backward
staples, and the symmetrisation over ordered pairs of directions
(`sum_sum_eq_sum_lt_add_sum_diag`). For fields with values in a C⋆-algebra:
`sum_neg_I_smul_sum_pathGens_stapleWord`.

**The linear part of the current** (CMP 109 (3.11) at `U = 1`). Along `exp (i t Y)`, `Y`
self-adjoint, the current `J = ξ⁻³ ∑_{ν, ±} π (Im W^±_ν)` (`current`) has at `t = 0` the
derivative `ξ⁻³ ∑_{ν, ±} π (-i ∑ generators of the staple)` (`hasDerivAt_current_twistField_one`),
which on the torus is `ξ⁻³ π ((curlᵀ curl) Y)` (`hasDerivAt_current_twistField_one_eq`). With
`Y = ξ A` this is `ξ⁻² π (∂*∂ A)`, the `D_U^{ξ *} D_U^ξ A` of (3.11) at `U = 1`.

**The Landau trick** (CMP 109 (3.12)–(3.13)). With the centre-restriction projection `R`
(`Abelian.landauProjection`, onto `Δ N(Q′)` for `Q′` the restriction to the block centres: the
hard constraint `u(y) = 1` of CMP 99 (1985), 75, (1.14); Bałaban's Landau gauge is the block-mean
version below) and `P = 1 - R`:
* `∂*∂ + ∂ R ∂* = Δ_v - ∂ P ∂*` (`laplacianForm_sub_landauForm`, `P = landauComplement`),
  `Δ_v = ∂*∂ + ∂∂*` the vector Laplacian;
* `R v = 0` iff `Δ v` vanishes off the block centres (`landauProjection_mulVec_eq_zero_iff`), so
  a field is in the Landau gauge `R ∂* A = 0` iff its divergence is harmonic off the block
  centres (`landauGauge_mulVec_eq_zero_iff`); then `∂* A = P ∂* A`;
* in the Landau gauge `∂*∂ A = Δ_v A - ∂ P ∂* A`
  (`transpose_curlMatrix_mul_curlMatrix_mulVec_of_landauGauge`; for the Landau minimiser of CMP 95
  (1.103), `transpose_curlMatrix_mul_curlMatrix_mulVec_minimizer`; coordinatewise for algebra-valued
  fields, `matrixAct_curl_of_landauGauge`). For a self-adjoint field all of whose real
  coordinates are in the Landau gauge, the linear part of the current is
  `ξ⁻³ π (Δ_v Y - ∂ P ∂* Y)` (`hasDerivAt_current_twistField_one_of_landauGauge`).

**Which `R`.** Bałaban's Landau gauge (CMP 99 (1985), 75, (1.27), (1.38); CMP 99 (1985), 389,
(3.18)–(3.21)), `Matrix.landauProjectionOf ∂ Q′`, projects onto `Δ N(Q′)` with `Q′` the mean over
the blocks (transported by `U`;
at `U = 1` the carrier's `Abelian.iterSiteAverage`), not the restriction to the block centres of
`Abelian.landauProjection`. The trick holds for any such projection: `Matrix.landauTrick` for an
averaged complex (`Matrix.landauProjectionOf`), and in the gauge of block means, `R ∂* A = 0` iff
`Δ ∂* A ∈ ran Q′ᵀ` (`isLineLandauGauge_iff_exists_transpose_mulVec`), with
`∂*∂ A = Δ_v A - ∂ P ∂* A` (`transpose_curlMatrix_mul_curlMatrix_mulVec_of_isLineLandauGauge`,
`k` steps). The statements above with `Abelian.landauProjection` are the centre-restriction gauge.

The operator `∂ P ∂*` is Bałaban's `P₁`. `P` projects onto the fields whose Laplacian is carried
by the block centres, a space of dimension the number of blocks. The covariant version at
`U ≠ 1` (`D*D + D R D* = Δ_U - P₁ +` local lower-order terms, CMP 102b (180)) is not proved here.
-/

@[expose] public section

open Finset Matrix Complex
open scoped ComplexStarModule

namespace LatticeGauge

variable {X ι : Type*}

/-! ### Symmetrising over ordered pairs -/

section Pairs

/-- **A double sum over ordered pairs** is the sum over the pairs `μ < ν` of both orders plus the
diagonal. -/
theorem sum_sum_eq_sum_lt_add_sum_diag [Fintype ι] [LinearOrder ι] {R : Type*} [AddCommMonoid R]
    (F : ι → ι → R) :
    ∑ μ, ∑ ν, F μ ν = ∑ q : {q : ι × ι // q.1 < q.2}, (F q.1.1 q.1.2 + F q.1.2 q.1.1) +
      ∑ μ, F μ μ := by
  classical
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not univ
    (fun q : ι × ι ↦ q.1 < q.2), ← Finset.sum_filter_add_sum_filter_not
    (univ.filter fun q : ι × ι ↦ ¬q.1 < q.2) (fun q : ι × ι ↦ q.2 < q.1)]
  rw [Finset.sum_add_distrib, add_assoc]
  congr 1
  · exact (Finset.sum_subtype (univ.filter fun q : ι × ι ↦ q.1 < q.2)
      (p := fun q : ι × ι ↦ q.1 < q.2) (by simp) (fun q : ι × ι ↦ F q.1 q.2))
  · congr 1
    · refine Finset.sum_bij (fun q _ ↦ ⟨(q.2, q.1), by simp at *; tauto⟩) (by simp)
        (fun q hq q' hq' h ↦ by simp at h; ext <;> simp [h.1, h.2]) (fun q _ ↦ ?_) (by simp)
      exact ⟨(q.1.2, q.1.1), by simpa using ⟨le_of_lt q.2, q.2⟩, rfl⟩
    · refine Finset.sum_bij' (fun q _ ↦ q.1) (fun μ _ ↦ (μ, μ)) (by simp) (by simp)
        (fun q hq ↦ ?_) (by simp) (fun q hq ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
        exact Prod.ext rfl (le_antisymm hq.2 hq.1)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
        rw [show q.2 = q.1 from le_antisymm hq.1 hq.2]

end Pairs

/-! ### The staples of the current -/

section Staples

variable [AddCommGroup X] (e : ι → X)

/-- **The ordered curl** `y(x, μ) + y(x + e μ, ν) - y(x + e ν, μ) - y(x, ν)` of an ordered pair
of directions. -/
def ordCurl (y : LatticeLink X ι → ℝ) (x : X) (μ ν : ι) : ℝ :=
  y ⟨x, μ⟩ + y ⟨x + e μ, ν⟩ - y ⟨x + e ν, μ⟩ - y ⟨x, ν⟩

theorem ordCurl_swap (y : LatticeLink X ι → ℝ) (x : X) (μ ν : ι) :
    ordCurl e y x ν μ = -ordCurl e y x μ ν := by
  simp only [ordCurl]
  ring

theorem ordCurl_self (y : LatticeLink X ι → ℝ) (x : X) (μ : ι) : ordCurl e y x μ μ = 0 := by
  simp only [ordCurl]
  ring

theorem pathSum_stapleWord_true (y : LatticeLink X ι → ℝ) (x : X) (μ ν : ι) :
    Abelian.pathSum e y x (stapleWord μ ν true) = ordCurl e y x μ ν := by
  have h : x + e μ + e ν - e μ = x + e ν := by abel
  simp [stapleWord, Abelian.pathSum_cons, Abelian.pathSum_nil, stepTarget, ordCurl, h]
  ring

theorem pathSum_stapleWord_false (y : LatticeLink X ι → ℝ) (x : X) (μ ν : ι) :
    Abelian.pathSum e y x (stapleWord μ ν false) = -ordCurl e y (x - e ν) μ ν := by
  have h₁ : x + e μ - e ν - e μ = x - e ν := by abel
  have h₂ : x - e ν + e μ = x + e μ - e ν := by abel
  have h₃ : x - e ν + e ν = x := by abel
  simp [stapleWord, Abelian.pathSum_cons, Abelian.pathSum_nil, stepTarget, ordCurl, h₁, h₂, h₃]
  ring

variable [LinearOrder ι]

theorem ordCurl_eq_curl (y : LatticeLink X ι → ℝ) (p : LatticePlaquette X ι) :
    ordCurl e y p.site p.dir1 p.dir2 = Abelian.curl e y p :=
  (Abelian.curl_apply (e := e) y p).symm

variable [Fintype X] [Fintype ι]

/-- **The staples pair to the Maxwell form**: `∑_l y′(l) ∑_{ν, ±} (staple sums of y at l)
= ∑_p curl y′(p) curl y(p)`. -/
theorem sum_mul_sum_pathSum_stapleWord (y y' : LatticeLink X ι → ℝ) :
    ∑ l, y' l * ∑ ν, ∑ b : Bool, Abelian.pathSum e y l.site (stapleWord l.dir ν b) =
      ∑ p, Abelian.curl e y' p * Abelian.curl e y p := by
  -- the staples at `⟨x, μ⟩` are `∑_ν (c(x; μ, ν) - c(x - e ν; μ, ν))`
  have hS (l : LatticeLink X ι) : ∑ ν, ∑ b : Bool, Abelian.pathSum e y l.site
      (stapleWord l.dir ν b) = ∑ ν, (ordCurl e y l.site l.dir ν -
        ordCurl e y (l.site - e ν) l.dir ν) := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Fintype.sum_bool, pathSum_stapleWord_true, pathSum_stapleWord_false]
    ring
  simp_rw [hS, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [Abelian.sum_latticeLink_eq, Abelian.sum_latticeLink_eq]
  -- translate the backward staples
  have htr (μ ν : ι) : ∑ x, y' ⟨x, μ⟩ * ordCurl e y (x - e ν) μ ν =
      ∑ x, y' ⟨x + e ν, μ⟩ * ordCurl e y x μ ν := by
    refine Fintype.sum_equiv (Equiv.subRight (e ν)) _ _ fun x ↦ ?_
    simp [Equiv.subRight_apply, sub_add_cancel]
  -- collect the terms by ordered pairs of directions
  have hpair : ∑ μ, ∑ x, ∑ ν, y' ⟨x, μ⟩ * ordCurl e y x μ ν -
      ∑ μ, ∑ x, ∑ ν, y' ⟨x, μ⟩ * ordCurl e y (x - e ν) μ ν =
      ∑ μ, ∑ ν, ∑ x, (y' ⟨x, μ⟩ - y' ⟨x + e ν, μ⟩) * ordCurl e y x μ ν := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm (f := fun x ν ↦ y' ⟨x, μ⟩ * ordCurl e y x μ ν),
      Finset.sum_comm (f := fun x ν ↦ y' ⟨x, μ⟩ * ordCurl e y (x - e ν) μ ν),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [htr, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hpair, sum_sum_eq_sum_lt_add_sum_diag]
  have hdiag : ∑ μ, ∑ x, (y' ⟨x, μ⟩ - y' ⟨x + e μ, μ⟩) * ordCurl e y x μ μ = 0 :=
    Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun x _ ↦ by rw [ordCurl_self, mul_zero]
  rw [hdiag, add_zero, Abelian.sum_latticePlaquette_eq]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← ordCurl_eq_curl, ← ordCurl_eq_curl]
  simp only [ordCurl_swap e y x q.1.2 q.1.1]
  simp only [ordCurl]
  ring

variable {M : ℕ} [NeZero M]

/-- **The staples are `curlᵀ curl`**: on the torus `(ℤ/M)^ι`, the loops of the current from a link,
summed over the directions and orientations, are `(curlᵀ curl y)(l)`. -/
theorem sum_pathSum_stapleWord (y : LatticeLink (ι → ZMod M) ι → ℝ)
    (l : LatticeLink (ι → ZMod M) ι) :
    ∑ ν, ∑ b : Bool, Abelian.pathSum (Pi.single · 1) y l.site (stapleWord l.dir ν b) =
      ((Abelian.curlMatrix ι M)ᵀ *ᵥ (Abelian.curlMatrix ι M *ᵥ y)) l := by
  have h := sum_mul_sum_pathSum_stapleWord (Pi.single · (1 : ZMod M)) y (Pi.single l 1)
  rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by rw [Pi.single_eq_of_ne hl', zero_mul])
    (by simp), Pi.single_eq_same, one_mul] at h
  rw [h]
  simp only [mulVec, dotProduct, transpose_apply, Abelian.curlMatrix, LinearMap.toMatrix'_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have := congrFun (LinearMap.toMatrix'_mulVec (Abelian.curl (Pi.single · (1 : ZMod M))) y) p
  simp only [mulVec, dotProduct, LinearMap.toMatrix'_apply] at this
  rw [this]

variable {A : Type*} [CStarAlgebra A]

/-- **The staples of an algebra-valued field are `curlᵀ curl`**: `∑_{ν, ±} (-i) ∑ (step
generators of the staple)` is `(curlᵀ curl)` acting coordinatewise. -/
theorem sum_neg_I_smul_sum_pathGens_stapleWord
    (h : LatticeLink (ι → ZMod M) ι → A) (l : LatticeLink (ι → ZMod M) ι) :
    ∑ ν, ∑ b : Bool, -(I • (pathGens (Pi.single · 1) h l.site (stapleWord l.dir ν b)).sum) =
      matrixAct ((Abelian.curlMatrix ι M)ᵀ * Abelian.curlMatrix ι M) h l := by
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  rw [map_sub, sub_eq_zero, map_sum]
  simp_rw [map_sum, map_neg_I_smul_sum_pathGens]
  rw [sum_pathSum_stapleWord, mulVec_mulVec, matrixAct_apply, map_sum]
  simp only [mulVec, dotProduct, map_smul, smul_eq_mul]

end Staples

/-! ### The linear part of the current at the flat field -/

section Current

variable [AddCommGroup X] (e : ι → X) {A : Type*} [CStarAlgebra A]

theorem flatGenerators_eq_pathGens (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    flatGenerators e Y x w = pathGens e (fun l ↦ (Y l : A)) x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih => rw [flatGenerators, pathGens_cons, ih]; rfl

/-- The step generators of a self-adjoint field add up to a skew-adjoint element, whose imaginary
part is `-i` times it. -/
theorem imaginaryPart_sum_pathGens (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    (ℑ (pathGens e (fun l ↦ (Y l : A)) x w).sum : A) =
      -(I • (pathGens e (fun l ↦ (Y l : A)) x w).sum) := by
  have hs := sum_pathGens_star e (fun l ↦ (Y l : A)) x w
  simp only [selfAdjoint.star_val_eq] at hs
  have hs' : star (pathGens e (fun l ↦ (Y l : A)) x w).sum =
      -(pathGens e (fun l ↦ (Y l : A)) x w).sum := by
    have := congrArg star hs
    rw [star_neg, star_star] at this
    exact this
  rw [imaginaryPart_apply_coe, hs', sub_neg_eq_add, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul, neg_smul]

variable [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- **The linear part of the current at the flat field** (CMP 109 (3.11) at `U = 1`): along
`exp (i t Y)`, `Y` self-adjoint, the current has derivative
`ξ⁻³ ∑_{ν, ±} π ((-i) ∑ generators of the staple)` at `t = 0`. -/
theorem hasDerivAt_current_twistField_one (proj : A →L[ℂ] A) (ξ : ℝ)
    (Y : LatticeLink X ι → selfAdjoint A) (l : LatticeLink X ι) :
    HasDerivAt (fun t : ℝ ↦ current e proj ξ (twistField 1 (t • Y)) l)
      ((ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, proj (-(I • (pathGens e (fun l ↦ (Y l : A)) l.site
        (stapleWord l.dir ν b)).sum))) 0 := by
  simp only [current_unitary]
  refine HasDerivAt.const_smul _ (HasDerivAt.fun_sum fun ν _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_)
  set G := flatGenerators e Y l.site (stapleWord l.dir ν b)
  have hG : (fun t : ℝ ↦ proj (ℑ ((pathHolonomy e (twistField 1 (t • Y)) l.site
      (stapleWord l.dir ν b) : unitary A) : A) : A)) =
      fun t ↦ (proj.restrictScalars ℝ) (-I • (2 : ℝ)⁻¹ • (List.expProd G t -
        star (List.expProd G t))) := by
    funext t
    rw [coe_pathHolonomy_twistField_one, imaginaryPart_apply_coe]
    rfl
  rw [hG]
  have hd := List.hasDerivAt_expProd G 0
  rw [List.expProdDeriv_zero] at hd
  have h2 := ((hd.sub hd.star).const_smul ((2 : ℝ)⁻¹)).const_smul (-I)
  have h3 : HasDerivAt (fun t ↦ (proj.restrictScalars ℝ) (-I • (2 : ℝ)⁻¹ •
      (List.expProd G t - star (List.expProd G t))))
      ((proj.restrictScalars ℝ) (-I • (2 : ℝ)⁻¹ • (G.sum - star G.sum))) 0 :=
    (proj.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  convert h3 using 1
  have hGp : G = pathGens e (fun l ↦ (Y l : A)) l.site (stapleWord l.dir ν b) :=
    flatGenerators_eq_pathGens e Y _ _
  rw [ContinuousLinearMap.coe_restrictScalars', ← imaginaryPart_apply_coe, hGp,
    imaginaryPart_sum_pathGens]

variable {M : ℕ} [NeZero M]

/-- **The linear part of the current at the flat field is `ξ⁻³ π (∂*∂ Y)`** on the torus
`(ℤ/M)^ι`. -/
theorem hasDerivAt_current_twistField_one_eq (proj : A →L[ℂ] A) (ξ : ℝ)
    (Y : LatticeLink (ι → ZMod M) ι → selfAdjoint A) (l : LatticeLink (ι → ZMod M) ι) :
    HasDerivAt (fun t : ℝ ↦ current (Pi.single · 1) proj ξ (twistField 1 (t • Y)) l)
      ((ξ ^ 3)⁻¹ • proj (matrixAct ((Abelian.curlMatrix ι M)ᵀ * Abelian.curlMatrix ι M)
        (fun l ↦ (Y l : A)) l)) 0 := by
  convert hasDerivAt_current_twistField_one (Pi.single · 1) proj ξ Y l using 2
  rw [← sum_neg_I_smul_sum_pathGens_stapleWord, map_sum]
  simp_rw [map_sum]

end Current


/-! ### The Landau trick -/

section Landau

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

open Abelian

variable (ι L N) in
/-- **`P = 1 - R`**, the projection complementary to the centre-restriction projection
`Abelian.landauProjection` (the constraint of CMP 99 (1985), 75, (1.14)). -/
noncomputable def landauComplement : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ :=
  1 - landauProjection ι L N

/-- **CMP 109 (3.12)**: `∂*∂ + ∂ R ∂* = Δ_v - ∂ P ∂*`, with any mass term `a Q* Q` on both sides:
`laplacianForm a - landauForm a = ∂ P ∂*`. -/
theorem laplacianForm_sub_landauForm (a : ℝ) :
    laplacianForm ι L N a - landauForm ι L N a =
      gradientMatrix ι L N * landauComplement ι L N * (gradientMatrix ι L N)ᵀ := by
  rw [laplacianForm, landauForm, transpose_landauGauge_mul_self, landauComplement]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

theorem landauBasis_apply_eq (x : ι → ZMod (L * N)) (w : NonCentre ι L N) :
    LinearMap.toMatrix' (siteExtend ι L N) x w = if x = w.1 then 1 else 0 := by
  rw [LinearMap.toMatrix'_apply]
  simp only [siteExtend, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h₁ h₂ h₂
  · exact absurd (h₂ ▸ h₁) w.2
  · rfl
  · subst h₂; simp
  · rw [Pi.single_eq_of_ne]
    exact fun h ↦ h₂ (congrArg Subtype.val h)

theorem transpose_toMatrix'_siteExtend_mulVec (u : (ι → ZMod (L * N)) → ℝ)
    (w : NonCentre ι L N) : ((LinearMap.toMatrix' (siteExtend ι L N))ᵀ *ᵥ u) w = u w.1 := by
  simp only [mulVec, dotProduct, transpose_apply, landauBasis_apply_eq, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `(Kᵀ v)(w) = (Δ v)(w)`: the transpose of the columns `Δ λ`, `λ ∈ N(Q′)`, reads `Δ v` off the
block centres. -/
theorem transpose_landauBasis_mulVec (v : (ι → ZMod (L * N)) → ℝ) (w : NonCentre ι L N) :
    ((landauBasis ι L N)ᵀ *ᵥ v) w =
      ((gradientMatrix ι L N)ᵀ *ᵥ (gradientMatrix ι L N *ᵥ v)) w.1 := by
  rw [landauBasis, transpose_mul, transpose_mul, transpose_transpose, ← mulVec_mulVec,
    ← mulVec_mulVec]
  exact transpose_toMatrix'_siteExtend_mulVec _ w

/-- **`R v = 0` iff `Δ v` vanishes off the block centres.** -/
theorem landauProjection_mulVec_eq_zero_iff (v : (ι → ZMod (L * N)) → ℝ) :
    landauProjection ι L N *ᵥ v = 0 ↔
      ∀ x ∉ centres ι L N, ((gradientMatrix ι L N)ᵀ *ᵥ (gradientMatrix ι L N *ᵥ v)) x = 0 := by
  have hK : landauProjection ι L N *ᵥ v = 0 ↔ (landauBasis ι L N)ᵀ *ᵥ v = 0 := by
    constructor
    · intro h
      have h' := congrArg ((landauBasis ι L N)ᵀ *ᵥ ·) h
      simp only [mulVec_zero] at h'
      rw [landauProjection, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_nonsing_inv _ posDef_transpose_mul_landauBasis.det_pos.ne'.isUnit,
        Matrix.one_mul] at h'
      exact h'
    · intro h
      rw [landauProjection_mulVec, h, mulVec_zero, mulVec_zero]
  rw [hK]
  constructor
  · intro h x hx
    have := congrFun h ⟨x, hx⟩
    rwa [transpose_landauBasis_mulVec] at this
  · intro h
    funext w
    rw [transpose_landauBasis_mulVec, h w.1 w.2]
    rfl

/-- **The Landau gauge is harmonicity of the divergence off the block centres**: `R ∂* A = 0`
iff `Δ ∂* A` vanishes off the block centres. -/
theorem landauGauge_mulVec_eq_zero_iff (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    landauGauge ι L N *ᵥ A = 0 ↔ ∀ x ∉ centres ι L N, ((gradientMatrix ι L N)ᵀ *ᵥ
      (gradientMatrix ι L N *ᵥ ((gradientMatrix ι L N)ᵀ *ᵥ A))) x = 0 := by
  rw [landauGauge, ← mulVec_mulVec, landauProjection_mulVec_eq_zero_iff]

/-- **CMP 109 (3.13), abelian form**: in the Landau gauge, `∂* A = P ∂* A` and
`∂*∂ A = Δ_v A - ∂ P ∂* A`. -/
theorem transpose_curlMatrix_mul_curlMatrix_mulVec_of_landauGauge
    {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hA : landauGauge ι L N *ᵥ A = 0) :
    landauComplement ι L N *ᵥ ((gradientMatrix ι L N)ᵀ *ᵥ A) = (gradientMatrix ι L N)ᵀ *ᵥ A ∧
    ((curlMatrix ι (L * N))ᵀ * curlMatrix ι (L * N)) *ᵥ A =
      laplacianForm ι L N 0 *ᵥ A -
        (gradientMatrix ι L N * landauComplement ι L N * (gradientMatrix ι L N)ᵀ) *ᵥ A := by
  have hP : landauComplement ι L N *ᵥ ((gradientMatrix ι L N)ᵀ *ᵥ A) =
      (gradientMatrix ι L N)ᵀ *ᵥ A := by
    rw [landauComplement, sub_mulVec, one_mulVec, mulVec_mulVec, ← landauGauge, hA, sub_zero]
  refine ⟨hP, ?_⟩
  have h1 : landauForm ι L N 0 *ᵥ A =
      ((curlMatrix ι (L * N))ᵀ * curlMatrix ι (L * N)) *ᵥ A := by
    rw [landauForm, zero_smul, add_zero, add_mulVec,
      show ((landauGauge ι L N)ᵀ * landauGauge ι L N) *ᵥ A = 0 by
        rw [← mulVec_mulVec, hA, mulVec_zero], add_zero]
  have h2 := congrArg (· *ᵥ A) (laplacianForm_sub_landauForm (ι := ι) (L := L) (N := N) 0)
  simp only [sub_mulVec] at h2
  rw [← h1, ← h2, sub_sub_cancel]

/-- **CMP 109 (3.13) for the Landau minimiser** (one step, `U = 1`): the minimiser
`H B = G Q* (Q G Q*)⁻¹ B` of CMP 95 (1.103) is in the Landau gauge, so
`∂*∂ (H B) = Δ_v (H B) - ∂ P ∂* (H B)`. -/
theorem transpose_curlMatrix_mul_curlMatrix_mulVec_minimizer {a : ℝ} (ha : 0 < a)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    ((curlMatrix ι (L * N))ᵀ * curlMatrix ι (L * N)) *ᵥ
        (constrainedMinimizer (landauForm ι L N a)⁻¹ (blockAverageMatrix ι L N) *ᵥ B) =
      laplacianForm ι L N 0 *ᵥ
          (constrainedMinimizer (landauForm ι L N a)⁻¹ (blockAverageMatrix ι L N) *ᵥ B) -
        (gradientMatrix ι L N * landauComplement ι L N * (gradientMatrix ι L N)ᵀ) *ᵥ
          (constrainedMinimizer (landauForm ι L N a)⁻¹ (blockAverageMatrix ι L N) *ᵥ B) :=
  (transpose_curlMatrix_mul_curlMatrix_mulVec_of_landauGauge (landauGauge_mulVec_minimizer ha B)).2

variable {A : Type*} [CStarAlgebra A]

/-- **CMP 109 (3.13) for algebra-valued fields**: if every real coordinate of `Y` is in the Landau
gauge, `(∂*∂) Y = (Δ_v - ∂ P ∂*) Y` coordinatewise. -/
theorem matrixAct_curl_of_landauGauge {Y : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hY : matrixAct (landauGauge ι L N) Y = 0) :
    matrixAct ((curlMatrix ι (L * N))ᵀ * curlMatrix ι (L * N)) Y =
      matrixAct (laplacianForm ι L N 0 -
        gradientMatrix ι L N * landauComplement ι L N * (gradientMatrix ι L N)ᵀ) Y := by
  funext l
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  have hφ (X : Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ)
      (l : LatticeLink (ι → ZMod (L * N)) ι) :
      φ (matrixAct X Y l) = (X *ᵥ fun j ↦ φ (Y j)) l := by
    rw [matrixAct_apply, map_sum]
    simp [mulVec, dotProduct, map_smul]
  have hG : landauGauge ι L N *ᵥ (fun j ↦ φ (Y j)) = 0 := by
    funext x
    have h0 : φ (matrixAct (landauGauge ι L N) Y x) = 0 := by rw [hY, Pi.zero_apply, map_zero]
    rw [matrixAct_apply, map_sum] at h0
    simpa [mulVec, dotProduct, map_smul] using h0
  rw [map_sub, hφ, hφ, (transpose_curlMatrix_mul_curlMatrix_mulVec_of_landauGauge hG).2,
    sub_mulVec, sub_self]

/-- **The linear part of the current in the Landau gauge** (CMP 109 (3.13) at `U = 1`): for a
self-adjoint field `Y` all of whose real coordinates are in the Landau gauge, the derivative of
the current along `exp (i t Y)` is `ξ⁻³ π ((Δ_v - ∂ P ∂*) Y)`. -/
theorem hasDerivAt_current_twistField_one_of_landauGauge (proj : A →L[ℂ] A) (ξ : ℝ)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A)
    (hY : matrixAct (landauGauge ι L N) (fun l ↦ (Y l : A)) = 0)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    HasDerivAt (fun t : ℝ ↦ current (Pi.single · 1) proj ξ (twistField 1 (t • Y)) l)
      ((ξ ^ 3)⁻¹ • proj (matrixAct (laplacianForm ι L N 0 -
        gradientMatrix ι L N * landauComplement ι L N * (gradientMatrix ι L N)ᵀ)
          (fun l ↦ (Y l : A)) l)) 0 := by
  rw [← matrixAct_curl_of_landauGauge hY]
  exact hasDerivAt_current_twistField_one_eq proj ξ Y l

end Landau

/-! ### The Landau gauge of an averaged complex: block means (CMP 99b) -/

section AveragedComplex

variable {σ β π ζ : Type*} [Fintype σ] [Fintype β] [Fintype π] [DecidableEq σ]

/-- **The Landau projection of an averaged complex** `R = K (Kᵀ K)⁻¹ Kᵀ`, `K = Gᵀ G E` (`E` a
basis matrix of `ker Q′`): the orthogonal projection onto `Δ (ker Q′)`, `Δ = Gᵀ G`
(T. Bałaban, CMP 99 (1985), 389, (3.21)). -/
noncomputable def _root_.Matrix.landauProjectionOf (G : Matrix β σ ℝ) (Q' : Matrix ζ σ ℝ) :
    Matrix σ σ ℝ :=
  (Gᵀ * G * Matrix.kerBasis Q') *
    ((Gᵀ * G * Matrix.kerBasis Q')ᵀ * (Gᵀ * G * Matrix.kerBasis Q'))⁻¹ *
      (Gᵀ * G * Matrix.kerBasis Q')ᵀ

/-- **The Landau trick for an averaged complex** (CMP 109 (3.12)–(3.13)): in the Landau gauge
`R Gᵀ x = 0` (`Matrix.landauGaugeMatrix G Q′ x = 0`), with `P = 1 - R`, `P Gᵀ x = Gᵀ x` and
`Dᵀ D x = (Dᵀ D + G Gᵀ) x - G P Gᵀ x`. -/
theorem _root_.Matrix.landauTrick (D : Matrix π β ℝ) {G : Matrix β σ ℝ} {Q' : Matrix ζ σ ℝ}
    {x : β → ℝ} (hx : Matrix.landauGaugeMatrix G Q' *ᵥ x = 0) :
    (1 - Matrix.landauProjectionOf G Q') *ᵥ (Gᵀ *ᵥ x) = Gᵀ *ᵥ x ∧
      (Dᵀ * D) *ᵥ x =
        (Dᵀ * D + G * Gᵀ) *ᵥ x - (G * (1 - Matrix.landauProjectionOf G Q') * Gᵀ) *ᵥ x := by
  have hR : Matrix.landauProjectionOf G Q' *ᵥ (Gᵀ *ᵥ x) = 0 := by
    have hK : (Gᵀ * G * Matrix.kerBasis Q')ᵀ *ᵥ (Gᵀ *ᵥ x) = 0 := by
      rw [mulVec_mulVec]
      exact hx
    rw [Matrix.landauProjectionOf, ← mulVec_mulVec, hK, mulVec_zero]
  have hP : (1 - Matrix.landauProjectionOf G Q') *ᵥ (Gᵀ *ᵥ x) = Gᵀ *ᵥ x := by
    rw [sub_mulVec, one_mulVec, hR, sub_zero]
  refine ⟨hP, ?_⟩
  have e : (G * (1 - Matrix.landauProjectionOf G Q') * Gᵀ) *ᵥ x = (G * Gᵀ) *ᵥ x := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP, mulVec_mulVec]
  rw [e, add_mulVec, add_sub_cancel_right]

end AveragedComplex

section BlockMean

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

open Abelian

/-- **The Landau gauge of block means** (T. Bałaban, CMP 99 (1985), 389, (3.18)–(3.21), at
`U = 1`: `Q′` the mean over the blocks, `R` the projection onto `Δ N(Q′)`): `R ∂* A = 0` iff
`Δ ∂* A` is in the range of `Q′ᵀ`, i.e. of the form `Q′ᵀ c` for coarse `c`. The carrier's
gauge of the straight-line averages (`Abelian.IsLineLandauGauge`) is this gauge, for `k` steps. -/
theorem isLineLandauGauge_iff_exists_transpose_mulVec (k : ℕ)
    (A : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    IsLineLandauGauge L N k A ↔
      ∃ c, (LinearMap.toMatrix' (iterSiteAverage L N k))ᵀ *ᵥ c =
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))ᵀ *ᵥ
          (LinearMap.toMatrix' (gradient (Pi.single · 1)) *ᵥ
            ((LinearMap.toMatrix' (gradient (Pi.single · 1)))ᵀ *ᵥ A)) := by
  set G := LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1))
  rw [isLineLandauGauge_iff, Matrix.exists_transpose_mulVec_eq_iff
    (injective_vecMul_toMatrix' (iterSiteAverage_surjective k))]
  refine forall_congr' fun χ ↦ imp_congr_right fun _ ↦ ?_
  have key (u : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ)
      (v : (ι → ZMod (towerSize L N k)) → ℝ) : (Gᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (G *ᵥ v) := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  have e : (Gᵀ *ᵥ (G *ᵥ (Gᵀ *ᵥ A))) ⬝ᵥ χ = (Gᵀ *ᵥ A) ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ χ)) := by
    rw [key, dotProduct_comm, ← key, dotProduct_comm]
  rw [e]

/-- **CMP 109 (3.13) in the Landau gauge of block means** (`k` steps, `U = 1`): with the Landau
projection `R_k` of `Q′ = Q′_k` (`Matrix.landauProjectionOf`) and `P_k = 1 - R_k`,
`∂*∂ A = Δ_v A - ∂ P_k ∂* A`, `Δ_v = ∂*∂ + ∂∂*`. -/
theorem transpose_curlMatrix_mul_curlMatrix_mulVec_of_isLineLandauGauge (k : ℕ)
    {A : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ} (hA : IsLineLandauGauge L N k A) :
    ((curlMatrix ι (towerSize L N k))ᵀ * curlMatrix ι (towerSize L N k)) *ᵥ A =
      ((curlMatrix ι (towerSize L N k))ᵀ * curlMatrix ι (towerSize L N k) +
          LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)) *
            (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))ᵀ)
          *ᵥ A -
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)) *
          (1 - Matrix.landauProjectionOf
            (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))
            (LinearMap.toMatrix' (iterSiteAverage L N k))) *
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1)))ᵀ)
          *ᵥ A := by
  refine (Matrix.landauTrick _ ?_).2
  rw [Matrix.landauGaugeMatrix_mulVec_eq_zero_iff]
  exact (isLineLandauGauge_iff k A).1 hA

end BlockMean

end LatticeGauge
