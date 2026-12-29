/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive

/-!
# The trace seminorm of a positive functional

For a positive linear functional `f : A →ₚ[ℂ] ℂ` on a star-ordered `ℂ`-algebra, the seminorm
`‖x‖_f = √(Re f (x⋆ x))` is the norm of the GNS space `f.PreGNS` (`norm_toPreGNS`, by definition
of Mathlib's `PositiveLinearMap.preGNSpreInnerProdSpace`). For `f` a trace (`f (a b) = f (b a)`)
this is the trace seminorm (the Hilbert–Schmidt norm `τ(X⋆X)^{1/2}` at `f = tr`) used for the
representation-independent form of the plaquette Hessian bound (research note RS17 (39.6),
rs19 §25.1). Its triangle inequality, homogeneity and Cauchy–Schwarz are those of
`f.PreGNS`; this file adds the tracial and C⋆-algebra bounds:

* `sqrt_re_map_star_add_mul_add_le`, `sqrt_re_map_star_sum_mul_sum_le`,
  `sqrt_re_map_star_sub_mul_sub_le`: `‖·‖_f` is subadditive; `sqrt_re_map_star_smul_mul_smul`:
  `‖r x‖_f = |r| ‖x‖_f`;
* `norm_map_mul_le_of_trace`: for a trace, `‖f (x y)‖ ≤ ‖x‖_f ‖y‖_f`;
  `map_star_unitary_conj_mul`: `‖·‖_f` is invariant under unitary conjugation;
* in a C⋆-algebra, `sqrt_re_map_star_mul_mul_le`: `‖a x‖_f ≤ ‖a‖ ‖x‖_f` (the bound of
  `leftMulMapPreGNS`), and for a trace `sqrt_re_map_star_mul_mul_le_right`: `‖x b‖_f ≤ ‖b‖ ‖x‖_f`,
  `norm_map_mul_mul_le`: `‖f (x y b)‖ ≤ ‖b‖ ‖x‖_f ‖y‖_f`, `sqrt_re_map_star_commutator_le`:
  `‖[a, x]‖_f ≤ 2 ‖a‖ ‖x‖_f` (rs19 §25.2);
* for a faithful `f` (`f (a⋆ a) = 0 → a = 0`) on a finite-dimensional C⋆-algebra,
  `starProjection f hf V`, the `f`-orthogonal projection onto a subspace `V` (Mathlib's
  `Submodule.starProjection` in `f.PreGNS`, normed by `NormedAddCommGroup.ofSeparation`):
  `starProjection_apply_mem` (`π z ∈ V`), `starProjection_eq_self` (`π v = v`),
  `sqrt_re_map_star_starProjection_le` (`‖π z‖_f ≤ ‖z‖_f`) and, for a star-closed `V`,
  `map_mul_starProjection` (`f (x π z) = f (x z)` for `x ∈ V`);
* the witness: `Matrix.tracePositiveLinearMap` is a faithful trace
  (`Matrix.tracePositiveLinearMap_mul_comm`,
  `Matrix.eq_zero_of_tracePositiveLinearMap_star_mul_self`).

Searched: Mathlib at the pin, `Analysis/CStarAlgebra/{GelfandNaimarkSegal, PositiveLinearMap,
PositiveLinearFunctional}`, `Analysis/Matrix/Order`: the GNS seminorm and Cauchy–Schwarz
(`PositiveLinearMap.norm_map_star_mul_le`) are there; the tracial bounds are not.
-/

@[expose] public section

open scoped ComplexOrder

namespace PositiveLinearMap

section PreGNS

variable {A : Type*} [NonUnitalRing A] [PartialOrder A] [Module ℂ A] [StarRing A]
  [StarOrderedRing A] [SelfAdjointDecompose A] [StarModule ℂ A] [IsScalarTower ℂ A A]
  (f : A →ₚ[ℂ] ℂ)

/-- **The trace seminorm is the GNS norm**: `‖f.toPreGNS x‖ = √(Re f (x⋆ x))`. -/
theorem norm_toPreGNS (x : A) : ‖f.toPreGNS x‖ = √(f (star x * x)).re := rfl

omit [SelfAdjointDecompose A] [StarModule ℂ A] [IsScalarTower ℂ A A] in
/-- `Re f (x⋆ x) ≥ 0`. -/
theorem re_map_star_mul_self_nonneg (x : A) : 0 ≤ (f (star x * x)).re :=
  (Complex.nonneg_iff.1 (f.map_nonneg (star_mul_self_nonneg x))).1

omit [SelfAdjointDecompose A] [StarModule ℂ A] [IsScalarTower ℂ A A] in
/-- `‖f (x⋆ x)‖ = Re f (x⋆ x)`. -/
theorem norm_map_star_mul_self (x : A) : ‖f (star x * x)‖ = (f (star x * x)).re :=
  (Complex.re_eq_norm.2 (f.map_nonneg (star_mul_self_nonneg x))).symm

/-- **The trace seminorm is subadditive**: `‖x + y‖_f ≤ ‖x‖_f + ‖y‖_f`. -/
theorem sqrt_re_map_star_add_mul_add_le (x y : A) :
    √(f (star (x + y) * (x + y))).re ≤ √(f (star x * x)).re + √(f (star y * y)).re :=
  norm_add_le (f.toPreGNS x) (f.toPreGNS y)

/-- **The trace seminorm of a sum**: `‖∑ xᵢ‖_f ≤ ∑ ‖xᵢ‖_f`. -/
theorem sqrt_re_map_star_sum_mul_sum_le (X : List A) :
    √(f (star X.sum * X.sum)).re ≤ (X.map fun x ↦ √(f (star x * x)).re).sum := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (f.sqrt_re_map_star_add_mul_add_le x X.sum).trans (by gcongr)

omit [StarOrderedRing A] [SelfAdjointDecompose A] [StarModule ℂ A] [IsScalarTower ℂ A A] in
/-- `‖-x‖_f = ‖x‖_f`. -/
theorem sqrt_re_map_star_neg_mul_neg (x : A) :
    √(f (star (-x) * -x)).re = √(f (star x * x)).re := by
  rw [star_neg, neg_mul_neg]

/-- **The trace seminorm of a difference**: `‖x - y‖_f ≤ ‖x‖_f + ‖y‖_f`. -/
theorem sqrt_re_map_star_sub_mul_sub_le (x y : A) :
    √(f (star (x - y) * (x - y))).re ≤ √(f (star x * x)).re + √(f (star y * y)).re := by
  simpa [sub_eq_add_neg] using f.sqrt_re_map_star_add_mul_add_le x (-y)

/-- **The trace seminorm is homogeneous**: `‖r x‖_f = |r| ‖x‖_f` for real `r`. -/
theorem sqrt_re_map_star_smul_mul_smul [Module ℝ A] [IsScalarTower ℝ ℂ A] (r : ℝ) (x : A) :
    √(f (star (r • x) * (r • x))).re = |r| * √(f (star x * x)).re := by
  have hr : r • x = (r : ℂ) • x := by rw [← algebraMap_smul ℂ r x, Complex.coe_algebraMap]
  rw [hr, ← norm_toPreGNS, ← norm_toPreGNS, map_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs]

/-- Synthesis of a real trace-orthonormal family preserves the Euclidean norm.
The family need not span the algebra, and the positive functional need not be faithful. -/
theorem norm_toPreGNS_sum_real_smul [Module ℝ A] [IsScalarTower ℝ ℂ A]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : κ → A)
    (hb : ∀ i j, (f (star (b i) * b j)).re = if i = j then 1 else 0)
    (v : EuclideanSpace ℝ κ) :
    ‖f.toPreGNS (∑ i, v i • b i)‖ = ‖v‖ := by
  classical
  let := InnerProductSpace.rclikeToReal ℂ f.PreGNS
  have h : Orthonormal ℝ (fun i ↦ f.toPreGNS (b i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact hb i j
  have he : f.toPreGNS (∑ i, v i • b i) = ∑ i, v i • f.toPreGNS (b i) := by
    exact map_sum (f.toPreGNS.restrictScalars ℝ) _ _ |>.trans (by simp)
  rw [he, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    h.inner_sum, EuclideanSpace.norm_sq_eq]
  simp [sq]

/-- **Tracial Cauchy–Schwarz**: for a trace, `‖f (x y)‖ ≤ ‖x‖_f ‖y‖_f`. -/
theorem norm_map_mul_le_of_trace (htr : ∀ a b, f (a * b) = f (b * a)) (x y : A) :
    ‖f (x * y)‖ ≤ √(f (star x * x)).re * √(f (star y * y)).re := by
  have h := norm_map_star_mul_le f (star x) y
  rwa [star_star, htr x (star x), norm_map_star_mul_self, norm_map_star_mul_self] at h

end PreGNS

/-- **The trace seminorm is invariant under unitary conjugation**:
`f ((u y u⋆)⋆ (u y u⋆)) = f (y⋆ y)` for a trace. -/
theorem map_star_unitary_conj_mul {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [Module ℂ A] (f : A →ₚ[ℂ] ℂ) (htr : ∀ a b, f (a * b) = f (b * a)) {u : A}
    (hu : u ∈ unitary A) (y : A) :
    f (star (u * y * star u) * (u * y * star u)) = f (star y * y) := by
  have hu' : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  have e : star (u * y * star u) * (u * y * star u) = u * (star y * y) * star u := by
    calc star (u * y * star u) * (u * y * star u) = u * star y * (star u * u) * y * star u := by
          simp only [star_mul, star_star, mul_assoc]
      _ = u * (star y * y) * star u := by
          rw [hu', mul_one]
          simp only [mul_assoc]
  rw [e, htr, ← mul_assoc, hu', one_mul]

section CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ)

/-- **Left multiplication contracts the trace seminorm**: `‖a x‖_f ≤ ‖a‖ ‖x‖_f`
(the bound of `leftMulMapPreGNS`). -/
theorem sqrt_re_map_star_mul_mul_le (a x : A) :
    √(f (star (a * x) * (a * x))).re ≤ ‖a‖ * √(f (star x * x)).re :=
  (f.leftMulMapPreGNS a).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _) (f.toPreGNS x)

/-- **Right multiplication contracts the trace seminorm**: `‖x b‖_f ≤ ‖b‖ ‖x‖_f` for a trace. -/
theorem sqrt_re_map_star_mul_mul_le_right (htr : ∀ a b, f (a * b) = f (b * a)) (x b : A) :
    √(f (star (x * b) * (x * b))).re ≤ ‖b‖ * √(f (star x * x)).re := by
  have h := f.sqrt_re_map_star_mul_mul_le (star b) (star x)
  have e : f (star (x * b) * (x * b)) = f (star (star b * star x) * (star b * star x)) := by
    rw [htr (star (x * b)) (x * b)]
    simp only [star_mul, star_star]
  rw [e]
  rwa [norm_star, star_star, htr x (star x)] at h

/-- **A product of three, one of them bounded**: `‖f (x y b)‖ ≤ ‖b‖ ‖x‖_f ‖y‖_f` for a trace. -/
theorem norm_map_mul_mul_le (htr : ∀ a b, f (a * b) = f (b * a)) (x y b : A) :
    ‖f (x * y * b)‖ ≤ ‖b‖ * (√(f (star x * x)).re * √(f (star y * y)).re) := by
  rw [mul_assoc]
  calc ‖f (x * (y * b))‖ ≤ √(f (star x * x)).re * √(f (star (y * b) * (y * b))).re :=
        f.norm_map_mul_le_of_trace htr x (y * b)
    _ ≤ √(f (star x * x)).re * (‖b‖ * √(f (star y * y)).re) := by
        gcongr
        exact f.sqrt_re_map_star_mul_mul_le_right htr y b
    _ = ‖b‖ * (√(f (star x * x)).re * √(f (star y * y)).re) := by ring

/-- **A commutator in the trace seminorm**: `‖[a, x]‖_f ≤ 2 ‖a‖ ‖x‖_f` for a trace. -/
theorem sqrt_re_map_star_commutator_le (htr : ∀ a b, f (a * b) = f (b * a)) (a x : A) :
    √(f (star (a * x - x * a) * (a * x - x * a))).re ≤ 2 * ‖a‖ * √(f (star x * x)).re := by
  calc _ ≤ √(f (star (a * x) * (a * x))).re + √(f (star (x * a) * (x * a))).re :=
        f.sqrt_re_map_star_sub_mul_sub_le _ _
    _ ≤ ‖a‖ * √(f (star x * x)).re + ‖a‖ * √(f (star x * x)).re :=
        add_le_add (f.sqrt_re_map_star_mul_mul_le a x)
          (f.sqrt_re_map_star_mul_mul_le_right htr x a)
    _ = 2 * ‖a‖ * √(f (star x * x)).re := by ring

end CStarAlgebra

section StarProjection

/-! ### The orthogonal projection for a faithful positive functional -/

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ)

/-- For a faithful `f` (`f (a⋆ a) = 0 → a = 0`) the GNS seminorm separates points. -/
theorem eq_zero_of_norm_preGNS_eq_zero (hf : ∀ a, f (star a * a) = 0 → a = 0) (x : f.PreGNS)
    (hx : ‖x‖ = 0) : x = 0 := by
  have h0 := f.map_nonneg (star_mul_self_nonneg (f.ofPreGNS x))
  have hre : (f (star (f.ofPreGNS x) * f.ofPreGNS x)).re = 0 :=
    le_antisymm (Real.sqrt_eq_zero'.1 hx) (Complex.nonneg_iff.1 h0).1
  exact hf _ (Complex.ext hre (Complex.nonneg_iff.1 h0).2.symm)

/-- **The GNS space of a faithful positive functional is a normed group**
(`NormedAddCommGroup.ofSeparation`). -/
noncomputable abbrev normedAddCommGroupPreGNS (hf : ∀ a, f (star a * a) = 0 → a = 0) :
    NormedAddCommGroup f.PreGNS :=
  NormedAddCommGroup.ofSeparation (f.eq_zero_of_norm_preGNS_eq_zero hf)

variable [FiniteDimensional ℂ A]

/-- **The `f`-orthogonal projection onto a subspace `V`** for a faithful positive functional `f`
in finite dimension: the orthogonal projection of the GNS inner product space onto the image of
`V`, read back on `A` (for `f` the trace, the trace-orthogonal projection). -/
noncomputable def starProjection (hf : ∀ a, f (star a * a) = 0 → a = 0)
    (V : Submodule ℂ A) : A →L[ℂ] A :=
  letI := f.normedAddCommGroupPreGNS hf
  haveI : FiniteDimensional ℂ f.PreGNS := ‹FiniteDimensional ℂ A›
  LinearMap.toContinuousLinearMap (f.ofPreGNS.toLinearMap ∘ₗ
    (V.map f.toPreGNS.toLinearMap).starProjection.toLinearMap ∘ₗ
      f.toPreGNS.toLinearMap)

variable {f} (hf : ∀ a, f (star a * a) = 0 → a = 0) (V : Submodule ℂ A)

/-- `π z ∈ V`. -/
theorem starProjection_apply_mem (z : A) : f.starProjection hf V z ∈ V := by
  let := f.normedAddCommGroupPreGNS hf
  have : FiniteDimensional ℂ f.PreGNS := ‹FiniteDimensional ℂ A›
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.1
    ((V.map f.toPreGNS.toLinearMap).starProjection_apply_mem (f.toPreGNS z))
  simp only [starProjection, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, ← he]
  exact hw

/-- `π v = v` on `V`. -/
theorem starProjection_eq_self {v : A} (hv : v ∈ V) : f.starProjection hf V v = v := by
  let := f.normedAddCommGroupPreGNS hf
  have : FiniteDimensional ℂ f.PreGNS := ‹FiniteDimensional ℂ A›
  simp only [starProjection, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
  exact congrArg f.ofPreGNS (Submodule.starProjection_eq_self_iff.2
    (Submodule.mem_map_of_mem (f := f.toPreGNS.toLinearMap) hv))

/-- **`π` contracts the trace seminorm**: `‖π z‖_f ≤ ‖z‖_f`. -/
theorem sqrt_re_map_star_starProjection_le (z : A) :
    √(f (star (f.starProjection hf V z) * f.starProjection hf V z)).re ≤
      √(f (star z * z)).re := by
  let := f.normedAddCommGroupPreGNS hf
  have : FiniteDimensional ℂ f.PreGNS := ‹FiniteDimensional ℂ A›
  exact (V.map f.toPreGNS.toLinearMap).norm_starProjection_apply_le (f.toPreGNS z)

/-- **`π` is `f`-self-transpose on a star-closed `V`**: `f (x π z) = f (x z)` for `x ∈ V`
(`z - π z` is `f`-orthogonal to `x⋆ ∈ V`). -/
theorem map_mul_starProjection (hV : ∀ x ∈ V, star x ∈ V) {x : A} (hx : x ∈ V) (z : A) :
    f (x * f.starProjection hf V z) = f (x * z) := by
  let := f.normedAddCommGroupPreGNS hf
  have : FiniteDimensional ℂ f.PreGNS := ‹FiniteDimensional ℂ A›
  set K := V.map f.toPreGNS.toLinearMap
  have h := Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem (hV x hx))
    (K.sub_starProjection_mem_orthogonal (f.toPreGNS z))
  rw [preGNS_inner_def] at h
  simp only [LinearEquiv.coe_coe, ofPreGNS_toPreGNS, star_star] at h
  have e : f (x * z) - f (x * f.starProjection hf V z) = 0 := by
    rw [← map_sub, ← mul_sub]
    exact h
  exact (sub_eq_zero.1 e).symm

end StarProjection

end PositiveLinearMap

/-! ### Witness: the matrix trace -/

namespace Matrix

open scoped MatrixOrder

variable {n : Type*} [Fintype n]

/-- The matrix trace is a trace. -/
theorem tracePositiveLinearMap_mul_comm (a b : Matrix n n ℂ) :
    tracePositiveLinearMap n ℂ ℂ (a * b) = tracePositiveLinearMap n ℂ ℂ (b * a) :=
  trace_mul_comm a b

/-- The matrix trace is faithful: `tr (a⋆ a) = 0 → a = 0`. -/
theorem eq_zero_of_tracePositiveLinearMap_star_mul_self {a : Matrix n n ℂ}
    (h : tracePositiveLinearMap n ℂ ℂ (star a * a) = 0) : a = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff.1 h

end Matrix
