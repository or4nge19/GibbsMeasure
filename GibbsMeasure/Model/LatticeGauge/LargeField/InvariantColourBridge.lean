/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColourConjRep
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjRepRestrictColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.InvariantColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisExists
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisExtension
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisProjection
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSynthesis
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.RealForm

/-!
# The colour data of an invariant subspace

The coordinates `p_i`, the representation `σ`, the action and the projected divergence of the
theorems on the Landau gauge at depth, at an invariant real subspace with a basis `b` orthonormal
for a trace: `p_i = τ(b_i ·)`, `σ = Submodule.invariantColour b`, the real part of the holomorphic
action, and `R Dᴴ c(y)`. `Matrix.tracelessAdjointColour` is the instance at the traceless
self-adjoint matrices.
-/

@[expose] public section

open scoped ComplexOrder

namespace Submodule

open LatticeGauge

variable {A κ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {𝔤 : Submodule ℝ A}
  [𝔤.IsUnitaryConjInvariant] [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ)

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- **The trace coordinates of an invariant subspace**: for `re τ(b_i b_j) = δ_ij`, the coordinates
`p_i = τ(b_i ·)` are real and dual to `b`, and `Submodule.invariantColour b` is Lipschitz at the
identity and has the entries `p_i(u b_j u⋆)`. -/
theorem invariantColour_trace_coordinates (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τᵣ ((b i : A) * b j) = if i = j then 1 else 0) :
    let p := fun i ↦ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).comp
      (ContinuousLinearMap.mul ℂ A (b i))
    let σ := invariantColour b (fun x y ↦ congrArg Complex.re (htr x y)) hb
    let C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖
    0 ≤ C ∧ (∀ i y, p i (star y) = star (p i y)) ∧
      (∀ i j, p i (b j : A) = if i = j then 1 else 0) ∧
      (∀ u, ‖(σ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ C * ‖(u : A) - 1‖) ∧
      ∀ u i j, (σ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1) i =
        p i (unitaryConj u (b j : A)) := by
  intro p σ C
  have hp (i : κ) (z : A) : p i z = τ ((b i : A) * z) := rfl
  have hs (x : 𝔤) : star (x : A) = x := h𝔤 x.2
  have hstar (z : A) : τ (star z) = star (τ z) :=
    map_star_of_forall_mul_star_nonneg τ (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) z
  have hreal (x y : 𝔤) : ((τᵣ ((x : A) * y) : ℝ) : ℂ) = τ ((x : A) * y) := by
    refine Complex.conj_eq_iff_re.1 ?_
    have h := hstar ((x : A) * y)
    rw [star_mul, hs, hs, htr] at h
    exact h.symm
  refine ⟨by positivity, fun i y ↦ ?_, fun i j ↦ ?_, fun u ↦ ?_, fun u i j ↦ ?_⟩
  · rw [hp, hp, ← hstar, star_mul, hs, htr]
  · rw [hp, ← hreal, hb]
    split_ifs <;> simp
  · exact Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (IsUnitaryConjInvariant.le_comap u)
  · obtain ⟨x, hx⟩ : ∃ x : 𝔤, x = (Unitary.conjRep ℝ A).subrepresentation 𝔤
      IsUnitaryConjInvariant.le_comap u (b j) := ⟨_, rfl⟩
    have hx' : (x : A) = unitaryConj u (b j : A) := by
      rw [hx]
      rfl
    have h1 : b.repr x i = τᵣ ((b i : A) * x) := repr_eq_trace_mul hb x i
    have h2 : (σ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1) i =
        ((b.repr x i : ℝ) : ℂ) := by
      rw [hx, ← LinearMap.toMatrix_apply]
      exact Representation.toEuclideanUnitary_apply_single _ b _ u i j
    rw [h2, h1, hreal, hp, hx']

end Submodule

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- **The two colours of the traceless self-adjoint matrices are the same.** -/
theorem tracelessAdjointColour_eq_invariantColour {κ : Type*} [Fintype κ] [DecidableEq κ] {c : ℂ}
    (β : Module.Basis κ ℝ (tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0)
    {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((β a : Matrix n n ℂ) * β a') = if a = a' then 1 else 0) :
    tracelessAdjointColour β hβ hc = Submodule.invariantColour β hτ hb :=
  tracelessAdjointColour_eq_toEuclideanUnitary β hβ hc

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **An orthonormal basis of the traceless self-adjoint matrices for the trace form**, for
every `n`. -/
theorem exists_basis_tracelessSelfAdjoint_trace_mul :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (b : Module.Basis κ ℝ (tracelessSelfAdjoint n)),
      ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass (tracePositiveLinearMap n ℂ ℂ) :
          Matrix n n ℂ →L[ℂ] ℂ)) ((b i : Matrix n n ℂ) * b j) = if i = j then 1 else 0 := by
  refine Submodule.exists_basis_of_trace_mul_self_pos (𝔤 := tracelessSelfAdjoint n)
    (fun x y ↦ congrArg Complex.re (tracePositiveLinearMap_mul_comm x y)) fun x hx h ↦ ?_
  have h1 : star x = x := hx.1
  have h2 : (0 : ℂ) ≤ tracePositiveLinearMap n ℂ ℂ (star x * x) :=
    map_nonneg _ (star_mul_self_nonneg x)
  have h3 : tracePositiveLinearMap n ℂ ℂ (star x * x) ≠ 0 := fun h0 ↦
    h (eq_zero_of_tracePositiveLinearMap_star_mul_self h0)
  rw [h1] at h2 h3
  exact (Complex.pos_iff.1 (lt_of_le_of_ne h2 h3.symm)).1

end Matrix

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
  (e : ι → X)

/-- The real part of the holomorphic action at a self-adjoint `y` is the plaquette action of
`exp(i y) W`. -/
theorem re_weightedWilsonActionC_coe_eq_plaquetteAction (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a, τ (star a) = star (τ a)) (W : LatticeLink X ι → unitary A)
    (y : LatticeLink X ι → selfAdjoint A) :
    (weightedWilsonActionC e τ (fun _ ↦ 1) W fun l ↦ (y l : A)).re =
      plaquetteAction e (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ (twistField W y) := by
  have h := wilsonActionC_smul_coe_eq_plaquetteAction_twistField e τ hτ W y 1
  rw [one_smul, one_smul] at h
  exact (congrArg Complex.re h).trans (Complex.ofReal_re _)

namespace Multiscale

open scoped _root_.Matrix

variable [PartialOrder A] [StarOrderedRing A] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {𝔤 : Submodule ℝ A} [𝔤.IsUnitaryConjInvariant] (b : Module.Basis κ ℝ 𝔤)
  (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)

/-- **The two forms of the Landau gauge condition are the same**: `R` on the coordinates of the
background divergence of a self-adjoint field `y` is `R Dᴴ` on the coordinates of `y`. The field `y`
need not have values in `𝔤`. -/
theorem mulVec_trace_mul_backgroundDivergence_eq (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (Finset.univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (Finset.univ : Finset (ι → ZMod n))} ℂ)
    (y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    (R *ᵥ fun q ↦ τ ((b q.1.2 : A) * backgroundDivergence (Pi.single · 1) W y q.1.1)) =
      (R * ((torusDiffMatrix fun l ↦ Submodule.invariantColour b
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (Finset.univ : Finset (ι → ZMod n))} →
            _))ᴴ) *ᵥ
        fun p : ((ι → ZMod n) × ι) × κ ↦ τ ((b p.2 : A) * (y ⟨p.1.1, p.1.2⟩ : A)) := by
  have h := conjTranspose_covariantDiffMatrix_mulVec_trace_mul b
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) W
    (fun l ↦ Submodule.invariantColour b (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))
    (fun l v ↦ Unitary.sum_smul_toEuclideanUnitary
      ((Unitary.conjRep ℝ A).subrepresentation 𝔤 Submodule.IsUnitaryConjInvariant.le_comap) id
      (fun _ _ ↦ rfl) b _ (W l) v)
    h𝔤 τ.toLinearMap htr y
  rw [← Matrix.mulVec_mulVec]
  refine congrArg (R *ᵥ ·) (funext fun q ↦ ?_)
  exact (congrFun h q.1).symm

end Multiscale

end LatticeGauge
