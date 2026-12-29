/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormMap
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffDifferentiable
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The derivative of a substitution of the generators

For linear maps `f g : M →ₗ[R] N`, `mapDualNumber f g` is the substitution `f + ε g` of the
generators over the dual numbers of `ExteriorAlgebra R N`, and `mapDeriv f g` is its `ε`-part: the
derivative of `ExteriorAlgebra.map` at `f` in the direction `g`.

* `fst_mapDualNumber`, `mapDeriv_ι`, `mapDeriv_algebraMap`, `mapDeriv_mul`: the first component is
  `map f`, and `mapDeriv f g` is a `(map f, map f)`-derivation extending `ι ∘ g`,
  `mapDeriv f g (x * y) = map f x * mapDeriv f g y + mapDeriv f g x * map f y`.
* `mapDeriv_eq_sum`: for a basis `b` of `M`,
  `mapDeriv f g x = ∑ᵢ ι (g (b i)) * map f (contractLeft (b.coord i) x)`: the leg `i` is
  differentiated and the contraction removes the generator `i`.
* `hasDerivAt_repr_mul`, `hasDerivAt_repr_map`, `hasDerivAt_repr_map_apply`: over a nontrivially
  normed field and coefficientwise in the ordered-monomial bases, `t ↦ map (f t) (x t)` has the
  derivative `map (f t₀) x' + mapDeriv (f t₀) g (x t₀)` at `t₀` when the coordinates of
  `f t (b i)` have the derivatives of those of `g (b i)` and the coefficients of `x t` have the
  derivatives of those of `x'`.
* `weightedCoeffNorm_mapDeriv_le`, `treeSumNorm_mapDeriv_le`: with the row sums
  `∑ⱼ ‖f(bᵢ)ⱼ‖ ωⱼ ≤ wᵢ` of the legs and `∑ⱼ ‖g(bᵢ)ⱼ‖ ωⱼ ≤ δᵢ` of the differentiated legs,
  `‖mapDeriv f g x‖_ω ≤ ∑ᵢ δᵢ ‖contractLeft (b.coord i) x‖_w`, and the tree sum norm of
  `TreeNorm` below a product weight.

Mathlib's `Derivation` is defined for commutative algebras; Mathlib's exterior algebra uses
`TrivSqZeroExt` only for `toTrivSqZeroExt` and `ιInv`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

section Algebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- **The substitution `f + ε g` over the dual numbers.** For a commutative ring `R`, arbitrary
`R`-modules `M`, `N` (no basis, no finiteness) and linear maps `f g : M →ₗ[R] N`: the `R`-algebra
map from `ExteriorAlgebra R M` to the dual numbers of `ExteriorAlgebra R N` with
`ι m ↦ ι (f m) + ε ι (g m)` (`mapDualNumber_ι`), obtained from `ExteriorAlgebra.lift`. The image of
`ι m` squares to zero because `ι (f m) * ι (f m) = 0` and
`ι (f m) * ι (g m) + ι (g m) * ι (f m) = 0`. Its first component is `map f` (`fst_mapDualNumber`);
its second component is `mapDeriv f g` by definition. Total, no junk values; nothing is assumed of
`f` and `g`. Mathlib's `Derivation` is defined for commutative algebras and is not this object;
`ExteriorAlgebra.toTrivSqZeroExt` is the same construction with target `TrivSqZeroExt R M`. The
target is not an exterior algebra, so the construction is not iterated. -/
def mapDualNumber (f g : M →ₗ[R] N) :
    ExteriorAlgebra R M →ₐ[R] DualNumber (ExteriorAlgebra R N) :=
  lift R ⟨{ toFun := fun m ↦ TrivSqZeroExt.inl (ι R (f m)) + TrivSqZeroExt.inr (ι R (g m))
            map_add' := fun m m' ↦ by ext <;> simp
            map_smul' := fun r m ↦ by ext <;> simp },
    fun m ↦ by ext <;> simp⟩

theorem mapDualNumber_ι (f g : M →ₗ[R] N) (m : M) :
    mapDualNumber f g (ι R m) =
      TrivSqZeroExt.inl (ι R (f m)) + TrivSqZeroExt.inr (ι R (g m)) :=
  lift_ι_apply _ _ _ m

/-- The first component of `mapDualNumber f g` is the substitution `map f`. -/
theorem fst_mapDualNumber (f g : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    (mapDualNumber f g x).fst = map f x := by
  have h : (TrivSqZeroExt.fstHom R (ExteriorAlgebra R N) (ExteriorAlgebra R N)).comp
      (mapDualNumber f g) = map f := by
    ext m
    simp [mapDualNumber_ι]
  exact DFunLike.congr_fun h x

/-- **The derivative of a substitution of the generators.** The `ε`-part of `mapDualNumber f g`: an
`R`-linear map `ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R N`, defined for every commutative ring
`R`, all `R`-modules `M`, `N` and all linear `f g : M →ₗ[R] N` (no basis, no finiteness, no
topology); total, no junk values. Compiled characterisation: `mapDeriv f g (ι m) = ι (g m)`
(`mapDeriv_ι`), it vanishes on scalars (`mapDeriv_algebraMap`), and
`mapDeriv f g (x * y) = map f x * mapDeriv f g y + mapDeriv f g x * map f y` (`mapDeriv_mul`): a
`(map f, map f)`-derivation extending `ι ∘ g`, with no sign in the Leibniz rule. In a finite basis
`b` of `M` it is `∑ᵢ ι (g (b i)) * map f (contractLeft (b.coord i) x)` (`mapDeriv_eq_sum`): the
differentiated generator stands on the left and the left contraction carries the sign. Over a
nontrivially normed field and with finite bases it is the derivative of `t ↦ map (f t) x`,
coefficientwise in the ordered-monomial bases (`hasDerivAt_repr_map`); over a general ring it is the
formal `ε`-part. It is not linear in `f`. Not compiled with this definition: uniqueness of the
derivation, additivity and homogeneity in `g`, the value on a product of generators; a statement
that needs one of these proves it first. -/
def mapDeriv (f g : M →ₗ[R] N) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R N where
  toFun x := (mapDualNumber f g x).snd
  map_add' x y := by simp only [map_add, TrivSqZeroExt.snd_add]
  map_smul' r x := by simp only [map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply]

theorem mapDeriv_apply (f g : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    mapDeriv f g x = (mapDualNumber f g x).snd :=
  rfl

@[simp]
theorem mapDeriv_ι (f g : M →ₗ[R] N) (m : M) : mapDeriv f g (ι R m) = ι R (g m) := by
  simp [mapDeriv_apply, mapDualNumber_ι]

@[simp]
theorem mapDeriv_algebraMap (f g : M →ₗ[R] N) (r : R) :
    mapDeriv f g (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  rw [mapDeriv_apply, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_inl]

/-- **The Leibniz rule**, the `ε`-part of a product of dual numbers:
`mapDeriv f g (x * y) = map f x * mapDeriv f g y + mapDeriv f g x * map f y`. -/
theorem mapDeriv_mul (f g : M →ₗ[R] N) (x y : ExteriorAlgebra R M) :
    mapDeriv f g (x * y) = map f x * mapDeriv f g y + mapDeriv f g x * map f y := by
  simp only [mapDeriv_apply, map_mul, DualNumber.snd_mul, fst_mapDualNumber]

/-- **The derivative of a substitution in a basis**: for a basis `b` of `M`,
`mapDeriv f g x = ∑ᵢ ι (g (b i)) * map f (contractLeft (b.coord i) x)`. The leg of the generator
`i` is differentiated; the left contraction by `b.coord i` removes that generator with its sign. -/
theorem mapDeriv_eq_sum {I : Type*} [Fintype I] (b : Basis I R M) (f g : M →ₗ[R] N)
    (x : ExteriorAlgebra R M) :
    mapDeriv f g x =
      ∑ i, ι R (g (b i)) * map f (CliffordAlgebra.contractLeft (b.coord i) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [mapDeriv_algebraMap, CliffordAlgebra.contractLeft_algebraMap, map_zero, mul_zero,
      sum_const_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy, mul_add, sum_add_distrib]
  | ι_mul x m hx =>
    have hs : ∑ i, b.coord i m • ι R (g (b i)) = ι R (g m) := by
      conv_rhs => rw [← b.sum_repr m]
      simp only [map_sum, map_smul, Basis.coord_apply]
    have hc : ∀ i, ι R (g (b i)) * ι R (f m) = -(ι R (f m) * ι R (g (b i))) := fun i ↦
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap (g (b i)) (f m))
    have hterm : ∀ i, ι R (g (b i)) * map f (CliffordAlgebra.contractLeft (b.coord i)
        (ι R m * x)) = b.coord i m • ι R (g (b i)) * map f x +
          ι R (f m) * (ι R (g (b i)) * map f (CliffordAlgebra.contractLeft (b.coord i) x)) := by
      intro i
      rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, map_apply_ι, mul_sub,
        mul_smul_comm, ← mul_assoc, hc i, neg_mul, sub_neg_eq_add, smul_mul_assoc, mul_assoc]
    rw [mapDeriv_mul, mapDeriv_ι, map_apply_ι, hx, sum_congr rfl fun i _ ↦ hterm i,
      sum_add_distrib, ← sum_mul, hs, ← mul_sum, add_comm]

end Algebra

section Deriv

variable {𝕜 M N I J : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup M] [Module 𝕜 M]
  [AddCommGroup N] [Module 𝕜 N] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

omit [Fintype I] in
/-- **The product rule, coefficientwise**: if the coefficients of `x s` and `y s` have at `t` the
derivatives of the coefficients of `x'` and `y'`, those of `x s * y s` have the derivatives of the
coefficients of `x' * y t + x t * y'` (the coefficients of a product are bilinear,
`repr_mul_apply`). -/
theorem hasDerivAt_repr_mul [Finite I] (b : Basis I 𝕜 M) {x y : 𝕜 → ExteriorAlgebra 𝕜 M}
    {x' y' : ExteriorAlgebra 𝕜 M} {t : 𝕜}
    (hx : ∀ S, HasDerivAt (fun s ↦ b.ExteriorAlgebra.repr (x s) S)
      (b.ExteriorAlgebra.repr x' S) t)
    (hy : ∀ S, HasDerivAt (fun s ↦ b.ExteriorAlgebra.repr (y s) S)
      (b.ExteriorAlgebra.repr y' S) t)
    (S : Finset I) :
    HasDerivAt (fun s ↦ b.ExteriorAlgebra.repr (x s * y s) S)
      (b.ExteriorAlgebra.repr (x' * y t + x t * y') S) t := by
  have := Fintype.ofFinite I
  have h : HasDerivAt (fun s ↦ ∑ A, ∑ B, b.ExteriorAlgebra.repr (x s) A *
      b.ExteriorAlgebra.repr (y s) B *
        b.ExteriorAlgebra.repr (b.ExteriorAlgebra A * b.ExteriorAlgebra B) S)
      (∑ A, ∑ B, (b.ExteriorAlgebra.repr x' A * b.ExteriorAlgebra.repr (y t) B +
        b.ExteriorAlgebra.repr (x t) A * b.ExteriorAlgebra.repr y' B) *
          b.ExteriorAlgebra.repr (b.ExteriorAlgebra A * b.ExteriorAlgebra B) S) t :=
    HasDerivAt.fun_sum fun A _ ↦ HasDerivAt.fun_sum fun B _ ↦
      ((hx A).fun_mul (hy B)).mul_const _
  have hfun : (fun s ↦ b.ExteriorAlgebra.repr (x s * y s) S) = fun s ↦ ∑ A, ∑ B,
      b.ExteriorAlgebra.repr (x s) A * b.ExteriorAlgebra.repr (y s) B *
        b.ExteriorAlgebra.repr (b.ExteriorAlgebra A * b.ExteriorAlgebra B) S :=
    funext fun s ↦ repr_mul_apply b (x s) (y s) S
  rw [hfun]
  convert h using 1
  rw [map_add, Finsupp.add_apply, repr_mul_apply b, repr_mul_apply b, ← sum_add_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun B _ ↦ ?_
  ring

omit [LinearOrder I] [Fintype I] [Fintype J] in
/-- **The derivative of a substitution of the generators, coefficientwise.** If the coordinates
`t ↦ b'.repr (f t (b i)) j` of the substitutions `f t` have at `t₀` the derivatives
`b'.repr (g (b i)) j`, then for every `x` the coefficients of `map (f t) x` have at `t₀` the
derivatives of the coefficients of `mapDeriv (f t₀) g x`. -/
theorem hasDerivAt_repr_map [Finite I] [Finite J] (b : Basis I 𝕜 M)
    (b' : Basis J 𝕜 N) {f : 𝕜 → M →ₗ[𝕜] N}
    {g : M →ₗ[𝕜] N} {t : 𝕜}
    (hf : ∀ i j, HasDerivAt (fun s ↦ b'.repr (f s (b i)) j) (b'.repr (g (b i)) j) t)
    (x : ExteriorAlgebra 𝕜 M) (S : Finset J) :
    HasDerivAt (fun s ↦ b'.ExteriorAlgebra.repr (map (f s) x) S)
      (b'.ExteriorAlgebra.repr (mapDeriv (f t) g x) S) t := by
  have := Fintype.ofFinite I
  have hm : ∀ m j, HasDerivAt (fun s ↦ b'.repr (f s m) j) (b'.repr (g m) j) t := by
    intro m j
    have e : ∀ φ : M →ₗ[𝕜] N, b'.repr (φ m) j = ∑ i, b.repr m i * b'.repr (φ (b i)) j := by
      intro φ
      conv_lhs => rw [← b.sum_repr m]
      rw [map_sum, map_sum, Finsupp.finsetSum_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hfun : (fun s ↦ b'.repr (f s m) j) = fun s ↦ ∑ i, b.repr m i * b'.repr (f s (b i)) j :=
      funext fun s ↦ e (f s)
    rw [e g, hfun]
    exact HasDerivAt.fun_sum fun i _ ↦ (hf i j).const_mul _
  induction x using ExteriorAlgebra.induction generalizing S with
  | algebraMap r =>
    simp only [AlgHom.commutes, mapDeriv_algebraMap, map_zero, Finsupp.zero_apply]
    exact hasDerivAt_const t _
  | ι m =>
    simp only [map_apply_ι, mapDeriv_ι, basis_repr_ι]
    rcases em (∃ j, S = {j}) with ⟨j, rfl⟩ | hS
    · have e : ∀ n : N, Finsupp.mapDomain (fun i ↦ ({i} : Finset J)) (b'.repr n) {j} =
          b'.repr n j := fun n ↦
        Finsupp.mapDomain_apply_of_injective Finset.singleton_injective _ j
      simp only [e]
      exact hm m j
    · have e : ∀ n : N, Finsupp.mapDomain (fun i ↦ ({i} : Finset J)) (b'.repr n) S = 0 :=
        fun n ↦ Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ ↦ hS ⟨j, hj.symm⟩
      simp only [e]
      exact hasDerivAt_const t _
  | mul x y hx hy =>
    simp only [map_mul]
    rw [mapDeriv_mul, add_comm]
    exact hasDerivAt_repr_mul b' hx hy S
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply]
    exact (hx S).fun_add (hy S)

omit [Fintype I] [Fintype J] in
/-- **The derivative of `t ↦ map (f t) (x t)`, coefficientwise**: under the hypotheses of
`hasDerivAt_repr_map`, if the coefficients of `x t` have at `t₀` the derivatives of those of
`x'`, the coefficients of `map (f t) (x t)` have at `t₀` the derivatives of those of
`map (f t₀) x' + mapDeriv (f t₀) g (x t₀)`. -/
theorem hasDerivAt_repr_map_apply [Finite I] [Finite J] (b : Basis I 𝕜 M)
    (b' : Basis J 𝕜 N) {f : 𝕜 → M →ₗ[𝕜] N}
    {g : M →ₗ[𝕜] N} {x : 𝕜 → ExteriorAlgebra 𝕜 M} {x' : ExteriorAlgebra 𝕜 M} {t : 𝕜}
    (hf : ∀ i j, HasDerivAt (fun s ↦ b'.repr (f s (b i)) j) (b'.repr (g (b i)) j) t)
    (hx : ∀ T, HasDerivAt (fun s ↦ b.ExteriorAlgebra.repr (x s) T)
      (b.ExteriorAlgebra.repr x' T) t)
    (S : Finset J) :
    HasDerivAt (fun s ↦ b'.ExteriorAlgebra.repr (map (f s) (x s)) S)
      (b'.ExteriorAlgebra.repr (map (f t) x' + mapDeriv (f t) g (x t)) S) t := by
  have := Fintype.ofFinite I
  have e : ∀ (y : ExteriorAlgebra 𝕜 M) (φ : ExteriorAlgebra 𝕜 M →ₗ[𝕜] ExteriorAlgebra 𝕜 N),
      b'.ExteriorAlgebra.repr (φ y) S = ∑ T, b.ExteriorAlgebra.repr y T *
        b'.ExteriorAlgebra.repr (φ (b.ExteriorAlgebra T)) S := by
    intro y φ
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr y]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hfun : (fun s ↦ b'.ExteriorAlgebra.repr (map (f s) (x s)) S) = fun s ↦
      ∑ T, b.ExteriorAlgebra.repr (x s) T *
        b'.ExteriorAlgebra.repr (map (f s) (b.ExteriorAlgebra T)) S :=
    funext fun s ↦ e (x s) (map (f s)).toLinearMap
  have h1 := e x' (map (f t)).toLinearMap
  have h2 := e (x t) (mapDeriv (f t) g)
  simp only [AlgHom.toLinearMap_apply] at h1
  rw [hfun, map_add, Finsupp.add_apply, h1, h2, ← sum_add_distrib]
  exact HasDerivAt.fun_sum fun T _ ↦
    (hx T).fun_mul (hasDerivAt_repr_map b b' hf (b.ExteriorAlgebra T) S)

end Deriv

section Norm

variable {R M N I J : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

/-- **The weighted norm of the derivative of a substitution**: if the legs satisfy
`∑ⱼ ‖f(bᵢ)ⱼ‖ ωⱼ ≤ wᵢ` and the differentiated legs `∑ⱼ ‖g(bᵢ)ⱼ‖ ωⱼ ≤ δᵢ`, then
`‖mapDeriv f g x‖_ω ≤ ∑ᵢ δᵢ ‖contractLeft (b.coord i) x‖_w` (`mapDeriv_eq_sum`, submultiplicativity
and the substitution bound). -/
theorem weightedCoeffNorm_mapDeriv_le (b : Basis I R M) (b' : Basis J R N) {f g : M →ₗ[R] N}
    {ω : J → ℝ} (hω : 0 ≤ ω) {w δ : I → ℝ}
    (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * ω j ≤ w i)
    (hg : ∀ i, ∑ j, ‖b'.repr (g (b i)) j‖ * ω j ≤ δ i) (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b' ω (mapDeriv f g x) ≤
      ∑ i, δ i * weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x) := by
  rw [mapDeriv_eq_sum b]
  refine (weightedCoeffNorm_sum_le hω _ _).trans (sum_le_sum fun i _ ↦ ?_)
  refine (weightedCoeffNorm_mul_le hω _ _).trans ?_
  rw [weightedCoeffNorm_ι]
  exact mul_le_mul (hg i) (weightedCoeffNorm_map_le_of_sum_le hω hf _)
    (weightedCoeffNorm_nonneg hω _)
    ((sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hω j)).trans (hg i))

/-- **The tree sum norm of the derivative of a substitution**: if `W(s) ≤ c ∏_{j ∈ s} ω j`,
`n ≤ aⁿ`, the legs satisfy `∑ⱼ ‖f(bᵢ)ⱼ‖ a h ωⱼ ≤ wᵢ` and the differentiated legs
`∑ⱼ ‖g(bᵢ)ⱼ‖ a h ωⱼ ≤ δᵢ`, then
`treeSumNorm b' h W (mapDeriv f g x) ≤ c ∑ᵢ δᵢ ‖contractLeft (b.coord i) x‖_w`. -/
theorem treeSumNorm_mapDeriv_le (b : Basis I R M) (b' : Basis J R N) {f g : M →ₗ[R] N}
    {h a c : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) {W : Finset J → ℝ} {ω : J → ℝ} (hω : 0 ≤ ω)
    (hW : ∀ s, W s ≤ c * ∏ j ∈ s, ω j) (ha : ∀ n : ℕ, (n : ℝ) ≤ a ^ n) {w δ : I → ℝ}
    (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * (a * h * ω j) ≤ w i)
    (hg : ∀ i, ∑ j, ‖b'.repr (g (b i)) j‖ * (a * h * ω j) ≤ δ i) (x : ExteriorAlgebra R M) :
    treeSumNorm b' h W (mapDeriv f g x) ≤
      c * ∑ i, δ i * weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x) := by
  have ha1 : (1 : ℝ) ≤ a := by simpa using ha 1
  have hw' : (0 : J → ℝ) ≤ fun j ↦ a * h * ω j := fun j ↦
    mul_nonneg (mul_nonneg (zero_le_one.trans ha1) hh) (hω j)
  exact (treeSumNorm_le_mul_weightedCoeffNorm b' hh hc hω hW ha _).trans
    (mul_le_mul_of_nonneg_left (weightedCoeffNorm_mapDeriv_le b b' hw' hf hg x) hc)

end Norm

end ExteriorAlgebra
