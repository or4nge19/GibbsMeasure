/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.SlabCycle
public import Mathlib.Analysis.Matrix.Order

/-!
# The trace of a chain of contractions and one positive semidefinite matrix

For a positive semidefinite complex matrix `A` and matrices `U_0, …, U_{n+1}` that act as
contractions of the Euclidean space (`‖U_i‖ ≤ 1` as operators, every unitary matrix among them),

  `|tr (U_0 A U_1 A ⋯ U_{n+1} A)| ≤ tr A^{n+2}`

(`Matrix.norm_trace_prod_ofFn_mul_le_re_trace_pow`). With `S = √A` the chain is cyclically the
chain `∏ᵢ S U_i S` (`Matrix.trace_prod_ofFn_mul_mul_self_eq`), and the cycle Hölder inequality of
the carrier (`ContinuousLinearMap.enorm_tsum_inner_mul_prod_ofFn_adjoint_mul_mul_le`, one compact
`R = S`) bounds it by `∏ᵢ ‖U_i‖ tr (S S)^{n+2}`.

This is the finite-dimensional form of the operator inequality
`|Tr (Ξ₁ T ⋯ Ξ_s T)| ≤ ‖T‖_{𝔖_s}^s = Tr T^s` used in YM4/LP (eq:lp-transfer-contraction),
`YM4/LP/YM4_LP.tex` L794–800 (upstream `58f1e2e`); `Matrix.trace_pow_nonneg` records that the
right side is a nonnegative real.
-/

@[expose] public section

noncomputable section

open Filter Topology ContinuousLinearMap
open scoped MatrixOrder InnerProductSpace InnerProduct ComplexOrder ENNReal

namespace Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Moving one factor `S` around a chain: `S ∏ᵢ (U_i S S) = (∏ᵢ S U_i S) S`. -/
theorem mul_list_prod_map_mul_mul_self {R : Type*} [Monoid R] (S : R) (l : List R) :
    S * (l.map fun U ↦ U * (S * S)).prod = (l.map fun U ↦ S * U * S).prod * S := by
  induction l with
  | nil => simp
  | cons U l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    calc S * (U * (S * S) * (l.map fun U ↦ U * (S * S)).prod)
        = S * U * S * (S * (l.map fun U ↦ U * (S * S)).prod) := by simp only [mul_assoc]
      _ = S * U * S * ((l.map fun U ↦ S * U * S).prod * S) := by rw [ih]
      _ = S * U * S * (l.map fun U ↦ S * U * S).prod * S := by simp only [mul_assoc]

/-- **The chain `∏ᵢ U_i (S S)` has the trace of the chain `∏ᵢ S U_i S`** (cyclicity). -/
theorem trace_prod_ofFn_mul_mul_self_eq {R : Type*} [CommSemiring R] {n : ℕ}
    (U : Fin (n + 1) → Matrix κ κ R) (S : Matrix κ κ R) :
    trace (List.ofFn fun i ↦ U i * (S * S)).prod =
      trace (List.ofFn fun i ↦ S * U i * S).prod := by
  have hl : (List.ofFn fun i ↦ U i * (S * S)) = (List.ofFn U).map fun U ↦ U * (S * S) := by
    rw [List.map_ofFn]; rfl
  have hl' : (List.ofFn fun i ↦ S * U i * S) = (List.ofFn U).map fun U ↦ S * U * S := by
    rw [List.map_ofFn]; rfl
  rw [hl, hl', List.ofFn_succ, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
  have key := mul_list_prod_map_mul_mul_self S (List.ofFn fun i : Fin n ↦ U i.succ)
  calc trace (U 0 * (S * S) * (List.map (fun U ↦ U * (S * S)) (List.ofFn fun i ↦ U i.succ)).prod)
      = trace (U 0 * S * (S * (List.map (fun U ↦ U * (S * S))
          (List.ofFn fun i ↦ U i.succ)).prod)) := by simp only [mul_assoc]
    _ = trace (U 0 * S * ((List.map (fun U ↦ S * U * S)
          (List.ofFn fun i ↦ U i.succ)).prod * S)) := by rw [key]
    _ = trace (S * (U 0 * S * (List.map (fun U ↦ S * U * S)
          (List.ofFn fun i ↦ U i.succ)).prod)) := by
        rw [← mul_assoc, trace_mul_comm]
    _ = trace (S * U 0 * S * (List.map (fun U ↦ S * U * S)
          (List.ofFn fun i ↦ U i.succ)).prod) := by simp only [mul_assoc]

/-- The diagonal entries of a matrix in the standard Hilbert basis of the Euclidean space. -/
theorem inner_toEuclideanCLM_toHilbertBasis_apply (N : Matrix κ κ ℂ) (i : κ) :
    ⟪(EuclideanSpace.basisFun κ ℂ).toHilbertBasis i,
      toEuclideanCLM (𝕜 := ℂ) N ((EuclideanSpace.basisFun κ ℂ).toHilbertBasis i)⟫_ℂ = N i i := by
  simp [EuclideanSpace.inner_single_left]

/-- The trace of a matrix in the standard Hilbert basis of the Euclidean space. -/
theorem tsum_inner_toEuclideanCLM_apply (N : Matrix κ κ ℂ) :
    ∑' i, ⟪(EuclideanSpace.basisFun κ ℂ).toHilbertBasis i,
      toEuclideanCLM (𝕜 := ℂ) N ((EuclideanSpace.basisFun κ ℂ).toHilbertBasis i)⟫_ℂ =
        N.trace := by
  rw [tsum_fintype]
  simp only [inner_toEuclideanCLM_toHilbertBasis_apply]
  rfl

omit [DecidableEq κ] in
/-- The operators of the Euclidean space have approximation numbers tending to zero. -/
theorem tendsto_approximationNumber_euclidean (R : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
    Tendsto R.approximationNumber atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Fintype.card κ)] with m hm
  refine (approximationNumber_eq_zero_of_rank_le ?_).symm
  refine (LinearMap.rank_le_domain _).trans ?_
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
  exact_mod_cast hm

/-- The trace of a power of a positive semidefinite matrix is a nonnegative real. -/
theorem trace_pow_nonneg {A : Matrix κ κ ℂ} (hA : A.PosSemidef) (n : ℕ) :
    0 ≤ (A ^ n).trace :=
  Finset.sum_nonneg fun _ _ ↦ (hA.pow n).diag_nonneg

/-- **The trace of a chain of contractions and one positive semidefinite matrix** (the
finite-dimensional form of the operator inequality used in YM4/LP (eq:lp-transfer-contraction)
L796–800):
`|tr (U_0 A ⋯ U_{n+1} A)| ≤ tr A^{n+2}` when every `U_i` is a contraction of the Euclidean
space. -/
theorem norm_trace_prod_ofFn_mul_le_re_trace_pow {n : ℕ} {A : Matrix κ κ ℂ} (hA : A.PosSemidef)
    (U : Fin (n + 2) → Matrix κ κ ℂ) (hU : ∀ i, ‖toEuclideanCLM (𝕜 := ℂ) (U i)‖ ≤ 1) :
    ‖(List.ofFn fun i ↦ U i * A).prod.trace‖ ≤ ((A ^ (n + 2)).trace).re := by
  set S := CFC.sqrt A with hSdef
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSh : Sᴴ = S := (CFC.sqrt_nonneg A).isSelfAdjoint
  set b := (EuclideanSpace.basisFun κ ℂ).toHilbertBasis
  set R := toEuclideanCLM (𝕜 := ℂ) S with hR
  have hRadj : R† = R := by
    rw [hR, ← star_eq_adjoint, ← map_star]
    exact congrArg _ hSh
  have hRR : R† * R = toEuclideanCLM (𝕜 := ℂ) A := by rw [hRadj, hR, ← map_mul, hSS]
  -- the chain in the operator form of the carrier
  have hchain : toEuclideanCLM (𝕜 := ℂ) (List.ofFn fun i ↦ S * U i * S).prod =
      1 * (List.ofFn fun a ↦ R† * (toEuclideanCLM (𝕜 := ℂ) (U a) * R)).prod := by
    rw [one_mul, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun a ↦ ?_))
    rw [hRadj]
    simp only [Function.comp_apply, map_mul, hR, mul_assoc]
  have h := enorm_tsum_inner_mul_prod_ofFn_adjoint_mul_mul_le b (n := n + 2) (by omega) 1
    (fun a ↦ toEuclideanCLM (𝕜 := ℂ) (U a)) (tendsto_approximationNumber_euclidean R)
  rw [← hchain, tsum_inner_toEuclideanCLM_apply, hRR, ← map_pow] at h
  have hnn : ∀ i, 0 ≤ ((A ^ (n + 2)) i i).re := fun i ↦
    (Complex.nonneg_iff.1 ((hA.pow (n + 2)).diag_nonneg)).1
  -- the right side is the trace of `A ^ (n + 2)`
  have hdiag : ∀ i, ‖⟪b i, toEuclideanCLM (𝕜 := ℂ) (A ^ (n + 2)) (b i)⟫_ℂ‖ₑ =
      ENNReal.ofReal (((A ^ (n + 2)) i i).re) := fun i ↦ by
    rw [inner_toEuclideanCLM_toHilbertBasis_apply, ← ofReal_norm,
      (Complex.re_eq_norm.2 (hA.pow (n + 2)).diag_nonneg).symm]
  simp only [hdiag, tsum_fintype] at h
  have hrhs : ∑ i, ENNReal.ofReal (((A ^ (n + 2)) i i).re) =
      ENNReal.ofReal ((A ^ (n + 2)).trace.re) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i, Matrix.trace, Complex.re_sum]
    rfl
  rw [hrhs] at h
  have hone : ENNReal.ofReal ‖(1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)‖ ≤ 1 :=
    ENNReal.ofReal_le_one.2 norm_id_le
  have hprod : ∏ a, ENNReal.ofReal ‖toEuclideanCLM (𝕜 := ℂ) (U a)‖ ≤ 1 :=
    Finset.prod_le_one fun a _ ↦ ENNReal.ofReal_le_one.2 (hU a)
  have h' := h.trans (mul_le_of_le_one_left zero_le (mul_le_one' hone hprod))
  have hL : (List.ofFn fun i ↦ U i * A).prod.trace =
      (List.ofFn fun i ↦ S * U i * S).prod.trace := by
    rw [← trace_prod_ofFn_mul_mul_self_eq U S, hSS]
  rw [hL]
  rw [← ofReal_norm] at h'
  exact (ENNReal.ofReal_le_ofReal_iff
    (Complex.nonneg_iff.1 (trace_pow_nonneg hA (n + 2))).1).1 h'

/-- The unitary matrices are contractions of the Euclidean space. -/
theorem norm_toEuclideanCLM_le_one_of_mem_unitaryGroup {U : Matrix κ κ ℂ}
    (hU : U ∈ unitaryGroup κ ℂ) : ‖toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := by
  have hmem : toEuclideanCLM (𝕜 := ℂ) U ∈
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩
    · rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem hU, map_one]
    · rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem hU, map_one]
  calc ‖toEuclideanCLM (𝕜 := ℂ) U‖ = ‖toEuclideanCLM (𝕜 := ℂ) U * 1‖ := by rw [mul_one]
    _ = ‖(1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)‖ :=
        CStarRing.norm_coe_unitary_mul ⟨_, hmem⟩ 1
    _ ≤ 1 := norm_id_le

end Matrix
