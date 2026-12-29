/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpin
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepContraction
public import GibbsMeasure.Model.LatticeGauge.TowerMatrix
public import GibbsMeasure.Mathlib.Analysis.Matrix.MapOfReal
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# The iterated block-spin operator along the print's one-step averages, with no hypothesis on them

The block-spin steps from the operator `T_U` of the `1`-forms
(`GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpin`) along the one-step averages of
T. Bałaban, CMP 99 (1985), 389, (3.15), `Q_j(U) = Q(Ū^{j-1}) ⋯ Q(Ū) Q(U)`: the step from level
`K - t` to level `K - t - 1` is `Q^B(Ū^{K-t}(U)) = L Q(Ū^{K-t}(U))`
(`stepBlockSumAverage contourFamily` at `levelFieldN`), in the coordinates of a basis orthonormal
for a cyclic `τ`, at the carrier's averaging `contourFamily` (CMP 109 (0.4)); the print's (3.15)
is at CMP 98's one-contour average, and the two linear parts differ at non-flat backgrounds: a
READING (DATA-ID, rv80 F2 / rv81). The bound
`‖P_t x‖² ≤ L² L^{-d} (1 + E α₀)² ‖x‖²` of these averages is PROVED here
(`exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le`; at the plaquette bound of the level,
`exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le_level`): a contraction in counting norms
for `d ≥ 3` only, so the hypothesis `c < 1` of `exists_inv_le_penaltySchurIter_towerGaugeAverage`
does not follow from it for `d ≤ 2`. The iterated statements below, at the print's weights, where
the constant of one step is below `1` in every `d`, replace that theorem for these averages.

SAID FIRST. `Q Qᴴ` is not a multiple of the identity for the `1`-forms, so the composition law of
`Matrix.penaltySchur_penaltySchur_of_mul_conjTranspose_eq` does not apply and the couplings of the
steps are bounds, not identities. The penalties are taken with the print's weights of (3.16),
`a (L^j η)^{d-2} |Q_j(U) A|²`, with the common factor `η^{d-2}` of the fine operator and of every
weight dropped, read on the block sums `Q^B = L^j Q_j`: `b_t = a (L^{t+1})^d / (L^{t+1})⁴`. In
these units the constant of one step is `c = (1 + E α₀)² / L²` (`< 1` for small `α₀` in every
dimension), where the counting constant of `Q^B` is `L² L^{-d} (1 + E α₀)²`; at the plaquette
bound of its level the step `t` has `c_t = (1 + E α₀ L^{-2(K-t)})² / L²`. The fine operator `T_U`
is that of
`exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator` (with its
differences from the print, said in `SmallFieldOneFormBlockSpin`), at any level `i ≤ K`; at
`i = K` it is the operator of depth `0` on the finest lattice. NO PRINTED COUNTERPART: the print
states no coercivity of a block-spin step and no block-spin chain for the `1`-forms.

* `blockSumStepMatrix b U t`: the matrix of `Q^B(Ū^{K-t}(U))` from depth `t` (level `K - t`) to
  depth `t + 1`, through `levelCast` (`0` for `t ≥ K`), built as `gaussianStepMatrix` is, with
  `Q^B` in place of the root part `q`; `towerConstraint_blockSumStepMatrix`: the composed step
  matrices are the matrix of `Q^B_{K-k}(U)` (`towerBlockSumAverage`);
* `exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le`: **the bound of the averages**,
  `‖P_t x‖² ≤ L² L^{-d} (1 + E α₀)² ‖x‖²` at every depth, uniformly in the volume, the depth and
  the field; `exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le_level`: the same at the
  plaquette bound of the level, `(1 + E α₀ L^{-2(K-t)})²`;
* `exists_inv_le_penaltySchurIter_blockSumStepMatrix`: **the iterated coercivity with no
  hypothesis on the averages**: for `s ≤ K`,
  `((L^s)⁴ / (L^s)^d (a⁻¹ ∑_{t<s} c^t + c^s K₀ (1 + a⁻¹) m²))⁻¹ ‖w‖² ≤ Re ⟨w, D_s w⟩`,
  `D_s = penaltySchurIter T_U P b s`, `m = L^{K-i}`, with the constants uniform in `N`, `K`, `i`
  and the field; the factor `c^s` carries `(1 + E α₀)^{2s}`, unbounded in `s` for `α₀ > 0`;
* `exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform`: **the iterated coercivity uniformly
  in the depth**: with the step-dependent `c_t`, whose factors multiply to at most
  `e^{2 E α₀ / (L² - 1)}`,
  `((L^s)⁴ / (L^s)^d e^{2 E α₀ / (L² - 1)} (a⁻¹ ∑_{t<s} L^{-2t} + L^{-2s} K₀ (1 + a⁻¹) m²))⁻¹
  ‖w‖² ≤ Re ⟨w, D_s w⟩`;
* `Multiscale.inv_balabanCoupling_succ`: at `c = L⁻²` (the flat value, `α₀ = 0`) the first term is
  the inverse of the print's coupling, `a_s⁻¹ = a⁻¹ ∑_{t<s} L^{-2t}` (CMP 99 (3.24),
  `a_{j+1} = a a_j / (a L⁻² + a_j)`, `a_1 = a`): a numerical identity of two recursions at the flat
  contraction `L⁻²`, the `a_j` of (3.24) being the couplings of the averages `Q'` of the gauge
  functions;
* `exists_inv_le_penaltySchurIter_blockSumStepMatrix_fin_one`: the witness of the hypotheses, in
  one dimension (no plaquettes) for `U(2)` with the Hermitian coordinates, at every field.
* `exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform_fin_two_one`: the witness of the
  uniform form in two dimensions at the flat field, the plaquette clause exercised.
-/

@[expose] public section

open Finset

open scoped Matrix

universe u

namespace LatticeGauge

open Multiscale

section Coordinates

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- The coordinate square length of a field is invariant under `levelCast`. -/
theorem sum_dotProduct_equivFun_levelCast (b : Module.Basis κ ℝ (selfAdjoint A)) {m n : ℕ}
    (h : m = n) (Y : LatticeLink (ι → ZMod (towerSize L N m)) ι → selfAdjoint A) :
    ∑ l, b.equivFun (levelCast ι A L N h Y l) ⬝ᵥ b.equivFun (levelCast ι A L N h Y l) =
      ∑ l, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) := by
  subst h
  rfl

/-- **A bound of a linear map of the fields in the trace norm is a bound of its matrix** in the
bases `levelBasis b`: if `∑_c |f Y (c)|² ≤ c ∑_l |Y(l)|²` for every field `Y`, then
`|M r|² ≤ c |r|²` for the matrix `M` of `f` and every real coordinate vector `r`. -/
theorem toMatrix_levelBasis_mulVec_dotProduct_le [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {i j : ℕ}
    (f : (LatticeLink (ι → ZMod (towerSize L N j)) ι → selfAdjoint A) →ₗ[ℝ]
      LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) {c : ℝ}
    (hf : ∀ Y, ∑ l, b.equivFun (f Y l) ⬝ᵥ b.equivFun (f Y l) ≤
      c * ∑ l, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l))
    (r : levelCoordIndex ι κ L N j → ℝ) :
    (LinearMap.toMatrix (levelBasis b j) (levelBasis b i) f *ᵥ r) ⬝ᵥ
        (LinearMap.toMatrix (levelBasis b j) (levelBasis b i) f *ᵥ r) ≤ c * (r ⬝ᵥ r) := by
  obtain ⟨Y, rfl⟩ : ∃ Y, (levelBasis b j).equivFun Y = r :=
    ⟨(levelBasis b j).equivFun.symm r, LinearEquiv.apply_symm_apply _ r⟩
  have hmv : LinearMap.toMatrix (levelBasis b j) (levelBasis b i) f *ᵥ
      (levelBasis b j).equivFun Y = (levelBasis b i).equivFun (f Y) :=
    LinearMap.toMatrix_mulVec_repr (levelBasis b j) (levelBasis b i) f Y
  rw [hmv, dotProduct_levelBasis_equivFun, dotProduct_levelBasis_equivFun]
  exact hf Y

end Coordinates

/-! ### The step matrices of the block-sum averages -/

section StepMatrix

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A))
  (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- **The step matrices of the block-sum averages of the background `U`**: for `t < K`, the
matrix of the one-step block-sum average `stepBlockSumAverage contourFamily` at `levelFieldN` of
level `K - t` (the print's `Ū^t`; `L` times the factor `Q(Ū^t)` of T. Bałaban, CMP 99 (1985), 389,
(3.15), at the carrier's averaging `contourFamily` (CMP 109 (0.4)); the print's (3.15) is at
CMP 98's one-contour average, and the two linear parts differ at non-flat backgrounds: a READING
(DATA-ID, rv80 F2 / rv81)) from depth `t` (level `K - t`) to depth `t + 1`
(level `K - (t + 1)`), through `levelCast`, in the bases `levelBasis b`; `0` for `t ≥ K`. It is
built as `gaussianStepMatrix` is, with `Q^B` in place of the root part `q`. -/
noncomputable def blockSumStepMatrix (t : ℕ) :
    Matrix (levelCoordIndex ι κ L N (K - (t + 1))) (levelCoordIndex ι κ L N (K - t)) ℝ :=
  if h : t < K then
    LinearMap.toMatrix (levelBasis b (K - t)) (levelBasis b (K - (t + 1)))
      (stepBlockSumAverage (L := L) (M := towerSize L N (K - (t + 1))) contourFamily
        (levelFieldN A L N K U (K - (t + 1) + 1)) ∘ₗ
          (levelCast ι A L N (by omega : K - t = K - (t + 1) + 1)).toLinearMap)
  else 0

omit [Fintype κ] [DecidableEq κ] [NeZero L] [NeZero N] in
/-- The composition through `levelCast`: `Q^B(Ū^{n+1}(U)) ∘ levelCast ∘ Q^B_m(U) = Q^B_n(U)` for
`m = n + 1`, by the definition of `towerBlockSumAverage`. -/
theorem stepBlockSumAverage_comp_levelCast_comp {n m : ℕ} (h : m = n + 1) (hn : n < K) :
    (stepBlockSumAverage (L := L) (M := towerSize L N n) contourFamily
        (levelFieldN A L N K U (n + 1)) ∘ₗ (levelCast ι A L N h).toLinearMap) ∘ₗ
        towerBlockSumAverage contourFamily U m =
      towerBlockSumAverage contourFamily U n := by
  subst h
  rw [towerBlockSumAverage_of_lt contourFamily U hn]
  rfl

/-- **The composed step matrices are the matrix of the block-sum average of the level**: for
every `k ≤ K`, `Matrix.towerConstraint (blockSumStepMatrix b U) k` is the matrix of `Q^B_{K-k}(U)`
(`towerBlockSumAverage contourFamily U (K - k)`, `L^k` times the `Q_k(U)` of T. Bałaban, CMP 99
(1985), 389, (3.15), at the carrier's averaging `contourFamily`, CMP 109 (0.4): a READING, DATA-ID)
in the bases `levelBasis b`, at every background (the composition is the definition of
`towerBlockSumAverage`). -/
theorem towerConstraint_blockSumStepMatrix {k : ℕ} (hk : k ≤ K) :
    Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (blockSumStepMatrix b U) k =
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) := by
  induction k with
  | zero =>
    rw [Matrix.towerConstraint_zero]
    change (1 : Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℝ) =
      LinearMap.toMatrix (levelBasis b K) (levelBasis b K) (towerBlockSumAverage contourFamily U K)
    rw [towerBlockSumAverage_self, LinearMap.toMatrix_id]
  | succ k ih =>
    rw [Matrix.towerConstraint_succ', ih (by omega), blockSumStepMatrix,
      dite_eq_left_of_eq_true (eq_true (show k < K by omega)), ← LinearMap.toMatrix_comp]
    congr 1
    exact stepBlockSumAverage_comp_levelCast_comp U _ (by omega)

end StepMatrix

section Contraction

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

/-- **The one-step averages of the `1`-forms at the plaquette bound of their level**: for `L ≥ 2`
and a basis `b` orthonormal for a cyclic `τ` there are `E ≥ 0` and `ρ > 0`, depending on `d`, `L`,
`A`, `τ`, `b` only, such that on every tower with `2 ((2 d + 3) L + 1) ≤ L N`, at every fine field
whose plaquettes are within `α₀ η²` of `1`, `0 ≤ α₀ ≤ ρ`, `η = L^{-K}`, every step matrix
`P_t = blockSumStepMatrix b U t` satisfies `‖P_t x‖² ≤ L² L^{-d} (1 + E α₀ L^{-2(K-t)})² ‖x‖²` on
the complex coordinate vectors: the step `t < K` reads the field of level `K - t`, whose
plaquettes are within `2 α₀ L^{-2(K-t)}` of `1`
(`exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le_level`); for `t ≥ K` the
matrix is `0`. -/
theorem exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le_level (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ E ρ : ℝ, 0 ≤ E ∧ 0 < ρ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α₀ : ℝ}, 0 ≤ α₀ → α₀ ≤ ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (t : ℕ) (x : levelCoordIndex ι κ L N (K - t) → ℂ),
        RCLike.re (star ((blockSumStepMatrix b U t).map Complex.ofRealHom *ᵥ x) ⬝ᵥ
            ((blockSumStepMatrix b U t).map Complex.ofRealHom *ᵥ x)) ≤
          (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ *
            (1 + E * α₀ * (((L : ℝ) ^ (K - t))⁻¹) ^ 2) ^ 2 * RCLike.re (star x ⬝ᵥ x) := by
  obtain ⟨E, ρ, hE, hρ, H⟩ :=
    exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le_level (ι := ι) hL hτ hb
  refine ⟨E, ρ, hE, hρ, fun N K _ hN U α₀ hα₀ hαρ hU t x ↦ ?_⟩
  refine Matrix.re_star_dotProduct_map_ofReal_mulVec_self_le (fun r ↦ ?_) x
  by_cases h : t < K
  · simp only [blockSumStepMatrix, h, ↓reduceDIte]
    refine toMatrix_levelBasis_mulVec_dotProduct_le b _ (fun Y ↦ ?_) r
    have e : K - (t + 1) + 1 = K - t := by omega
    exact (H N K hN U hα₀ hαρ hU (K - (t + 1)) (by omega)
      (levelCast ι A L N (by omega) Y)).trans_eq
        (by rw [sum_dotProduct_equivFun_levelCast, e])
  · simp only [blockSumStepMatrix, h, ↓reduceDIte, Matrix.zero_mulVec, zero_dotProduct]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (r i))

/-- **The bound of the one-step averages of the `1`-forms at a background** (a contraction in
counting norms for `d ≥ 3` only: the hypothesis `c < 1` of
`exists_inv_le_penaltySchurIter_towerGaugeAverage` does not follow from it for `d ≤ 2`; the
corollary of `exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le_level`): for `L ≥ 2` and a
basis `b` orthonormal for a cyclic `τ` there are `E ≥ 0` and `ρ > 0`, depending on `d`, `L`, `A`,
`τ`, `b` only, such that on every tower with `2 ((2 d + 3) L + 1) ≤ L N`, at every fine field
whose plaquettes are within `α₀ η²` of `1`, `0 ≤ α₀ ≤ ρ`, `η = L^{-K}`, every step matrix
`P_t = blockSumStepMatrix b U t` satisfies `‖P_t x‖² ≤ L² L^{-d} (1 + E α₀)² ‖x‖²` on the complex
coordinate vectors. -/
theorem exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ E ρ : ℝ, 0 ≤ E ∧ 0 < ρ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α₀ : ℝ}, 0 ≤ α₀ → α₀ ≤ ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (t : ℕ) (x : levelCoordIndex ι κ L N (K - t) → ℂ),
        RCLike.re (star ((blockSumStepMatrix b U t).map Complex.ofRealHom *ᵥ x) ⬝ᵥ
            ((blockSumStepMatrix b U t).map Complex.ofRealHom *ᵥ x)) ≤
          (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * (1 + E * α₀) ^ 2 *
            RCLike.re (star x ⬝ᵥ x) := by
  obtain ⟨E, ρ, hE, hρ, H⟩ :=
    exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le_level (ι := ι) hL hτ hb
  refine ⟨E, ρ, hE, hρ, fun N K _ hN U α₀ hα₀ hαρ hU t x ↦
    (H N K hN U hα₀ hαρ hU t x).trans ?_⟩
  have ht1 : (((L : ℝ) ^ (K - t))⁻¹) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by
      exact_mod_cast NeZero.one_le)))
  have hEα : 0 ≤ E * α₀ := mul_nonneg hE hα₀
  have h1 : 1 + E * α₀ * (((L : ℝ) ^ (K - t))⁻¹) ^ 2 ≤ 1 + E * α₀ := by
    have := mul_le_of_le_one_right hEα ht1
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    h1 2) (by positivity)) (Matrix.re_star_dotProduct_nonneg x)

end Contraction

/-! ### The print's couplings -/

namespace Multiscale

/-- **The inverse of Bałaban's coupling is the geometric sum of the recursion of the block-spin
constants at the flat contraction `L⁻²`** (T. Bałaban, CMP 99 (1985), 389, (3.24),
`a_{j+1} = a a_j / (a L⁻² + a_j)`, `a_1 = a`): `a_{j+1}⁻¹ = a⁻¹ ∑_{t ≤ j} L^{-2t}`. -/
theorem inv_balabanCoupling_succ {a : ℝ} (ha : 0 < a) (L j : ℕ) :
    (balabanCoupling a L (j + 1))⁻¹ = a⁻¹ * ∑ t ∈ range (j + 1), (1 / (L : ℝ) ^ 2) ^ t := by
  induction j with
  | zero =>
    change a⁻¹ = a⁻¹ * ∑ t ∈ range 1, (1 / (L : ℝ) ^ 2) ^ t
    rw [Finset.sum_range_one, pow_zero, mul_one]
  | succ j ih =>
    have hx := (balabanCoupling_pos (L := L) ha (j + 1)).ne'
    have ha' : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    have hx' : balabanCoupling a L (j + 1) * (balabanCoupling a L (j + 1))⁻¹ = 1 :=
      mul_inv_cancel₀ hx
    rw [show balabanCoupling a L (j + 1 + 1) = a * balabanCoupling a L (j + 1) /
      (a / (L : ℝ) ^ 2 + balabanCoupling a L (j + 1)) from balabanCoupling_add_two a L j,
      geom_sum_succ, inv_div]
    linear_combination (((L : ℝ) ^ 2)⁻¹ * (balabanCoupling a L (j + 1))⁻¹) * ha' +
      a⁻¹ * hx' + ((L : ℝ) ^ 2)⁻¹ * ih

end Multiscale

/-! ### The iterated coercivity -/

section Iterated

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]

variable (ι κ L) in
/-- **The identification of the coordinates of the fine `1`-forms with the bonds of the torus**:
a link and a colour index `(l, a)` is the bond `((l.site, l.dir), a)` of `BondOn univ κ`. -/
def levelCoordEquivBondOn (N K : ℕ) [NeZero N] :
    levelCoordIndex ι κ L N K ≃ BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ :=
  (LatticeLink.equivProd.prodCongr (Equiv.refl κ)).trans
    (Equiv.subtypeUnivEquiv fun _ ↦ Or.inl (mem_univ _)).symm

/-- **The iterated block-spin operator from the operator of the `1`-forms along the print's
one-step averages, with no hypothesis on the averages**: for `L ≥ 2` and a basis `b` orthonormal
for a cyclic `τ` there are `κ₀ > 0`, `K₀ > 0` and `E ≥ 0`, depending on `d`, `L`, `A`, `τ`, `b`
only, such that under the hypotheses of
`exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator` on the volume, the
field (`α₀ ≤ κ₀`) and the averages `Q'_i(U)`, `m^d Q^B_i(U)` of `T_U`, with
`c = (1 + E α₀)² / L²`: `c < 1`, and for every `a > 0` and every `s ≤ K` the iterated operator
`D_s = penaltySchurIter T_U P b s` along the step matrices `P_t = blockSumStepMatrix b U t` of
`Q^B(Ū^{K-t}(U))` with the penalties `b_t = a (L^{t+1})^d / (L^{t+1})⁴` (the print's weight
`a (L^j η)^{d-2}` of CMP 99 (3.16) with the common factor `η^{d-2}` dropped, read on the block
sums) satisfies
`((L^s)⁴ / (L^s)^d (a⁻¹ ∑_{t<s} c^t + c^s K₀ (1 + a⁻¹) m²))⁻¹ ‖w‖² ≤ Re ⟨w, D_s w⟩`, `m = L^{K-i}`,
with the constants `κ₀`, `K₀`, `E` uniform in `N`, `K`, the level `i` and the field; the factor
`c^s` carries `(1 + E α₀)^{2s}`, unbounded in `s` for `α₀ > 0` (the form uniform in the depth is
`exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform`). The bound of the averages is
`exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le`; the recursion of the constants is
`Matrix.inv_mul_re_le_penaltySchurIter_of_le`. -/
theorem exists_inv_le_penaltySchurIter_blockSumStepMatrix
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ K₀ > 0, ∃ E : ℝ, 0 ≤ E ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₀ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) → ∀ i ≤ K,
      ∀ (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
      Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily U i)
            (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      ∀ a : ℝ, 0 < a →
        (1 + E * α₀) ^ 2 / (L : ℝ) ^ 2 < 1 ∧
        ∀ s ≤ K, ∀ w : levelCoordIndex ι κ L N (K - s) → ℂ,
          (((L : ℝ) ^ s) ^ 4 / ((L : ℝ) ^ s) ^ Fintype.card ι *
            (a⁻¹ * ∑ t ∈ range s, ((1 + E * α₀) ^ 2 / (L : ℝ) ^ 2) ^ t +
              ((1 + E * α₀) ^ 2 / (L : ℝ) ^ 2) ^ s *
                (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)))⁻¹ * RCLike.re (star w ⬝ᵥ w) ≤
            RCLike.re (star w ⬝ᵥ (Matrix.penaltySchurIter
              (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
              ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
                  (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
              (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
              (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4) s *ᵥ
                w)) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, H⟩ :=
    exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator
      (ι := ι) hL hτ hb
  obtain ⟨E, ρ, hE, hρ, HQ⟩ :=
    exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le (ι := ι) hL hτ hb
  have hE1 : (0 : ℝ) < 2 * E + 1 := by linarith
  refine ⟨min κ₀ (min ρ (1 / (2 * E + 1))), lt_min hκ₀ (lt_min hρ (one_div_pos.2 hE1)), K₀, hK₀,
    E, hE, fun N K _ hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha ↦ ?_⟩
  have h1a : α₀ ≤ κ₀ := h1.trans (min_le_left _ _)
  have h1b : α₀ ≤ ρ := (h1.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h1c : α₀ ≤ 1 / (2 * E + 1) := (h1.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hEα0 : 0 ≤ E * α₀ := mul_nonneg hE h0
  have hEα : E * α₀ ≤ 1 / 2 := by
    have h2 : E * α₀ ≤ E * (1 / (2 * E + 1)) := mul_le_mul_of_nonneg_left h1c hE
    have h3 : E * (1 / (2 * E + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hE1 two_pos]
      linarith
    linarith
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hc1 : (1 + E * α₀) ^ 2 / (L : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hL0 2)]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  refine ⟨hc1, fun s _ w ↦ ?_⟩
  have hm : (0 : ℝ) < ((L : ℝ) ^ (K - i)) ^ 2 := by positivity
  have hK : 0 < K₀ * (1 + a⁻¹) := by positivity
  have hμ : 0 < (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ := by positivity
  have hT : ∀ v, (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v)) := fun v ↦ by
    have h := H N K hN U α₀ h0 h1a hU i hi Q' Q hQ' hQ a ha v
    rw [Matrix.re_star_dotProduct_self]
    calc (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ∑ j, ‖v j‖ ^ 2
        = (K₀ * (1 + a⁻¹))⁻¹ * ((((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ∑ j, ‖v j‖ ^ 2) := by
          rw [mul_inv, mul_assoc]
      _ ≤ (K₀ * (1 + a⁻¹))⁻¹ * (K₀ * (1 + a⁻¹) * RCLike.re (star v ⬝ᵥ
            (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v))) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK.le)
      _ = _ := inv_mul_cancel_left₀ hK.ne' _
  have hbs : ∀ t : ℕ,
      0 < a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4 := fun t ↦ by
    positivity
  have hcQ : (0 : ℝ) ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * (1 + E * α₀) ^ 2 := by
    positivity
  have hA : ∀ v, (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
          (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K) *ᵥ v)) :=
    fun v ↦ by
      have hTs : ∀ v' : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
          ∑ x, (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ‖v' x‖ ^ 2 ≤
            RCLike.re (star v' ⬝ᵥ (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v')) := fun v' ↦ by
        rw [← Finset.mul_sum, ← Matrix.re_star_dotProduct_self]
        exact hT v'
      have h := Matrix.sum_mul_norm_sq_le_re_submatrix (levelCoordEquivBondOn ι κ L N K).injective
        hTs v
      beta_reduce at h
      rwa [← Finset.mul_sum, ← Matrix.re_star_dotProduct_self] at h
  refine Matrix.inv_mul_re_le_penaltySchurIter_of_le
    (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
    (c := fun _ ↦ (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * (1 + E * α₀) ^ 2)
    (m := fun t ↦ ((L : ℝ) ^ t) ^ 4 / ((L : ℝ) ^ t) ^ Fintype.card ι *
      (a⁻¹ * ∑ u ∈ range t, ((1 + E * α₀) ^ 2 / (L : ℝ) ^ 2) ^ u +
        ((1 + E * α₀) ^ 2 / (L : ℝ) ^ 2) ^ t * (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)))
    hμ hA hbs (fun _ ↦ hcQ)
    (fun t x ↦ HQ N K hN U h0 h1b hU t x) ?_ (fun t ↦ ?_) s w
  · rw [inv_inv]
    simp
  · have e4 : (L : ℝ) ^ 4 * ((L : ℝ) ^ 2)⁻¹ = (L : ℝ) ^ 2 := by
      rw [show (L : ℝ) ^ 4 = (L : ℝ) ^ 2 * (L : ℝ) ^ 2 by ring, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 hL0.ne'), mul_one]
    rw [inv_div, geom_sum_succ]
    refine le_of_eq ?_
    linear_combination (-(((L : ℝ) ^ Fintype.card ι)⁻¹ * (1 + E * α₀) ^ 2 * ((L : ℝ) ^ t) ^ 4 *
      (((L : ℝ) ^ t) ^ Fintype.card ι)⁻¹ *
      (a⁻¹ * ∑ u ∈ range t, ((1 + E * α₀) ^ 2 / (L : ℝ) ^ 2) ^ u +
        ((1 + E * α₀) ^ 2 / (L : ℝ) ^ 2) ^ t *
          (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)))) * e4

/-- **The iterated block-spin operator along the print's one-step averages, uniformly in the
depth**: for `L ≥ 2` and a basis `b` orthonormal for a cyclic `τ` there are `κ₀ > 0`, `K₀ > 0`
and `E ≥ 0`, depending on `d`, `L`, `A`, `τ`, `b` only, such that under the hypotheses of
`exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator` (`α₀ ≤ κ₀`), for
every `a > 0` and every `s ≤ K` the iterated operator `D_s = penaltySchurIter T_U P b s` along
`P_t = blockSumStepMatrix b U t` with the penalties `b_t = a (L^{t+1})^d / (L^{t+1})⁴` satisfies
`((L^s)⁴ / (L^s)^d e^{2 E α₀ / (L² - 1)} (a⁻¹ ∑_{t<s} L^{-2t} + L^{-2s} K₀ (1 + a⁻¹) m²))⁻¹ ‖w‖²
  ≤ Re ⟨w, D_s w⟩`, `m = L^{K-i}`. The step `t` contracts by
`c_t = (1 + E α₀ L^{-2(K-t)})² / L²` in the units of (3.16) (the plaquette bound of its level,
`exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le_level`), and the product of the factors
`(1 + E α₀ L^{-2(K-t)})² ≤ e^{2 E α₀ L^{-2(K-t)}}` over `t < s ≤ K` is at most
`e^{2 E α₀ / (L² - 1)}`: the constants and the factor `e^{2 E α₀ / (L² - 1)}` do not depend on
`N`, `K`, the level `i`, `s` or the field; the remaining factor `L^{-2s} m² = L^{2(K-i-s)}` is the
fine operator's (`m² K₀ (1 + a⁻¹)` is its inverse coercivity constant). At `α₀ = 0` the first term
is `a_s⁻¹` (`Multiscale.inv_balabanCoupling_succ`; a numerical identity of two recursions at the
flat contraction `L⁻²`, the `a_j` of (3.24) being the couplings of `Q'`). NO PRINTED COUNTERPART:
the print states no coercivity of a block-spin step. -/
theorem exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ K₀ > 0, ∃ E : ℝ, 0 ≤ E ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₀ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) → ∀ i ≤ K,
      ∀ (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
      Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily U i)
            (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      ∀ a : ℝ, 0 < a → ∀ s ≤ K, ∀ w : levelCoordIndex ι κ L N (K - s) → ℂ,
        (((L : ℝ) ^ s) ^ 4 / ((L : ℝ) ^ s) ^ Fintype.card ι *
          (Real.exp (2 * E * α₀ / ((L : ℝ) ^ 2 - 1)) *
            (a⁻¹ * ∑ t ∈ range s, (1 / (L : ℝ) ^ 2) ^ t +
              (1 / (L : ℝ) ^ 2) ^ s * (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2))))⁻¹ *
            RCLike.re (star w ⬝ᵥ w) ≤
          RCLike.re (star w ⬝ᵥ (Matrix.penaltySchurIter
            (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
            ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
                (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
            (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
            (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4) s *ᵥ
              w)) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, H⟩ :=
    exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator
      (ι := ι) hL hτ hb
  obtain ⟨E, ρ, hE, hρ, HQ⟩ :=
    exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le_level (ι := ι) hL hτ hb
  refine ⟨min κ₀ ρ, lt_min hκ₀ hρ, K₀, hK₀, E, hE,
    fun N K _ hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha s hs w ↦ ?_⟩
  have h1a : α₀ ≤ κ₀ := h1.trans (min_le_left _ _)
  have h1b : α₀ ≤ ρ := h1.trans (min_le_right _ _)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hK : 0 < K₀ * (1 + a⁻¹) := by positivity
  obtain ⟨μi, hμi⟩ : ∃ μi : ℝ, μi = K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2 := ⟨_, rfl⟩
  have hμi0 : 0 < μi := by
    rw [hμi]
    positivity
  rw [← hμi]
  -- the fine operator, read on the coordinates of the tower
  have hT : ∀ v, μi⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v)) := fun v ↦ by
    have h := H N K hN U α₀ h0 h1a hU i hi Q' Q hQ' hQ a ha v
    rw [Matrix.re_star_dotProduct_self, hμi]
    calc (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ∑ j, ‖v j‖ ^ 2
        = (K₀ * (1 + a⁻¹))⁻¹ * ((((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ∑ j, ‖v j‖ ^ 2) := by
          rw [mul_inv, mul_assoc]
      _ ≤ (K₀ * (1 + a⁻¹))⁻¹ * (K₀ * (1 + a⁻¹) * RCLike.re (star v ⬝ᵥ
            (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v))) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK.le)
      _ = _ := inv_mul_cancel_left₀ hK.ne' _
  have hA : ∀ v, μi⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
          (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K) *ᵥ v)) :=
    fun v ↦ by
      have hTs : ∀ v' : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
          ∑ x, μi⁻¹ * ‖v' x‖ ^ 2 ≤
            RCLike.re (star v' ⬝ᵥ (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v')) := fun v' ↦ by
        rw [← Finset.mul_sum, ← Matrix.re_star_dotProduct_self]
        exact hT v'
      have h := Matrix.sum_mul_norm_sq_le_re_submatrix (levelCoordEquivBondOn ι κ L N K).injective
        hTs v
      beta_reduce at h
      rwa [← Finset.mul_sum, ← Matrix.re_star_dotProduct_self] at h
  -- the per-step factors and the comparison sequence
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun t ↦ E * α₀ * (((L : ℝ) ^ (K - t))⁻¹) ^ 2 := ⟨_, rfl⟩
  have hx0 : ∀ t, 0 ≤ x t := fun t ↦ by
    simp only [hx]
    exact mul_nonneg (mul_nonneg hE h0) (sq_nonneg _)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hrpos : 0 < r := by
    rw [hr]
    positivity
  have hr0 : 0 ≤ r := hrpos.le
  rw [← hr]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun t ↦ a⁻¹ * ∑ u ∈ range t, r ^ u + r ^ t * μi :=
    ⟨_, rfl⟩
  have hS0 : ∀ t, 0 ≤ S t := fun t ↦ by
    simp only [hS]
    positivity
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, P = fun t ↦ Real.exp (2 * ∑ u ∈ range t, x u) := ⟨_, rfl⟩
  obtain ⟨Aₜ, hAt⟩ : ∃ Aₜ : ℕ → ℝ,
      Aₜ = fun t ↦ ((L : ℝ) ^ t) ^ 4 / ((L : ℝ) ^ t) ^ Fintype.card ι := ⟨_, rfl⟩
  have hAt0 : ∀ t, 0 ≤ Aₜ t := fun t ↦ by
    simp only [hAt]
    positivity
  have hstep : ∀ t, (a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)⁻¹ +
      (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * (1 + x t) ^ 2 * (Aₜ t * (P t * S t)) ≤
        Aₜ (t + 1) * (P (t + 1) * S (t + 1)) := fun t ↦ by
    have hb' : (a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)⁻¹ =
        Aₜ (t + 1) * a⁻¹ := by
      simp only [hAt]
      rw [inv_div]
      ring
    have hc' : (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * Aₜ t = Aₜ (t + 1) * r := by
      simp only [hAt, hr]
      rw [pow_succ]
      field_simp
      ring
    have hP' : P (t + 1) = P t * Real.exp (2 * x t) := by
      simp only [hP]
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    have hS' : S (t + 1) = a⁻¹ + r * S t := by
      simp only [hS]
      rw [geom_sum_succ, pow_succ]
      ring
    have hexp : (1 + x t) ^ 2 ≤ Real.exp (2 * x t) := by
      calc (1 + x t) ^ 2 ≤ Real.exp (x t) ^ 2 :=
            pow_le_pow_left₀ (by linarith [hx0 t]) (by linarith [Real.add_one_le_exp (x t)]) 2
        _ = Real.exp (2 * x t) := by rw [← Real.exp_nat_mul]; norm_num
    have hP1 : 1 ≤ P (t + 1) := by
      simp only [hP]
      exact Real.one_le_exp (mul_nonneg zero_le_two (Finset.sum_nonneg fun u _ ↦ hx0 u))
    have hPt : 0 ≤ P t := by
      simp only [hP]
      exact (Real.exp_pos _).le
    calc (a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)⁻¹ +
          (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * (1 + x t) ^ 2 * (Aₜ t * (P t * S t))
        = Aₜ (t + 1) * a⁻¹ + Aₜ (t + 1) * r * (1 + x t) ^ 2 * (P t * S t) := by
          rw [hb']
          linear_combination ((1 + x t) ^ 2 * (P t * S t)) * hc'
      _ ≤ Aₜ (t + 1) * (P (t + 1) * a⁻¹) +
          Aₜ (t + 1) * r * Real.exp (2 * x t) * (P t * S t) := by
          refine add_le_add (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (inv_nonneg.2 ha.le) hP1) (hAt0 _)) ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
            (mul_nonneg (hAt0 _) hr0)) (mul_nonneg hPt (hS0 t))
      _ = Aₜ (t + 1) * (P (t + 1) * S (t + 1)) := by
          rw [hS', hP']
          ring
  have hbs : ∀ t : ℕ,
      0 < a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4 := fun t ↦ by
    positivity
  have key := Matrix.inv_mul_re_le_penaltySchurIter_of_le
    (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
    (Q := fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
    (b := fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
    (c := fun t ↦ (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * (1 + x t) ^ 2)
    (m := fun t ↦ Aₜ t * (P t * S t)) (inv_pos.2 hμi0) hA hbs
    (fun t ↦ show 0 ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * (1 + x t) ^ 2 by positivity)
    (fun t y ↦ by
      rw [hx]
      exact HQ N K hN U h0 h1b hU t y)
    (by
      change μi⁻¹⁻¹ ≤ Aₜ 0 * (P 0 * S 0)
      rw [hAt, hP, hS]
      simp)
    hstep s w
  -- the product of the factors
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((L : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    positivity
  have hq1 : q < 1 := by
    rw [hq]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hxq : ∀ u, (((L : ℝ) ^ (K - u))⁻¹) ^ 2 = q ^ (K - u) := fun u ↦ by
    rw [hq, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have htel : ∀ t, t ≤ K →
      (1 - q) * ∑ u ∈ range t, q ^ (K - u) + q ^ (K + 1) = q ^ (K + 1 - t) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih (by omega),
        show K + 1 - t = K - t + 1 by omega, show K + 1 - (t + 1) = K - t by omega, pow_succ]
      ring
  have hgeo : ∑ u ∈ range s, x u ≤ E * α₀ / ((L : ℝ) ^ 2 - 1) := by
    have h2 := htel s hs
    have hpow : q ^ (K + 1 - s) ≤ q := pow_le_of_le_one hq0 hq1.le (by omega)
    have hsum : ∑ u ∈ range s, q ^ (K - u) ≤ q / (1 - q) := by
      rw [le_div_iff₀ (by linarith), mul_comm]
      have : 0 ≤ q ^ (K + 1) := pow_nonneg hq0 _
      linarith
    have hqL : q / (1 - q) = 1 / ((L : ℝ) ^ 2 - 1) := by
      have hL4 : (1 : ℝ) < (L : ℝ) ^ 2 := by nlinarith
      have hy0 : (L : ℝ) ^ 2 ≠ 0 := by positivity
      have h1q : 1 - ((L : ℝ) ^ 2)⁻¹ ≠ 0 := (sub_pos.2 (inv_lt_one_of_one_lt₀ hL4)).ne'
      rw [hq, div_eq_div_iff h1q (sub_pos.2 hL4).ne', mul_sub, inv_mul_cancel₀ hy0]
      ring
    simp only [hx]
    rw [← Finset.mul_sum]
    simp only [hxq]
    calc E * α₀ * ∑ u ∈ range s, q ^ (K - u) ≤ E * α₀ * (1 / ((L : ℝ) ^ 2 - 1)) :=
          mul_le_mul_of_nonneg_left (hsum.trans_eq hqL) (mul_nonneg hE h0)
      _ = E * α₀ / ((L : ℝ) ^ 2 - 1) := by ring
  have hPs : P s ≤ Real.exp (2 * E * α₀ / ((L : ℝ) ^ 2 - 1)) := by
    simp only [hP]
    refine Real.exp_le_exp.2 ?_
    exact (mul_le_mul_of_nonneg_left hgeo zero_le_two).trans_eq (by ring)
  have hmpos : 0 < Aₜ s * (P s * S s) := by
    have hA0 : 0 < Aₜ s := by
      simp only [hAt]
      positivity
    have hPpos : 0 < P s := by
      simp only [hP]
      exact Real.exp_pos _
    have hSpos : 0 < S s := by
      simp only [hS]
      positivity
    positivity
  have hle : Aₜ s * (P s * S s) ≤ ((L : ℝ) ^ s) ^ 4 / ((L : ℝ) ^ s) ^ Fintype.card ι *
      (Real.exp (2 * E * α₀ / ((L : ℝ) ^ 2 - 1)) *
        (a⁻¹ * ∑ t ∈ range s, r ^ t + r ^ s * μi)) := by
    have e1 : Aₜ s = ((L : ℝ) ^ s) ^ 4 / ((L : ℝ) ^ s) ^ Fintype.card ι := by rw [hAt]
    have e2 : S s = a⁻¹ * ∑ t ∈ range s, r ^ t + r ^ s * μi := by rw [hS]
    rw [← e1, ← e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPs (hS0 s)) (hAt0 s)
  exact (mul_le_mul_of_nonneg_right (inv_anti₀ hmpos hle)
    (Matrix.re_star_dotProduct_nonneg w)).trans key

end Iterated

/-! ### Witness -/

section Witness

open scoped Matrix.Norms.L2Operator

/-- **Witness of the hypotheses at every field**: in one dimension (no plaquettes), on the towers
`(ℤ/2^K 11)¹` (`2 ((2 d + 3) L + 1) = 22 = L N`) for `U(2)` with the trace `re tr` and the
Hermitian coordinates (`reTrace_hermitianBasis_mul`), the hypotheses of
`exists_inv_le_penaltySchurIter_blockSumStepMatrix` hold at every field `U` with `α₀ = 0`: there
are `K₀ > 0` and `E ≥ 0` with the bound of that theorem at `c = (1 + E · 0)² / 2²` for every
depth `K`, level `i ≤ K`, `a > 0` and `s ≤ K`. -/
theorem exists_inv_le_penaltySchurIter_blockSumStepMatrix_fin_one :
    ∃ K₀ > 0, ∃ E : ℝ, 0 ≤ E ∧ ∀ (K : ℕ)
      (U : LatticeLink (Fin 1 → ZMod (towerSize 2 11 K)) (Fin 1) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)), ∀ i ≤ K,
      ∀ (Q' : Matrix ((Fin 1 → ZMod (towerSize 2 11 K)) × (Fin 2 × Fin 2))
          ((Fin 1 → ZMod (towerSize 2 11 K)) × (Fin 2 × Fin 2)) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (Fin 1 → ZMod (towerSize 2 11 K))) 2 (K - i)
          (fun _ ↦ univ) × (Fin 2 × Fin 2))
          (((Fin 1 → ZMod (towerSize 2 11 K)) × Fin 1) × (Fin 2 × Fin 2)) ℂ),
      Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner 2 (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis (Matrix.hermitianBasis (n := Fin 2)) K)
          (levelSiteBasis (Matrix.hermitianBasis (n := Fin 2)) i)
          (towerGaugeAverage contourFamily U i) (towerIndex 2 11 K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q = Matrix.of (fun r p ↦ (((((2 : ℕ) : ℝ) ^ (K - i)) ^ Fintype.card (Fin 1) *
        LinearMap.toMatrix (levelBasis (Matrix.hermitianBasis (n := Fin 2)) K)
          (levelBasis (Matrix.hermitianBasis (n := Fin 2)) i)
          (towerBlockSumAverage contourFamily U i)
            (⟨towerIndex 2 11 K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      ∀ a : ℝ, 0 < a → ∀ s ≤ K, ∀ w : levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 11 (K - s) → ℂ,
        ((((2 : ℕ) : ℝ) ^ s) ^ 4 / (((2 : ℕ) : ℝ) ^ s) ^ Fintype.card (Fin 1) *
          (a⁻¹ * ∑ t ∈ range s, ((1 + E * 0) ^ 2 / ((2 : ℕ) : ℝ) ^ 2) ^ t +
            ((1 + E * 0) ^ 2 / ((2 : ℕ) : ℝ) ^ 2) ^ s *
              (K₀ * (1 + a⁻¹) * (((2 : ℕ) : ℝ) ^ (K - i)) ^ 2)))⁻¹ * RCLike.re (star w ⬝ᵥ w) ≤
          RCLike.re (star w ⬝ᵥ (Matrix.penaltySchurIter
            (X := fun t ↦ levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 11 (K - t))
            ((multiscaleOneFormOperator univ 2 (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin 2))
                (reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
                (reTrace_hermitianBasis_mul (Fin 2)) (U l)) Q' Q a).submatrix
                (levelCoordEquivBondOn (Fin 1) (Fin 2 × Fin 2) 2 11 K)
                (levelCoordEquivBondOn (Fin 1) (Fin 2 × Fin 2) 2 11 K))
            (fun t ↦ (blockSumStepMatrix (Matrix.hermitianBasis (n := Fin 2)) U t).map
              Complex.ofRealHom)
            (fun t ↦ a * (((2 : ℕ) : ℝ) ^ (t + 1)) ^ Fintype.card (Fin 1) /
              (((2 : ℕ) : ℝ) ^ (t + 1)) ^ 4) s *ᵥ w)) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, E, hE, H⟩ :=
    exists_inv_le_penaltySchurIter_blockSumStepMatrix (ι := Fin 1) (L := 2) le_rfl
      (τ := reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
      (b := Matrix.hermitianBasis (n := Fin 2)) (reTrace_hermitianBasis_mul (Fin 2))
  refine ⟨K₀, hK₀, E, hE, fun K U i hi Q' Q hQ' hQ a ha ↦
    (H 11 K (by simp) U 0 le_rfl hκ₀.le
      (fun p ↦ absurd p.dir1_lt_dir2 (by
        rw [Subsingleton.elim p.dir1 p.dir2]
        exact lt_irrefl _)) i hi Q' Q hQ' hQ a ha).2⟩

/-- **Witness of the uniform iterated coercivity in two dimensions at the flat field**: on the
towers `(ℤ/2^K 15)²` (`2 ((2 d + 3) L + 1) = 30 = L N` at `d = 2`, `L = 2`) for `U(2)` with the
trace `re tr` and the Hermitian coordinates, at `U = 1` (its plaquettes are `1`, so the plaquette
hypothesis holds at `α₀ = 0`), there are `K₀ > 0` and `E ≥ 0` with the bound of
`exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform` at `α₀ = 0` for every depth `K`, level
`i ≤ K`, `a > 0` and `s ≤ K`. -/
theorem exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform_fin_two_one :
    ∃ K₀ > 0, ∃ E : ℝ, 0 ≤ E ∧ ∀ (K : ℕ), ∀ i ≤ K,
      ∀ (Q' : Matrix ((Fin 2 → ZMod (towerSize 2 15 K)) × (Fin 2 × Fin 2))
          ((Fin 2 → ZMod (towerSize 2 15 K)) × (Fin 2 × Fin 2)) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (Fin 2 → ZMod (towerSize 2 15 K))) 2 (K - i)
          (fun _ ↦ univ) × (Fin 2 × Fin 2))
          (((Fin 2 → ZMod (towerSize 2 15 K)) × Fin 2) × (Fin 2 × Fin 2)) ℂ),
      Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner 2 (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis (Matrix.hermitianBasis (n := Fin 2)) K)
          (levelSiteBasis (Matrix.hermitianBasis (n := Fin 2)) i)
          (towerGaugeAverage contourFamily
            (fun _ ↦ (1 : unitary (Matrix (Fin 2) (Fin 2) ℂ))) i)
            (towerIndex 2 15 K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q = Matrix.of (fun r p ↦ (((((2 : ℕ) : ℝ) ^ (K - i)) ^ Fintype.card (Fin 2) *
        LinearMap.toMatrix (levelBasis (Matrix.hermitianBasis (n := Fin 2)) K)
          (levelBasis (Matrix.hermitianBasis (n := Fin 2)) i)
          (towerBlockSumAverage contourFamily
            (fun _ ↦ (1 : unitary (Matrix (Fin 2) (Fin 2) ℂ))) i)
            (⟨towerIndex 2 15 K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      ∀ a : ℝ, 0 < a → ∀ s ≤ K, ∀ w : levelCoordIndex (Fin 2) (Fin 2 × Fin 2) 2 15 (K - s) → ℂ,
        ((((2 : ℕ) : ℝ) ^ s) ^ 4 / (((2 : ℕ) : ℝ) ^ s) ^ Fintype.card (Fin 2) *
          (Real.exp (2 * E * 0 / (((2 : ℕ) : ℝ) ^ 2 - 1)) *
            (a⁻¹ * ∑ t ∈ range s, (1 / ((2 : ℕ) : ℝ) ^ 2) ^ t +
              (1 / ((2 : ℕ) : ℝ) ^ 2) ^ s *
                (K₀ * (1 + a⁻¹) * (((2 : ℕ) : ℝ) ^ (K - i)) ^ 2))))⁻¹ *
            RCLike.re (star w ⬝ᵥ w) ≤
          RCLike.re (star w ⬝ᵥ (Matrix.penaltySchurIter
            (X := fun t ↦ levelCoordIndex (Fin 2) (Fin 2 × Fin 2) 2 15 (K - t))
            ((multiscaleOneFormOperator univ 2 (K - i) (fun _ ↦ univ)
              (fun _ ↦ selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin 2))
                (reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
                (reTrace_hermitianBasis_mul (Fin 2)) 1) Q' Q a).submatrix
                (levelCoordEquivBondOn (Fin 2) (Fin 2 × Fin 2) 2 15 K)
                (levelCoordEquivBondOn (Fin 2) (Fin 2 × Fin 2) 2 15 K))
            (fun t ↦ (blockSumStepMatrix (Matrix.hermitianBasis (n := Fin 2))
              (fun _ ↦ (1 : unitary (Matrix (Fin 2) (Fin 2) ℂ))) t).map Complex.ofRealHom)
            (fun t ↦ a * (((2 : ℕ) : ℝ) ^ (t + 1)) ^ Fintype.card (Fin 2) /
              (((2 : ℕ) : ℝ) ^ (t + 1)) ^ 4) s *ᵥ w)) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, E, hE, H⟩ :=
    exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform (ι := Fin 2) (L := 2) le_rfl
      (τ := reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
      (b := Matrix.hermitianBasis (n := Fin 2)) (reTrace_hermitianBasis_mul (Fin 2))
  refine ⟨K₀, hK₀, E, hE, fun K i hi Q' Q hQ' hQ a ha s hs w ↦ ?_⟩
  exact H 15 K (by norm_num) (fun _ ↦ 1) 0 le_rfl hκ₀.le
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) i hi Q' Q hQ' hQ a ha s hs w

end Witness

end LatticeGauge

/-- info:
'LatticeGauge.sum_dotProduct_equivFun_levelCast' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_dotProduct_equivFun_levelCast

/-- info:
'LatticeGauge.toMatrix_levelBasis_mulVec_dotProduct_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_levelBasis_mulVec_dotProduct_le

/-- info:
'LatticeGauge.blockSumStepMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.blockSumStepMatrix

/-- info:
'LatticeGauge.exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le

/-- info:
'LatticeGauge.Multiscale.inv_balabanCoupling_succ' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inv_balabanCoupling_succ

/-- info:
'LatticeGauge.levelCoordEquivBondOn' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelCoordEquivBondOn

/-- info:
'LatticeGauge.exists_inv_le_penaltySchurIter_blockSumStepMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_inv_le_penaltySchurIter_blockSumStepMatrix

/-- info:
'LatticeGauge.exists_inv_le_penaltySchurIter_blockSumStepMatrix_fin_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_inv_le_penaltySchurIter_blockSumStepMatrix_fin_one

/-- info:
'LatticeGauge.stepBlockSumAverage_comp_levelCast_comp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepBlockSumAverage_comp_levelCast_comp

/-- info:
'LatticeGauge.towerConstraint_blockSumStepMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerConstraint_blockSumStepMatrix

/-- info:
'LatticeGauge.exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le_level' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le_level

/-- info:
'LatticeGauge.exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform

/-- info:
'LatticeGauge.exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform_fin_two_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform_fin_two_one
