/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CharacterRowBounds
public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeExp

/-!
# FBM1's printed zero-row constant `a' = max(C_5, C_00) ∑_n e^{-γ |n|_∞}`

QED3.tex 31a47c5 l.7139–7157: from the pointwise bounds eq:zero-blocked-holder (constants `C_5`,
`γ_5'`, l.6951–6954) and eq:level-zero-kernel (`C_00`, `a_z`, l.7078–7081), FBM1 chooses
`γ = ½ min(γ_5', a_z)` and `a' = max(C_5, C_00) ∑_{n ∈ ℤ³} e^{-γ |n|_∞}` (l.7150–7154), and
"the preceding estimates imply" eq:zero-row-bounds. This file proves the passage from pointwise
decay of the localized blocks to the localized row norm `N_γ` with that sum.

## Main results

* `ZMod.norm_valMinAbs_sub_le_torusSupDist`, `ZMod.sum_exp_neg_mul_torusSupDist_le_tsum`: the
  shortest displacements of the torus `(ℤ/n)^ι` inject into `ℤ^ι` with sup norm at most the sup
  distance, so `∑_{z'} e^{-γ d_∞(z, z')} ≤ ∑_{v ∈ ℤ^ι} e^{-γ |v|_∞}` for `γ > 0`.
* `Matrix.weightedRowNorm_expWeight_torusSupDist_le_tsum`: a matrix on the torus with entries at
  most `C e^{-γ' d_∞}` has `N_γ ≤ C ∑_{v ∈ ℤ^ι} e^{-γ |v|_∞}` for `0 < 2 γ ≤ γ'` (FBM1's
  `γ ≤ γ'/2`).
* `Matrix.blockNorm_piEuclidean_le_of_forall`, `Matrix.norm_mulVec_le_blockNorm_piEuclidean_mul`:
  the localized `ℓ^∞(ℓ²)` operator norm `‖1_{Δ_z} T 1_{Δ_{z'}}‖_{∞→∞}` (l.7139–7143, the Euclidean
  spinor norm of l.7783) is the best constant `K` in `|(T f)(x)|_2 ≤ K ‖f‖_∞` for `x` over `Δ_z`
  and `f` supported over `Δ_{z'}`; `Matrix.blockNorm_piEuclidean_le_card_mul` bounds it by the
  component blocks `|T(x, x')|_2`.
* `ZMod.torusSupDist_torusCoarse_of_eq_one`: blocks of side one are an isometry.
* `AffineSignedPerm.rows_le_tsum_of_zeroBlockedHolder`, `…_of_levelZeroKernel` and their
  converses `zeroBlockedHolder_of_rows`, `levelZeroKernel_of_rows`: the passage between FBM1's
  pointwise displays and the localized row norms, in abstract form.
* `AffineSignedPerm.IsZeroBlockedHolderConstant` (eq:zero-blocked-holder, l.6951–6954, at every
  depth `k ≥ 1`) and `AffineSignedPerm.IsLevelZeroKernelConstant` (eq:level-zero-kernel,
  l.7078–7081) at the zero-field operators of `IsZeroRowConstant`, every character and every
  translate of the blocks; witnesses
  `exists_isZeroBlockedHolderConstant_isLevelZeroKernelConstant`.
* `AffineSignedPerm.IsZeroRowConstant.of_printed` (l.7150–7157): if `(γ_5', C_5)` and
  `(a_z, C_00)` satisfy the two displays, `C_5, C_00 ≥ 1`, then FBM1's printed
  `γ = ½ min(γ_5', a_z)` and `a' = max(C_5, C_00) ∑_n e^{-γ|n|_∞}` are a zero-row constant;
  `exists_printed_isZeroRowConstant` combines it with the witnesses.
* `IsZeroBlockedHolderConstant.mono`, `IsLevelZeroKernelConstant.mono` (a smaller rate and a
  larger constant) and `exists_printed_isZeroRowConstant_le`: the printed `γ` below and the printed
  `a'` above any given rate and constant, at constants satisfying the two displays (the printed
  `a'` of the FBM1 finals `exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level`,
  `exists_chargeCeiling_centred_expansion_add_seam_forall_level`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix WithLp
open scoped NNReal

namespace ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
/-- **The shortest displacement has sup norm at most the sup torus distance**:
`|((z μ - z' μ).valMinAbs)_μ|_∞ ≤ d_∞(z, z')`. -/
theorem norm_valMinAbs_sub_le_torusSupDist (z z' : ι → ZMod n) :
    ‖fun μ ↦ (z μ - z' μ).valMinAbs‖ ≤ (torusSupDist z z' : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun μ ↦ ?_
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast natAbs_valMinAbs_le_torusSupDist z z' μ

/-- **The torus sum of `e^{-γ d_∞}` is at most the lattice sum** `∑_{v ∈ ℤ^ι} e^{-γ |v|_∞}`
(`γ > 0`): the shortest displacements from `z` inject the torus into `ℤ^ι`
(`ZMod.coe_valMinAbs`) and do not increase the sup distance
(`ZMod.norm_valMinAbs_sub_le_torusSupDist`). -/
theorem sum_exp_neg_mul_torusSupDist_le_tsum [NeZero n] {γ : ℝ} (hγ : 0 < γ)
    (z : ι → ZMod n) :
    ∑ z', Real.exp (-(γ * torusSupDist z z')) ≤ ∑' v : ι → ℤ, Real.exp (-(γ * ‖v‖)) := by
  have hinj : Injective fun z' : ι → ZMod n ↦ fun μ ↦ (z μ - z' μ).valMinAbs := by
    intro a b h
    funext μ
    have h' := congrArg (fun v : ι → ℤ ↦ ((v μ : ℤ) : ZMod n)) h
    simp only [coe_valMinAbs] at h'
    exact sub_right_injective h'
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  refine Summable.tsum_le_tsum_of_inj _ hinj (fun _ _ ↦ (Real.exp_pos _).le) (fun z' ↦ ?_)
    Summable.of_finite (summable_exp_neg_mul_norm_int hγ)
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
    (norm_valMinAbs_sub_le_torusSupDist z z') hγ.le))

end ZMod

namespace Matrix

/-- **`N_γ` from pointwise decay** (QED3.tex 31a47c5 l.7150–7154): a matrix on the torus
`(ℤ/n)^ι` whose entries are at most `C e^{-γ' d_∞(z, z')}` has localized row norm
`N_γ = sup_z ∑_{z'} e^{γ d_∞(z, z')} ‖A z z'‖ ≤ C ∑_{v ∈ ℤ^ι} e^{-γ |v|_∞}` for `0 < γ`,
`2 γ ≤ γ'`: `e^{γ d - γ' d} ≤ e^{-γ d}` and `ZMod.sum_exp_neg_mul_torusSupDist_le_tsum`. -/
theorem weightedRowNorm_expWeight_torusSupDist_le_tsum {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup R] {n : ℕ} [NeZero n] {γ γ' C : ℝ} (hγ : 0 < γ)
    (hγγ' : 2 * γ ≤ γ') (A : Matrix (ι → ZMod n) (ι → ZMod n) R)
    (hA : ∀ z z', ‖A z z'‖ ≤ C * Real.exp (-(γ' * ZMod.torusSupDist z z'))) :
    (weightedRowNorm (expWeight γ fun z z' : ι → ZMod n ↦ (ZMod.torusSupDist z z' : ℝ)) A :
      ℝ) ≤ C * ∑' v : ι → ℤ, Real.exp (-(γ * ‖v‖)) := by
  have hC : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (hA 0 0))
  set K := C * ∑' v : ι → ℤ, Real.exp (-(γ * ‖v‖)) with hKdef
  have hK : 0 ≤ K := mul_nonneg hC (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hrow : ∀ z : ι → ZMod n, ∑ z', Real.exp (γ * ZMod.torusSupDist z z') * ‖A z z'‖ ≤ K := by
    intro z
    calc ∑ z', Real.exp (γ * ZMod.torusSupDist z z') * ‖A z z'‖
        ≤ ∑ z', C * Real.exp (-(γ * ZMod.torusSupDist z z')) := sum_le_sum fun z' _ ↦ by
          have hd : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
          calc Real.exp (γ * ZMod.torusSupDist z z') * ‖A z z'‖
              ≤ Real.exp (γ * ZMod.torusSupDist z z') *
                  (C * Real.exp (-(γ' * ZMod.torusSupDist z z'))) :=
                mul_le_mul_of_nonneg_left (hA z z') (Real.exp_pos _).le
            _ = C * Real.exp (γ * ZMod.torusSupDist z z' - γ' * ZMod.torusSupDist z z') := by
                rw [sub_eq_add_neg, Real.exp_add]
                ring
            _ ≤ C * Real.exp (-(γ * ZMod.torusSupDist z z')) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
                  nlinarith [mul_le_mul_of_nonneg_right hγγ' hd])) hC
      _ = C * ∑ z', Real.exp (-(γ * ZMod.torusSupDist z z')) := by rw [mul_sum]
      _ ≤ K := mul_le_mul_of_nonneg_left (ZMod.sum_exp_neg_mul_torusSupDist_le_tsum hγ z) hC
  have h : weightedRowNorm (expWeight γ fun z z' : ι → ZMod n ↦ (ZMod.torusSupDist z z' : ℝ))
      A ≤ K.toNNReal := by
    refine weightedRowNorm_le_iff.2 fun z ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hK, NNReal.coe_sum]
    refine le_of_eq_of_le (sum_congr rfl fun z' _ ↦ ?_) (hrow z)
    rw [NNReal.coe_mul, coe_expWeight, coe_nnnorm]
  exact (NNReal.coe_le_coe.2 h).trans_eq (Real.coe_toNNReal _ hK)

variable {𝕜 m n s s' Y : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype s] [Fintype s']
  [DecidableEq n] [DecidableEq s'] [DecidableEq Y]

/-- The localized `ℓ^∞(ℓ²)` operator norm is nonnegative. -/
theorem blockNorm_piEuclidean_nonneg (p : m → Y) (q : n → Y) (A : Matrix (m × s) (n × s') 𝕜)
    (y y' : Y) :
    0 ≤ (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
      blockNorm (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A y y') := by
  let := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s')
  exact norm_nonneg _

/-- **The localized `ℓ^∞(ℓ²)` operator norm from pointwise bounds** (QED3.tex 31a47c5
l.7139–7143): if `|(A f)(x)|_2 ≤ K S` for every `x` over the block `y` and every `f` supported
over the block `y'` with `|f(x')|_2 ≤ S`, then `‖1_y A 1_{y'}‖_{∞(2)} ≤ K`. -/
theorem blockNorm_piEuclidean_le_of_forall (p : m → Y) (q : n → Y)
    (A : Matrix (m × s) (n × s') 𝕜) (y y' : Y) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ g : n × s' → 𝕜, (∀ b, q b.1 ≠ y' → g b = 0) → ∀ S : ℝ, 0 ≤ S →
      (∀ j, ‖(toLp 2 fun τ ↦ g (j, τ) : EuclideanSpace 𝕜 s')‖ ≤ S) →
      ∀ i, p i = y → ‖(toLp 2 fun σ ↦ (A *ᵥ g) (i, σ) : EuclideanSpace 𝕜 s)‖ ≤ K * S) :
    (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
      blockNorm (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A y y') ≤ K := by
  let := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s')
  set T := toPiEuclideanCLM
    (blockIndicator (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A y y') with hT
  change ‖T‖ ≤ K
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  set g : n × s' → 𝕜 := fun b ↦ if q b.1 = y' then v b.1 b.2 else 0 with hg
  have hTv : T v i = toLp 2 fun σ ↦ if p i = y then (A *ᵥ g) (i, σ) else 0 := by
    ext σ
    rw [hT, toPiEuclideanCLM_apply, PiLp.toLp_apply]
    simp only [mulVec, dotProduct, blockIndicator_apply, hg]
    split_ifs with hi
    · refine sum_congr rfl fun b _ ↦ ?_
      by_cases hb : q b.1 = y' <;> simp [hi, hb]
    · exact sum_eq_zero fun b _ ↦ by simp [hi]
  rw [hTv]
  by_cases hi : p i = y
  · simp only [hi, ite_true]
    refine h g (fun b hb ↦ by simp [hg, hb]) ‖v‖ (norm_nonneg _) (fun j ↦ ?_) i hi
    by_cases hj : q j = y'
    · simp only [hg, hj, ite_true, toLp_ofLp]
      exact norm_le_pi_norm v j
    · simp only [hg, hj, ite_false]
      rw [← Pi.zero_def, toLp_zero, norm_zero]
      exact norm_nonneg v
  · simp only [hi, ite_false]
    rw [← Pi.zero_def, toLp_zero, norm_zero]
    exact mul_nonneg hK (norm_nonneg v)

/-- **Pointwise bounds from the localized `ℓ^∞(ℓ²)` operator norm**: for `f` supported over the
block `y'` with `|f(x')|_2 ≤ S` and `x` over the block `y`,
`|(A f)(x)|_2 ≤ ‖1_y A 1_{y'}‖_{∞(2)} S`. -/
theorem norm_mulVec_le_blockNorm_piEuclidean_mul (p : m → Y) (q : n → Y)
    (A : Matrix (m × s) (n × s') 𝕜) (y y' : Y) (g : n × s' → 𝕜)
    (hg : ∀ b, q b.1 ≠ y' → g b = 0) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ j, ‖(toLp 2 fun τ ↦ g (j, τ) : EuclideanSpace 𝕜 s')‖ ≤ S) (i : m) (hi : p i = y) :
    ‖(toLp 2 fun σ ↦ (A *ᵥ g) (i, σ) : EuclideanSpace 𝕜 s)‖ ≤
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        blockNorm (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A y y') * S := by
  let := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s')
  set T := toPiEuclideanCLM
    (blockIndicator (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A y y') with hT
  change _ ≤ ‖T‖ * S
  set v : n → EuclideanSpace 𝕜 s' := fun j ↦ toLp 2 fun τ ↦ g (j, τ) with hv
  have hTv : T v i = toLp 2 fun σ ↦ (A *ᵥ g) (i, σ) := by
    ext σ
    rw [hT, toPiEuclideanCLM_apply, PiLp.toLp_apply]
    simp only [mulVec, dotProduct, blockIndicator_apply, hv, hi, true_and, PiLp.toLp_apply]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb : q b.1 = y'
    · simp [hb]
    · simp [hb, hg b hb]
  have hvS : ‖v‖ ≤ S := (pi_norm_le_iff_of_nonneg hS0).2 hS
  rw [← hTv]
  exact (norm_le_pi_norm (T v) i).trans ((T.le_opNorm v).trans
    (mul_le_mul_of_nonneg_left hvS (norm_nonneg _)))

/-- **The localized `ℓ^∞(ℓ²)` operator norm is at most the number of sites of the column block
times the largest `ℓ² → ℓ²` norm of the component blocks `A(x, x')`** (`Matrix.comp`). -/
theorem blockNorm_piEuclidean_le_card_mul (p : m → Y) (q : n → Y)
    (A : Matrix (m × s) (n × s') 𝕜) (y y' : Y) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, p i = y → q j = y' →
      (letI : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup;
        ‖(Matrix.comp m n s s' 𝕜).symm A i j‖) ≤ K) :
    (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
      blockNorm (fun a : m × s ↦ p a.1) (fun b : n × s' ↦ q b.1) A y y') ≤
      (univ.filter fun j ↦ q j = y').card * K := by
  refine blockNorm_piEuclidean_le_of_forall p q A y y' (by positivity)
    fun g hg S hS0 hS i hi ↦ ?_
  let : NormedAddCommGroup (Matrix s s' 𝕜) := Matrix.instL2OpNormedAddCommGroup
  set F := univ.filter fun j ↦ q j = y' with hF
  have hfun : (fun σ ↦ (A *ᵥ g) (i, σ)) =
      ∑ j ∈ F, ((Matrix.comp m n s s' 𝕜).symm A i j *ᵥ fun τ ↦ g (j, τ)) := by
    funext σ
    rw [Finset.sum_apply, hF, Finset.sum_filter]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.comp_symm_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · exact sum_eq_zero fun τ _ ↦ by rw [hg (j, τ) hj, mul_zero]
  rw [hfun, toLp_sum]
  calc ‖∑ j ∈ F, (toLp 2 ((Matrix.comp m n s s' 𝕜).symm A i j *ᵥ fun τ ↦ g (j, τ)) :
        EuclideanSpace 𝕜 s)‖
      ≤ ∑ j ∈ F, ‖(toLp 2 ((Matrix.comp m n s s' 𝕜).symm A i j *ᵥ fun τ ↦ g (j, τ)) :
          EuclideanSpace 𝕜 s)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ F, K * S := sum_le_sum fun j hj ↦ by
        have h2 := Matrix.l2_opNorm_mulVec ((Matrix.comp m n s s' 𝕜).symm A i j)
          (toLp 2 fun τ ↦ g (j, τ))
        exact h2.trans (mul_le_mul (h i j hi (mem_filter.1 hj).2) (hS j) (norm_nonneg _) hK)
    _ = F.card * K * S := by rw [sum_const, nsmul_eq_mul]; ring

end Matrix

namespace ZMod

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- **The sup distance vanishes only on the diagonal.** -/
theorem eq_of_torusSupDist_eq_zero {x y : ι → ZMod n} (h : torusSupDist x y = 0) : x = y := by
  funext μ
  have hμ := (natAbs_valMinAbs_le_torusSupDist x y μ).trans_eq h
  exact sub_eq_zero.1 ((valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 (Nat.le_zero.1 hμ)))

/-- **Blocks of side one are an isometry**: at `a = 1` the coarse-graining
`EuclideanSpace.torusCoarse a R` (the identification `ℤ/(1 · R) ≅ ℤ/R`) preserves the sup
distance. -/
theorem torusSupDist_torusCoarse_of_eq_one {a R : ℕ} [NeZero R] (ha : a = 1)
    (x y : ι → ZMod (a * R)) :
    torusSupDist (EuclideanSpace.torusCoarse a R x) (EuclideanSpace.torusCoarse a R y) =
      torusSupDist x y := by
  subst ha
  have key : ∀ (k : ℕ) (hk : k = R) (x y : ι → ZMod k),
      torusSupDist (fun i ↦ ((x i).val : ZMod R)) (fun i ↦ ((y i).val : ZMod R)) =
        torusSupDist x y := by
    intro k hk x y
    subst hk
    simp only [natCast_zmod_val]
  change torusSupDist (fun i ↦ (((x i).val / 1 : ℕ) : ZMod R))
    (fun i ↦ (((y i).val / 1 : ℕ) : ZMod R)) = _
  simp only [Nat.div_one]
  exact key (1 * R) (one_mul R) x y

end ZMod

namespace AffineSignedPerm

open ZMod Complex LatticeGauge LatticeGauge.Abelian EuclideanSpace
open scoped Kronecker

section Abstract

/-- The Euclidean norm of a componentwise quotient by a positive real. -/
theorem norm_toLp_div_ofReal {s : Type*} [Fintype s] (a : s → ℂ) {D : ℝ} (hD : 0 < D) :
    ‖(toLp 2 fun σ ↦ a σ / (D : ℂ) : EuclideanSpace ℂ s)‖ =
      ‖(toLp 2 a : EuclideanSpace ℂ s)‖ / D := by
  have h : (fun σ ↦ a σ / (D : ℂ)) = ((D : ℂ)⁻¹) • a := by
    funext σ
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [h, toLp_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le,
    inv_mul_eq_div]

variable {V s : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] {R : ℕ} [NeZero R]

/-- **FBM1 (zero-row-bounds) at depth from (zero-blocked-holder)** (QED3.tex 31a47c5
l.7139–7157, abstract form): if `v = M f` satisfies
`|v(x)|_2 + D(x, x')⁻¹ |U v(x') - v(x)|_2 ≤ C₅ e^{-γ₅ d(z, z')} ‖f‖_∞` for every `f` supported
over the block `z'`, every `x` over the block `z` and every short pair `(x, x')`, then for
`0 < 2γ ≤ γ₅` the localized row norms of `M` and of its Hölder quotients on every family of short
pairs are at most `C₅ ∑_{n ∈ ℤ³} e^{-γ |n|_∞}`. -/
theorem rows_le_tsum_of_zeroBlockedHolder (β₁ : V → Fin 3 → ZMod R) (short : V → V → Prop)
    (hrefl : ∀ x, short x x) (D : V → V → ℝ) (hD : ∀ x x', 0 < D x x') (U : V → V → ℂ)
    (c : ℝ) (M₀ : Matrix (V × s) (V × s) ℂ) {γ γ₅ C₅ : ℝ} (hγ : 0 < γ) (hγγ₅ : 2 * γ ≤ γ₅)
    (hC₅ : 0 ≤ C₅)
    (hP : ∀ (z' : Fin 3 → ZMod R) (f : V × s → ℂ), (∀ b, β₁ b.1 ≠ z' → f b = 0) → ∀ S : ℝ,
      (∀ v, ‖(toLp 2 fun σ ↦ f (v, σ) : EuclideanSpace ℂ s)‖ ≤ S) →
      ∀ x x', short x x' →
      ‖(toLp 2 fun σ ↦ ((c • M₀) *ᵥ f) (x, σ) : EuclideanSpace ℂ s)‖ +
        ‖(toLp 2 fun σ ↦ U x x' * ((c • M₀) *ᵥ f) (x', σ) - ((c • M₀) *ᵥ f) (x, σ) :
          EuclideanSpace ℂ s)‖ / D x x' ≤
        C₅ * Real.exp (-(γ₅ * torusSupDist (β₁ x) z')) * S) :
    (letI := piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := V) (n := V) (s := s) (s' := s);
      (weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R ↦ (torusSupDist z z' : ℝ))
        (of (blockNorm (fun x : V × s ↦ β₁ x.1) (fun x : V × s ↦ β₁ x.1) (c • M₀))) : ℝ)) ≤
      C₅ * ∑' n : Fin 3 → ℤ, Real.exp (-(γ * ‖n‖)) ∧
    ∀ (Q : Type) [Fintype Q] (fst snd : Q → V), (∀ q, short (fst q) (snd q)) →
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := Q) (n := V) (s := s) (s' := s);
        (weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R ↦ (torusSupDist z z' : ℝ))
          (of (blockNorm (fun r : Q × s ↦ β₁ (fst r.1)) (fun x : V × s ↦ β₁ x.1)
            (c • (Matrix.holderQuotient (s := s) fst snd (fun q ↦ D (fst q) (snd q))
              (fun q ↦ U (fst q) (snd q)) * M₀)))) : ℝ)) ≤
        C₅ * ∑' n : Fin 3 → ℤ, Real.exp (-(γ * ‖n‖)) := by
  refine ⟨weightedRowNorm_expWeight_torusSupDist_le_tsum hγ hγγ₅ _ fun z z' ↦ ?_,
    fun Q _ fst snd hs ↦ weightedRowNorm_expWeight_torusSupDist_le_tsum hγ hγγ₅ _ fun z z' ↦ ?_⟩
  · rw [of_apply, Real.norm_of_nonneg (blockNorm_piEuclidean_nonneg _ _ _ _ _)]
    refine blockNorm_piEuclidean_le_of_forall _ _ _ z z' (by positivity)
      fun g hg S _ hS i hi ↦ ?_
    have h := hP z' g hg S hS i i (hrefl i)
    rw [hi] at h
    exact le_of_add_le_of_nonneg_left h (div_nonneg (norm_nonneg _) (hD i i).le)
  · rw [of_apply, Real.norm_of_nonneg (blockNorm_piEuclidean_nonneg (fun q ↦ β₁ (fst q)) _ _ _ _)]
    refine blockNorm_piEuclidean_le_of_forall (fun q ↦ β₁ (fst q)) _ _ z z' (by positivity)
      fun g hg S _ hS i hi ↦ ?_
    have h := hP z' g hg S hS (fst i) (snd i) (hs i)
    rw [hi] at h
    have hmv : (fun σ ↦ ((c • (Matrix.holderQuotient (s := s) fst snd
        (fun q ↦ D (fst q) (snd q))
        (fun q ↦ U (fst q) (snd q)) * M₀)) *ᵥ g) (i, σ)) =
        fun σ ↦ (U (fst i) (snd i) * ((c • M₀) *ᵥ g) (snd i, σ) - ((c • M₀) *ᵥ g) (fst i, σ)) /
          (D (fst i) (snd i) : ℂ) := by
      funext σ
      rw [← Matrix.mul_smul, ← mulVec_mulVec, Matrix.holderQuotient_mulVec_apply]
      rfl
    rw [hmv, norm_toLp_div_ofReal _ (hD _ _)]
    exact le_of_add_le_of_nonneg_right h (norm_nonneg _)

/-- **FBM1 (zero-row-bounds) at level zero from (level-zero-kernel)** (QED3.tex 31a47c5
l.7146–7161, abstract form): if every block of `β` has at most `48` points (the chamber points of
one site at level zero) and the kernel `48 G` has component blocks
`|48 G(x, x')|_2 ≤ C e^{-a_z d(β x, β x')}`, then for `0 < 2γ ≤ a_z` both `N_γ(G)` and the kernel
row norm `N_γ^ker(48 G)` are at most `C ∑_{n ∈ ℤ³} e^{-γ |n|_∞}`:
`‖1_z G 1_{z'}‖_{∞(2)} ≤ ∑_{x' ∈ Δ_{z'}} |G(x, x')|_2 ≤ 48 · C e^{-a_z d}/48`. -/
theorem rows_le_tsum_of_levelZeroKernel (β : V → Fin 3 → ZMod R)
    (hcard : ∀ z', (univ.filter fun v ↦ β v = z').card ≤ 48) (G : Matrix (V × s) (V × s) ℂ)
    {γ az C : ℝ} (hγ : 0 < γ) (hγaz : 2 * γ ≤ az) (hC : 0 ≤ C)
    (hG : ∀ x x', (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
      ‖(Matrix.comp V V s s ℂ).symm ((48 : ℂ) • G) x x'‖) ≤
        C * Real.exp (-(az * torusSupDist (β x) (β x')))) :
    (letI := piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := V) (n := V) (s := s) (s' := s);
      (weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R ↦ (torusSupDist z z' : ℝ))
        (of (blockNorm (fun x : V × s ↦ β x.1) (fun x : V × s ↦ β x.1) G)) : ℝ)) ≤
      C * ∑' n : Fin 3 → ℤ, Real.exp (-(γ * ‖n‖)) ∧
    (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
      letI := Matrix.normedAddCommGroup (m := V) (n := V) (α := Matrix s s ℂ);
      (weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R ↦ (torusSupDist z z' : ℝ))
        (of (blockNorm β β ((Matrix.comp V V s s ℂ).symm ((48 : ℂ) • G)))) : ℝ)) ≤
      C * ∑' n : Fin 3 → ℤ, Real.exp (-(γ * ‖n‖)) := by
  let : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup
  let : NormedSpace ℂ (Matrix s s ℂ) := Matrix.instL2OpNormedSpace
  have hsmul : ∀ x x', (Matrix.comp V V s s ℂ).symm ((48 : ℂ) • G) x x' =
      (48 : ℂ) • (Matrix.comp V V s s ℂ).symm G x x' := fun _ _ ↦ rfl
  refine ⟨weightedRowNorm_expWeight_torusSupDist_le_tsum hγ hγaz _ fun z z' ↦ ?_, ?_⟩
  · rw [of_apply, Real.norm_of_nonneg (blockNorm_piEuclidean_nonneg _ _ _ _ _)]
    have hK : 0 ≤ C * Real.exp (-(az * torusSupDist z z')) / 48 := by positivity
    refine (blockNorm_piEuclidean_le_card_mul β β G z z' hK fun i j hi hj ↦ ?_).trans ?_
    · have h := hG i j
      rw [hsmul, norm_smul, hi, hj, Complex.norm_ofNat] at h
      rw [le_div_iff₀ (by norm_num)]
      linarith only [h]
    · calc ((univ.filter fun j ↦ β j = z').card : ℝ) *
            (C * Real.exp (-(az * torusSupDist z z')) / 48)
          ≤ 48 * (C * Real.exp (-(az * torusSupDist z z')) / 48) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard z') hK
        _ = C * Real.exp (-(az * torusSupDist z z')) := by ring
  · let := Matrix.normedAddCommGroup (m := V) (n := V) (α := Matrix s s ℂ)
    refine weightedRowNorm_expWeight_torusSupDist_le_tsum hγ hγaz _ fun z z' ↦ ?_
    have hK : 0 ≤ C * Real.exp (-(az * torusSupDist z z')) := by positivity
    rw [of_apply, Real.norm_of_nonneg (blockNorm_nonneg (fun _ ↦ norm_nonneg _) _ _ _ _ _)]
    refine (Matrix.norm_le_iff hK).2 fun i j ↦ ?_
    rw [blockIndicator_apply]
    split_ifs with h
    · rw [← h.1, ← h.2]
      exact hG i j
    · rw [norm_zero]
      exact hK

/-- An entry of a matrix is at most `a e^{-γ d}` when its row norm weighted by `e^{γ d}` is at
most `a`. -/
theorem le_mul_exp_neg_of_weightedRowNorm_expWeight_le {Y : Type*} [Fintype Y]
    (d : Y → Y → ℝ) (B : Matrix Y Y ℝ) {γ a : ℝ}
    (h : (weightedRowNorm (expWeight γ d) B : ℝ) ≤ a) (z z' : Y) :
    B z z' ≤ a * Real.exp (-(γ * d z z')) := by
  have h1 := (NNReal.coe_le_coe.2 (mul_nnnorm_le_weightedRowNorm (w := expWeight γ d) (A := B)
    z z')).trans h
  rw [NNReal.coe_mul, coe_expWeight, coe_nnnorm] at h1
  have he := Real.exp_pos (γ * d z z')
  calc B z z' ≤ ‖B z z'‖ := Real.le_norm_self _
    _ ≤ a / Real.exp (γ * d z z') := by rw [le_div_iff₀ he]; linarith only [h1]
    _ = a * Real.exp (-(γ * d z z')) := by rw [Real.exp_neg, div_eq_mul_inv]

/-- **FBM1 (zero-blocked-holder) at depth from (zero-row-bounds)** (abstract converse of
`rows_le_tsum_of_zeroBlockedHolder`): if `N_γ(M) ≤ a` and `N_γ(δ M) ≤ a` on every family of short
pairs, then `|v(x)|_2 + D⁻¹ |U v(x') - v(x)|_2 ≤ 2a e^{-γ d(z, z')} ‖f‖_∞` for `v = M f`, `f`
supported over `Δ_{z'}`, `x` over `Δ_z`, `(x, x')` short (the one-pair family). -/
theorem zeroBlockedHolder_of_rows (β₁ : V → Fin 3 → ZMod R) (short : V → V → Prop)
    (D : V → V → ℝ) (hD : ∀ x x', 0 < D x x') (U : V → V → ℂ) (c : ℝ)
    (M₀ : Matrix (V × s) (V × s) ℂ) {γ a : ℝ}
    (h1 : (letI := piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := V) (n := V) (s := s) (s' := s);
      (weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R ↦ (torusSupDist z z' : ℝ))
        (of (blockNorm (fun x : V × s ↦ β₁ x.1) (fun x : V × s ↦ β₁ x.1) (c • M₀))) : ℝ)) ≤ a)
    (h2 : ∀ (Q : Type) [Fintype Q] (fst snd : Q → V), (∀ q, short (fst q) (snd q)) →
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := Q) (n := V) (s := s) (s' := s);
        (weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R ↦ (torusSupDist z z' : ℝ))
          (of (blockNorm (fun r : Q × s ↦ β₁ (fst r.1)) (fun x : V × s ↦ β₁ x.1)
            (c • (Matrix.holderQuotient (s := s) fst snd (fun q ↦ D (fst q) (snd q))
              (fun q ↦ U (fst q) (snd q)) * M₀)))) : ℝ)) ≤ a)
    (z' : Fin 3 → ZMod R) (f : V × s → ℂ) (hf : ∀ b, β₁ b.1 ≠ z' → f b = 0) (S : ℝ)
    (hS : ∀ v, ‖(toLp 2 fun σ ↦ f (v, σ) : EuclideanSpace ℂ s)‖ ≤ S) (x x' : V)
    (hxx' : short x x') :
    ‖(toLp 2 fun σ ↦ ((c • M₀) *ᵥ f) (x, σ) : EuclideanSpace ℂ s)‖ +
      ‖(toLp 2 fun σ ↦ U x x' * ((c • M₀) *ᵥ f) (x', σ) - ((c • M₀) *ᵥ f) (x, σ) :
        EuclideanSpace ℂ s)‖ / D x x' ≤
      2 * a * Real.exp (-(γ * torusSupDist (β₁ x) z')) * S := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x)
  have e1 := le_mul_exp_neg_of_weightedRowNorm_expWeight_le _ _ h1 (β₁ x) z'
  have e2 := le_mul_exp_neg_of_weightedRowNorm_expWeight_le _ _
    (h2 Unit (fun _ ↦ x) (fun _ ↦ x') fun _ ↦ hxx') (β₁ x) z'
  rw [of_apply] at e1 e2
  have t1 := (norm_mulVec_le_blockNorm_piEuclidean_mul (fun v ↦ β₁ v) (fun v ↦ β₁ v) (c • M₀)
    (β₁ x) z' f hf hS0 hS x rfl).trans (mul_le_mul_of_nonneg_right e1 hS0)
  have t2 := (norm_mulVec_le_blockNorm_piEuclidean_mul (fun _ : Unit ↦ β₁ x) (fun v ↦ β₁ v)
    (c • (Matrix.holderQuotient (s := s) (fun _ : Unit ↦ x) (fun _ ↦ x') (fun _ ↦ D x x')
      (fun _ ↦ U x x') * M₀)) (β₁ x) z' f hf hS0 hS () rfl).trans
    (mul_le_mul_of_nonneg_right e2 hS0)
  have hmv : (fun σ ↦ ((c • (Matrix.holderQuotient (s := s) (fun _ : Unit ↦ x) (fun _ ↦ x')
      (fun _ ↦ D x x') (fun _ ↦ U x x') * M₀)) *ᵥ f) ((), σ)) =
      fun σ ↦ (U x x' * ((c • M₀) *ᵥ f) (x', σ) - ((c • M₀) *ᵥ f) (x, σ)) / (D x x' : ℂ) := by
    funext σ
    rw [← Matrix.mul_smul, ← mulVec_mulVec, Matrix.holderQuotient_mulVec_apply]
    rfl
  rw [hmv, norm_toLp_div_ofReal _ (hD _ _)] at t2
  linarith only [t1, t2]

omit [DecidableEq V] in
/-- **FBM1 (level-zero-kernel) from the kernel row norm** (abstract converse of
`rows_le_tsum_of_levelZeroKernel`): `N_γ^ker(48 G) ≤ a` gives
`|48 G(x, x')|_2 ≤ a e^{-γ d(β x, β x')}`. -/
theorem levelZeroKernel_of_rows (β : V → Fin 3 → ZMod R) (G : Matrix (V × s) (V × s) ℂ)
    {γ a : ℝ}
    (h : (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
      letI := Matrix.normedAddCommGroup (m := V) (n := V) (α := Matrix s s ℂ);
      (weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R ↦ (torusSupDist z z' : ℝ))
        (of (blockNorm β β ((Matrix.comp V V s s ℂ).symm ((48 : ℂ) • G)))) : ℝ)) ≤ a)
    (x x' : V) :
    (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
      ‖(Matrix.comp V V s s ℂ).symm ((48 : ℂ) • G) x x'‖) ≤
      a * Real.exp (-(γ * torusSupDist (β x) (β x'))) := by
  let : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup
  let := Matrix.normedAddCommGroup (m := V) (n := V) (α := Matrix s s ℂ)
  have e := le_mul_exp_neg_of_weightedRowNorm_expWeight_le _ _ h (β x) (β x')
  rw [of_apply] at e
  refine le_trans ?_ e
  have h1 := Matrix.norm_entry_le_entrywise_sup_norm
    (blockIndicator β β ((Matrix.comp V V s s ℂ).symm ((48 : ℂ) • G)) (β x) (β x')) (i := x)
    (j := x')
  rw [blockIndicator_apply, ite_eq_left ⟨rfl, rfl⟩] at h1
  exact h1

end Abstract

/-! ### FBM1's pointwise constants at the zero-field operators -/

section Printed

variable (ρ : ℝ)

/-- **FBM1's zero-blocked Hölder constant** (QED3.tex 31a47c5 `prop:zero-blocked-inverse`
l.6942–6957, its display eq:zero-blocked-holder l.6951–6954, at every depth `k ≥ 1`): at the
zero-field blocked operators `F_y(0)` of `IsZeroRowConstant` (FBM1's data, the unitary characters
of l.6427–6430, the blocks translated by `t`, `y ∈ ℝ` and `y = ∞`, `0 ≤ μ ≤ 1`, mesh
`ℓ₁⁻¹ = L^{-k}`), `F_y(0)` is invertible, and for `f` supported over one unit block `Δ_{z'}` and
the physical `v = L^{-k} F_y(0)⁻¹ f`, every chamber point `x` over `Δ_z` and every `x̃` with
`d_X(x, x̃) ≤ 1` (`d_X = max(|c - c̃|_∞, L^{-k})`, l.6781: sup distance at most `L^k` in lattice
units; FBM1's `0 < d_X ≤ 1`, l.6950, intracluster pairs included),
`|v(x)|_2 + d_X^{-α} |U v(x̃) - v(x)|_2 ≤ C_5 e^{-γ_5' d(z, z')} ‖f‖_∞`, with the seam transport
`U` of the pair (the transport of FBM1's `χ`-quasi-periodic functions, as in the Hölder quotient
of `IsZeroRowConstant`; `|v(x) - v(x̃)|` on the covering lattice) and `d` the sup distance of the
blocks. "The constants are uniform in `k, R`, the character, `μ`, and `y`" (l.6955–6956): one
`(γ_5', C_5)` for all of them. The `2 → 2` conjunct `‖F_y(0)⁻¹‖ ≤ L C_I` of the proposition is
not part of this predicate (eq:zero-row-bounds does not use it). Witness:
`exists_isZeroBlockedHolderConstant`. -/
def IsZeroBlockedHolderConstant (L : ℕ) [NeZero L] (αh γ₅ C₅ : ℝ) (t : ℕ → ℕ) : Prop :=
  ∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
    ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
    let β₁ : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
      fun v ↦ torusCoarse (L ^ k₀) (L * N')
        (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))
    let F : (Bool × Bool → ℂ) → Matrix
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun c ↦ blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
        (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (fun b ↦ (Circle.exp (CubicalCochain.seam (n := fun _ ↦ L ^ k₀ * (L * N')) α
          ⟨b.site + fun _ ↦ (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))),
            b.dirs⟩) : ℂ))
        (1 ⊗ₖ fromBlocks 0 1 1 0)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ 1 * blockAverageUnits β₁ 1)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ 1 *
          blockMeanUnits (fun z : Fin 3 → ZMod (L * N') ↦
            torusCoarse L N' (z + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1 *
          blockAverageUnits β₁ 1) c
    let P : (Bool × Bool → ℂ) → Prop := fun c ↦ IsUnit (F c) ∧
      ∀ (z' : Fin 3 → ZMod (L * N'))
        (f : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) → ℂ),
        (∀ b, β₁ b.1 ≠ z' → f b = 0) → ∀ S : ℝ,
        (∀ v, ‖(toLp 2 fun σ ↦ f (v, σ) : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2))‖ ≤ S) →
        ∀ x x' : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3),
        ZMod.torusSupDist x.1 x'.1 ≤ L ^ k₀ →
        ‖(toLp 2 fun σ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ • (F c)⁻¹) *ᵥ f) (x, σ) :
            EuclideanSpace ℂ (Fin 2 ⊕ Fin 2))‖ +
          ‖(toLp 2 fun σ ↦ (Circle.exp (∑ μ, α (Set.powersetCard.ofSingleton μ) *
              (((((x.1 μ + (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))).val :
                ℤ) + (x'.1 μ - x.1 μ).valMinAbs) / ((L ^ k₀ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ) *
              ((((L ^ k₀ : ℕ) : ℝ)⁻¹ • (F c)⁻¹) *ᵥ f) (x', σ) -
              ((((L ^ k₀ : ℕ) : ℝ)⁻¹ • (F c)⁻¹) *ᵥ f) (x, σ) :
              EuclideanSpace ℂ (Fin 2 ⊕ Fin 2))‖ /
            (max (ZMod.torusSupDist x.1 x'.1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh ≤
          C₅ * Real.exp (-(γ₅ * ZMod.torusSupDist (β₁ x) z')) * S
    (∀ y : ℝ, P (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)) ∧
      P fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ)

/-- **FBM1's level-zero kernel constant** (QED3.tex 31a47c5 eq:level-zero-kernel l.7078–7081):
at the level-zero zero-field operators `F_y(0) = D_0 + μ + b_L Π_L + i γ₅ y` of
`IsZeroRowConstant` (every unitary character, the blocks translated by `t`, `y ∈ ℝ`, `μ ≥ 0`),
`F_y(0)` is invertible and its kernel with respect to the chamber measure (`48 F_y(0)⁻¹` at
`a = 1`, l.6433–6437, l.6450–6452) has component blocks
`|F_y(0)⁻¹(x, x')|_2 ≤ C_00 (1 + |y|)⁻¹ e^{-a_z d(c, c')}`, `c, c'` the photon sites of `x, x'`
and `d` the sup distance. Witness: `exists_isLevelZeroKernelConstant`. -/
def IsLevelZeroKernelConstant (L : ℕ) [NeZero L] (az C₀₀ : ℝ) (t : ℕ → ℕ) : Prop :=
  ∀ (N' : ℕ) [NeZero N'] (m : ℝ), 0 ≤ m → ∀ (y : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ),
    let β : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
      fun v ↦ torusCoarse (L ^ 0) (L * N')
        (v.1 + fun _ ↦ (((t 0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))))
    let F : Matrix
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (fun b ↦ (Circle.exp (CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) α
            ⟨b.site + fun _ ↦ (((t 0 + L ^ 0 * t 1 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))),
              b.dirs⟩) : ℂ)) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v ↦ torusCoarse L N' (β v + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1 +
        ((y : ℂ) * I) • (1 ⊗ₖ fromBlocks 0 1 1 0)
    IsUnit F ∧ ∀ x x' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3),
      (letI : NormedAddCommGroup (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
          Matrix.instL2OpNormedAddCommGroup;
        ‖(Matrix.comp _ _ (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).symm ((48 : ℂ) • F⁻¹) x x'‖) ≤
        C₀₀ * (1 + |y|)⁻¹ * Real.exp (-(az * ZMod.torusSupDist x.1 x'.1))

/-- **A block of the unit lattice at level zero has `48` chamber points**: the translated
identification `torusCoarse (L^0) (L N') (· + u)` is injective on the sites
(`ZMod.torusSupDist_torusCoarse_of_eq_one`), and a site carries `|SignedPerm (Fin 3)| = 48`
chamber points. -/
theorem card_filter_torusCoarse_pow_zero_le {L N' : ℕ} [NeZero L] [NeZero N']
    (u : Fin 3 → ZMod (L ^ 0 * (L * N'))) (z' : Fin 3 → ZMod (L * N')) :
    (univ.filter fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
      torusCoarse (L ^ 0) (L * N') (v.1 + u) = z').card ≤ 48 := by
  set F := univ.filter fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
    torusCoarse (L ^ 0) (L * N') (v.1 + u) = z' with hF
  rcases F.eq_empty_or_nonempty with h | ⟨v₀, hv₀⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  have hsub : F ⊆ (univ : Finset (SignedPerm (Fin 3))).image fun g ↦ (v₀.1, g) := by
    intro v hv
    rw [mem_image]
    refine ⟨v.2, mem_univ _, ?_⟩
    have h1 := (mem_filter.1 hv).2
    have h0 := (mem_filter.1 hv₀).2
    have hd : torusSupDist (v.1 + u) (v₀.1 + u) = 0 := by
      rw [← torusSupDist_torusCoarse_of_eq_one (pow_zero L), h1, h0, torusSupDist_self]
    rw [torusSupDist_add_right] at hd
    exact Prod.ext (eq_of_torusSupDist_eq_zero hd).symm rfl
  calc F.card ≤ _ := card_le_card hsub
    _ ≤ (univ : Finset (SignedPerm (Fin 3))).card := card_image_le
    _ = 48 := by rw [card_univ, ← Nat.card_eq_fintype_card, SignedPerm.card, Nat.card_fin]; rfl

/-- **FBM1's printed zero-row constant** (QED3.tex 31a47c5 l.7150–7157: "Enlarge `C_5, C_00` to
at least one, and choose `γ = ½ min(γ_5', a_z)`, `a' = max(C_5, C_00) ∑_{n ∈ ℤ³} e^{-γ|n|_∞}`.
The preceding estimates imply" eq:zero-row-bounds): if `(γ_5', C_5)` satisfy eq:zero-blocked-holder
(`IsZeroBlockedHolderConstant`) and `(a_z, C_00)` satisfy eq:level-zero-kernel
(`IsLevelZeroKernelConstant`) at the blocks translated by `t`, with `C_5, C_00 ≥ 1`, then the
printed `γ` and `a'` are a zero-row constant (`IsZeroRowConstant`: both bounds at every depth,
`N_γ^ker` at level zero, every character). Proof: `rows_le_tsum_of_zeroBlockedHolder` at depth,
`rows_le_tsum_of_levelZeroKernel` at level zero (blocks of `48` chamber points,
`card_filter_torusCoarse_pow_zero_le`, and `d(z, z') = d(c, c')` there,
`ZMod.torusSupDist_torusCoarse_of_eq_one`). -/
theorem IsZeroRowConstant.of_printed {L : ℕ} [NeZero L] {αh γ₅ C₅ az C₀₀ : ℝ} {t : ℕ → ℕ}
    (hγ₅ : 0 < γ₅) (haz : 0 < az) (hC₅ : 1 ≤ C₅) (hC₀₀ : 1 ≤ C₀₀)
    (h₅ : IsZeroBlockedHolderConstant ρ L αh γ₅ C₅ t)
    (h₀₀ : IsLevelZeroKernelConstant ρ L az C₀₀ t) :
    IsZeroRowConstant ρ L αh (min γ₅ az / 2)
      (max C₅ C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖))) t := by
  have hγ : 0 < min γ₅ az / 2 := by positivity
  have hT : 0 ≤ ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖)) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hmax₅ : C₅ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖)) ≤
      max C₅ C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hT
  have hmax₀ : C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖)) ≤
      max C₅ C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hT
  have h2γ₅ : 2 * (min γ₅ az / 2) ≤ γ₅ := by linarith only [min_le_left γ₅ az]
  have h2az : 2 * (min γ₅ az / 2) ≤ az := by linarith only [min_le_right γ₅ az]
  refine ⟨fun N' _ m hm0 y α ↦ ?_, fun N' k₀ _ hk₀ m hm0 hm1 α ↦ ?_⟩
  · obtain ⟨hU, hK⟩ := h₀₀ N' m hm0 y α
    have hy : 0 ≤ (1 + |y|)⁻¹ := by positivity
    have hiso : ∀ x x' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3),
        torusSupDist (torusCoarse (L ^ 0) (L * N')
            (x.1 + fun _ ↦ (((t 0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))))
          (torusCoarse (L ^ 0) (L * N')
            (x'.1 + fun _ ↦ (((t 0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))))) =
          torusSupDist x.1 x'.1 := fun x x' ↦ by
      rw [torusSupDist_torusCoarse_of_eq_one (pow_zero L), torusSupDist_add_right]
    have hrows := rows_le_tsum_of_levelZeroKernel (s := Fin 2 ⊕ Fin 2)
      (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
        torusCoarse (L ^ 0) (L * N') (v.1 + fun _ ↦ (((t 0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))))
      (fun z' ↦ card_filter_torusCoarse_pow_zero_le _ z') _ hγ h2az
      (mul_nonneg (by linarith only [hC₀₀]) hy) fun x x' ↦ (hK x x').trans_eq (by rw [hiso])
    have hfin : C₀₀ * (1 + |y|)⁻¹ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖)) ≤
        (max C₅ C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖))) * (1 + |y|)⁻¹ :=
      le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hmax₀ hy)
    exact ⟨hU, hrows.1.trans hfin, hrows.2.trans hfin⟩
  · obtain ⟨hy, hinf⟩ := h₅ N' k₀ hk₀ m hm0 hm1 α
    have hℓ : (0 : ℝ) < ((L ^ k₀ : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne L)))
    have hD : ∀ x x' : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3),
        0 < (max (ZMod.torusSupDist x.1 x'.1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh := fun x x' ↦
      Real.rpow_pos_of_pos (div_pos (one_pos.trans_le (le_max_right _ _)) hℓ) _
    have hrefl : ∀ x : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3),
        ZMod.torusSupDist x.1 x.1 ≤ L ^ k₀ := fun x ↦ by
      rw [torusSupDist_self]
      exact Nat.zero_le _
    have hC5 : 0 ≤ C₅ := by linarith only [hC₅]
    have key := fun (M₀ : Matrix (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) ℂ) ↦ rows_le_tsum_of_zeroBlockedHolder (s := Fin 2 ⊕ Fin 2)
      (V := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
      (R := L * N') (fun v ↦ torusCoarse (L ^ k₀) (L * N')
        (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))))
      (fun x x' ↦ ZMod.torusSupDist x.1 x'.1 ≤ L ^ k₀) hrefl
      (fun x x' ↦ (max (ZMod.torusSupDist x.1 x'.1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh) hD
      (fun x x' ↦ (Circle.exp (∑ μ, α (Set.powersetCard.ofSingleton μ) *
        (((((x.1 μ + (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))).val :
          ℤ) + (x'.1 μ - x.1 μ).valMinAbs) / ((L ^ k₀ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ))
      ((L ^ k₀ : ℕ) : ℝ)⁻¹ M₀ hγ h2γ₅ hC5
    refine ⟨fun y ↦ ⟨(hy y).1, ?_⟩, hinf.1, ?_⟩
    · have hr := key _ (hy y).2
      exact ⟨hr.1.trans hmax₅, fun Q _ fst snd hs ↦ (hr.2 Q fst snd hs).trans hmax₅⟩
    · have hr := key _ hinf.2
      exact ⟨hr.1.trans hmax₅, fun Q _ fst snd hs ↦ (hr.2 Q fst snd hs).trans hmax₅⟩

/-- **FBM1's pointwise zero-field constants exist** (QED3.tex 31a47c5 eq:zero-blocked-holder
l.6951–6954 of `prop:zero-blocked-inverse`, and eq:level-zero-kernel l.7078–7081, at every
unitary character and every translate `t` of the blocks): for `0 < ρ`, `1 < L` and a Hölder
exponent `0 < αh < 1` there are `γ_5' > 0`, `C_5 ≥ 1`, `a_z > 0` and `C_00 ≥ 1`, depending only
on `ρ`, `L` and `αh`, with `IsZeroBlockedHolderConstant ρ L αh γ_5' C_5 t` and
`IsLevelZeroKernelConstant ρ L a_z C_00 t` for every `t`. Proof: from the carrier's row bounds
(`exists_isZeroRowConstant`, the periodic-moduli argument) by reading off one block
(`zeroBlockedHolder_of_rows`, `levelZeroKernel_of_rows`), with `C_5 = 2 max(a₀, 1)`,
`C_00 = max(a₀, 1)` and `γ_5' = a_z = γ₀`. -/
theorem exists_isZeroBlockedHolderConstant_isLevelZeroKernelConstant (hρ : 0 < ρ) (L : ℕ)
    [NeZero L] (hL1 : 1 < L) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γ₅ > 0, ∃ C₅ ≥ 1, ∃ az > 0, ∃ C₀₀ ≥ 1, ∀ t : ℕ → ℕ,
      IsZeroBlockedHolderConstant ρ L αh γ₅ C₅ t ∧ IsLevelZeroKernelConstant ρ L az C₀₀ t := by
  obtain ⟨γ₀, hγ₀, a₀, -, h⟩ := exists_isZeroRowConstant ρ hρ L hL1 hαh0 hαh1
  refine ⟨γ₀, hγ₀, 2 * max a₀ 1, by linarith only [le_max_right a₀ 1], γ₀, hγ₀, max a₀ 1,
    le_max_right _ _, fun t ↦ ⟨fun N' k₀ _ hk₀ m hm0 hm1 α ↦ ?_, fun N' _ m hm0 y α ↦ ?_⟩⟩
  · obtain ⟨hy, hinf⟩ := (h γ₀ le_rfl _ (le_max_left _ _) t).2 N' k₀ hk₀ m hm0 hm1 α
    have hℓ : (0 : ℝ) < ((L ^ k₀ : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne L)))
    have hD : ∀ x x' : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3),
        0 < (max (ZMod.torusSupDist x.1 x'.1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh := fun x x' ↦
      Real.rpow_pos_of_pos (div_pos (one_pos.trans_le (le_max_right _ _)) hℓ) _
    have key := fun (M₀ : Matrix (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) ℂ) ↦ zeroBlockedHolder_of_rows (s := Fin 2 ⊕ Fin 2)
      (V := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) (γ := γ₀) (a := max a₀ 1)
      (R := L * N') (fun v ↦ torusCoarse (L ^ k₀) (L * N')
        (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))))
      (fun x x' ↦ ZMod.torusSupDist x.1 x'.1 ≤ L ^ k₀)
      (fun x x' ↦ (max (ZMod.torusSupDist x.1 x'.1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh) hD
      (fun x x' ↦ (Circle.exp (∑ μ, α (Set.powersetCard.ofSingleton μ) *
        (((((x.1 μ + (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))).val :
          ℤ) + (x'.1 μ - x.1 μ).valMinAbs) / ((L ^ k₀ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ))
      ((L ^ k₀ : ℕ) : ℝ)⁻¹ M₀
    refine ⟨fun y ↦ ⟨(hy y).1, ?_⟩, hinf.1, ?_⟩
    · intro z' f hf S hS x x' hxx'
      refine (key _ (hy y).2.1 (hy y).2.2 z' f hf S hS x x' hxx').trans_eq ?_
      ring
    · intro z' f hf S hS x x' hxx'
      refine (key _ hinf.2.1 hinf.2.2 z' f hf S hS x x' hxx').trans_eq ?_
      ring
  · obtain ⟨hU, -, hK⟩ := (h γ₀ le_rfl _ (le_max_left _ _) t).1 N' m hm0 y α
    refine ⟨hU, fun x x' ↦ (levelZeroKernel_of_rows (s := Fin 2 ⊕ Fin 2)
      (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
        torusCoarse (L ^ 0) (L * N') (v.1 + fun _ ↦ (((t 0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))))
      _ hK x x').trans_eq ?_⟩
    rw [torusSupDist_torusCoarse_of_eq_one (pow_zero L), torusSupDist_add_right]

/-- **FBM1's printed zero-row constant, at constants satisfying FBM1's displays** (QED3.tex
31a47c5 l.7146–7161): there are `γ_5', C_5 ≥ 1` satisfying eq:zero-blocked-holder and
`a_z, C_00 ≥ 1` satisfying eq:level-zero-kernel (`exists_isZeroBlockedHolderConstant_…`) such
that, at every translate `t`, FBM1's `γ = ½ min(γ_5', a_z)` and
`a' = max(C_5, C_00) ∑_{n ∈ ℤ³} e^{-γ |n|_∞}` satisfy eq:zero-row-bounds
(`IsZeroRowConstant.of_printed`). -/
theorem exists_printed_isZeroRowConstant (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL1 : 1 < L) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γ₅ > 0, ∃ C₅ ≥ 1, ∃ az > 0, ∃ C₀₀ ≥ 1, ∀ t : ℕ → ℕ,
      IsZeroBlockedHolderConstant ρ L αh γ₅ C₅ t ∧ IsLevelZeroKernelConstant ρ L az C₀₀ t ∧
      IsZeroRowConstant ρ L αh (min γ₅ az / 2)
        (max C₅ C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖))) t := by
  obtain ⟨γ₅, hγ₅, C₅, hC₅, az, haz, C₀₀, hC₀₀, h⟩ :=
    exists_isZeroBlockedHolderConstant_isLevelZeroKernelConstant ρ hρ L hL1 hαh0 hαh1
  exact ⟨γ₅, hγ₅, C₅, hC₅, az, haz, C₀₀, hC₀₀, fun t ↦ ⟨(h t).1, (h t).2,
    IsZeroRowConstant.of_printed ρ hγ₅ haz hC₅ hC₀₀ (h t).1 (h t).2⟩⟩

/-- **A smaller rate and a larger constant satisfy eq:zero-blocked-holder** (FBM1 enlarges `C_5`,
QED3.tex 31a47c5 l.7150): `γ_5'' ≤ γ_5'` and `0 ≤ C_5 ≤ C_5''`. -/
theorem IsZeroBlockedHolderConstant.mono {L : ℕ} [NeZero L] {αh γ₅ γ₅' C₅ C₅' : ℝ}
    {t : ℕ → ℕ} (h : IsZeroBlockedHolderConstant ρ L αh γ₅ C₅ t) (hγ : γ₅' ≤ γ₅)
    (hC0 : 0 ≤ C₅) (hC : C₅ ≤ C₅') : IsZeroBlockedHolderConstant ρ L αh γ₅' C₅' t := by
  have key : ∀ d S : ℝ, 0 ≤ d → 0 ≤ S →
      C₅ * Real.exp (-(γ₅ * d)) * S ≤ C₅' * Real.exp (-(γ₅' * d)) * S := fun d S hd hS ↦
    mul_le_mul_of_nonneg_right (mul_le_mul hC (Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right hγ hd))) (Real.exp_pos _).le (hC0.trans hC)) hS
  intro N' k₀ _ hk₀ m hm0 hm1 α
  obtain ⟨hy, hinf⟩ := h N' k₀ hk₀ m hm0 hm1 α
  refine ⟨fun y ↦ ⟨(hy y).1, fun z' f hf S hS x x' hxx' ↦ ?_⟩, hinf.1,
    fun z' f hf S hS x x' hxx' ↦ ?_⟩
  · exact ((hy y).2 z' f hf S hS x x' hxx').trans
      (key _ _ (Nat.cast_nonneg _) ((norm_nonneg _).trans (hS x)))
  · exact (hinf.2 z' f hf S hS x x' hxx').trans
      (key _ _ (Nat.cast_nonneg _) ((norm_nonneg _).trans (hS x)))

/-- **A smaller rate and a larger constant satisfy eq:level-zero-kernel** (FBM1 enlarges `C_00`,
QED3.tex 31a47c5 l.7150): `a_z'' ≤ a_z` and `0 ≤ C_00 ≤ C_00''`. -/
theorem IsLevelZeroKernelConstant.mono {L : ℕ} [NeZero L] {az az' C₀₀ C₀₀' : ℝ} {t : ℕ → ℕ}
    (h : IsLevelZeroKernelConstant ρ L az C₀₀ t) (haz : az' ≤ az) (hC0 : 0 ≤ C₀₀)
    (hC : C₀₀ ≤ C₀₀') : IsLevelZeroKernelConstant ρ L az' C₀₀' t := by
  intro N' _ m hm0 y α
  obtain ⟨hU, hK⟩ := h N' m hm0 y α
  have hy : 0 ≤ (1 + |y|)⁻¹ := by positivity
  refine ⟨hU, fun x x' ↦ (hK x x').trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_right hC hy) (Real.exp_le_exp.2
    (neg_le_neg (mul_le_mul_of_nonneg_right haz (Nat.cast_nonneg _)))) (Real.exp_pos _).le
    (mul_nonneg (hC0.trans hC) hy)

/-- **FBM1's printed zero-row constant above a given rate and constant** (QED3.tex 31a47c5
l.7146–7161): for `γ_d > 0` and any `a₀` there are `γ_5' > 0, C_5 ≥ 1` satisfying
eq:zero-blocked-holder and `a_z > 0, C_00 ≥ 1` satisfying eq:level-zero-kernel at every translate
`t` such that FBM1's printed `γ = ½ min(γ_5', a_z)` is at most `γ_d`, the printed
`a' = max(C_5, C_00) ∑_{n ∈ ℤ³} e^{-γ|n|_∞}` is at least `a₀`, and `(γ, a')` satisfy
eq:zero-row-bounds. Proof: `exists_isZeroBlockedHolderConstant_isLevelZeroKernelConstant`, the
rate `min(γ_5', 2 γ_d)` and the constant `max(C_5, a₀ / ∑_n e^{-γ|n|_∞})` (the sum is at least
`1`; `IsZeroBlockedHolderConstant.mono`, FBM1's "enlarge `C_5`"), `IsZeroRowConstant.of_printed`. -/
theorem exists_printed_isZeroRowConstant_le (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL1 : 1 < L)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {γd a₀ : ℝ} (hγd : 0 < γd) :
    ∃ γ₅ > 0, ∃ C₅ ≥ 1, ∃ az > 0, ∃ C₀₀ ≥ 1, min γ₅ az / 2 ≤ γd ∧
      a₀ ≤ max C₅ C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖)) ∧ ∀ t : ℕ → ℕ,
      IsZeroBlockedHolderConstant ρ L αh γ₅ C₅ t ∧ IsLevelZeroKernelConstant ρ L az C₀₀ t ∧
      IsZeroRowConstant ρ L αh (min γ₅ az / 2)
        (max C₅ C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(min γ₅ az / 2 * ‖n‖))) t := by
  obtain ⟨γ₅, hγ₅, C₅, hC₅, az, haz, C₀₀, hC₀₀, h⟩ :=
    exists_isZeroBlockedHolderConstant_isLevelZeroKernelConstant ρ hρ L hL1 hαh0 hαh1
  have hγ' : 0 < min γ₅ (2 * γd) := lt_min hγ₅ (by linarith only [hγd])
  have hγp : 0 < min (min γ₅ (2 * γd)) az / 2 := half_pos (lt_min hγ' haz)
  have hT : 1 ≤ ∑' n : Fin 3 → ℤ, Real.exp (-(min (min γ₅ (2 * γd)) az / 2 * ‖n‖)) := by
    have h0 := (summable_exp_neg_mul_norm_int (ι := Fin 3) hγp).le_tsum 0
      (fun n _ ↦ (Real.exp_pos _).le)
    simpa using h0
  have hT0 : 0 < ∑' n : Fin 3 → ℤ, Real.exp (-(min (min γ₅ (2 * γd)) az / 2 * ‖n‖)) :=
    one_pos.trans_le hT
  have hC₅' : 1 ≤ max C₅ (a₀ / ∑' n : Fin 3 → ℤ,
      Real.exp (-(min (min γ₅ (2 * γd)) az / 2 * ‖n‖))) := hC₅.trans (le_max_left _ _)
  refine ⟨min γ₅ (2 * γd), hγ', _, hC₅', az, haz, C₀₀, hC₀₀, ?_, ?_, fun t ↦ ?_⟩
  · have := min_le_right γ₅ (2 * γd)
    have := min_le_left (min γ₅ (2 * γd)) az
    linarith
  · calc a₀ = a₀ / (∑' n : Fin 3 → ℤ, Real.exp (-(min (min γ₅ (2 * γd)) az / 2 * ‖n‖))) *
          ∑' n : Fin 3 → ℤ, Real.exp (-(min (min γ₅ (2 * γd)) az / 2 * ‖n‖)) :=
          (div_mul_cancel₀ _ hT0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hT0.le
  · have h₅ : IsZeroBlockedHolderConstant ρ L αh (min γ₅ (2 * γd)) (max C₅ (a₀ / ∑' n : Fin 3 → ℤ,
        Real.exp (-(min (min γ₅ (2 * γd)) az / 2 * ‖n‖)))) t :=
      (h t).1.mono ρ (min_le_left _ _) (zero_le_one.trans hC₅) (le_max_left _ _)
    exact ⟨h₅, (h t).2, IsZeroRowConstant.of_printed ρ hγ' haz hC₅' hC₀₀ h₅ (h t).2⟩

end Printed

end AffineSignedPerm
