/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HeatHessianKernel

/-!
# Uniform bounds for the heat Hessian kernel and the proper-time kernel

Bounds on the heat Hessian kernel `hessHeat F σ` of a local family that are uniform in the proper
time `σ`, from the diagonal dominance of the operator at `B = 0`, without spectral theory.

* **Scalar shift** (`LinkFamily.addScalar`, `pointedTrace_eq_sum_addScalar`,
  `hessN_eq_sum_addScalar`, `hessHeat_eq_exp_mul_addScalar`): with the scalar monomial `-λ`
  added, `hessHeat F σ = e^{-σλ} hessHeat (F - λ) σ`.
* **Sharp bound of the pointed Hessian kernel** (`wordWeight`, `pathSum`, `l1_pathSum_le`,
  `hessN_eq_sum_pathSum`, `norm_hessN_le_zeroNorm`): writing `hessN` as a sum of weighted path
  sums, the unweighted letters combine into the operator at `B = 0`, so
  `‖hessN F N b b'‖ ≤ n N² (A² + Aμ + A) μ^{N-2}`, `μ = zeroNorm F` the `ℓ¹` norm of that operator
  (`zeroKernel`), not the sum of the norms of the monomials.
* **Weighted and σ-uniform bounds** (`norm_tsum_heat_le_sq`, `LinkFamily.norm_hessN_le_weighted`,
  `LinkFamily.exists_norm_hessHeat_le_weighted`, `LinkFamily.exists_norm_hessHeat_le_uniform`):
  `‖hessHeat F σ b b'‖ ≤ C σ (1 + 2σ) e^{(μ e^{2δR} - λ)σ} e^{-δ(|x_b|₁ + |x_{b'}|₁)}`; under
  diagonal dominance `zeroNorm (F - λ) ≤ λ`, `‖hessHeat F σ b b'‖ ≤ C σ (1 + 2σ)` for all `σ ≥ 0`.
* **The proper-time kernel** `K_m = -∫_0^∞ σ⁻¹ e^{-mσ} Re hessHeat F σ dσ`
  (`LinkFamily.properTimeKernel`): exponential decay (`LinkFamily.exists_abs_properTimeKernel_le`),
  the σ-integral moves inside the coefficient along the constant curvature field
  (`LinkFamily.integral_cfCoeffD_hessHeat`), and for covariant families `K_m` annihilates the
  gradients of quadratic growth (`LinkFamily.IsCovariant.tsum_properTimeKernel_mul_linkGrad`).
-/

@[expose] public section

open Complex Finset MagneticKernel
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

/-! ### The scalar shift -/

/-- **The family with an added scalar monomial** `z • 1` (displacement `0`, chain `0`). -/
noncomputable def addScalar (z : ℂ) : LinkFamily (Option K) ι n where
  v o := o.elim 0 F.v
  M o := o.elim (z • 1) F.M
  γ o := o.elim 0 F.γ

omit [Fintype ι] [DecidableEq ι] in
theorem siteOp_addScalar (z : ℂ) (B : LatticeLink (ι → ℤ) ι → ℝ) (c : (ι → ℤ) → n → ℂ) :
    (F.addScalar z).siteOp B c = z • c + F.siteOp B c := by
  funext y
  simp [siteOp, addScalar, Fintype.sum_option, chainPair, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The operator of a family at `B` as a linear map. -/
noncomputable def siteOpL (B : LatticeLink (ι → ℤ) ι → ℝ) :
    Module.End ℂ ((ι → ℤ) → n → ℂ) where
  toFun := F.siteOp B
  map_add' c c' := by
    funext y
    simp [siteOp, Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' z c := by
    funext y
    simp [siteOp, Matrix.mulVec_smul, Finset.smul_sum, smul_comm z]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem siteOpL_apply (B : LatticeLink (ι → ℤ) ι → ℝ) (c : (ι → ℤ) → n → ℂ) :
    F.siteOpL B c = F.siteOp B c := rfl

omit [DecidableEq ι] in
theorem pointedTrace_eq_siteOpL_pow (B : LatticeLink (ι → ℤ) ι → ℝ) (N : ℕ) :
    F.pointedTrace B N =
      ∑ j, ((F.siteOpL B ^ N) (fun y ↦ if y = 0 then Pi.single j 1 else 0)) 0 j := by
  rw [← sum_siteOp_iterate_apply_single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Module.End.pow_apply]
  rfl

omit [DecidableEq ι] in
/-- **The scalar shift of the pointed traces**:
`tr (H_B^N)(0,0) = ∑_k C(N,k) λ^{N-k} tr ((H_B - λ)^k)(0,0)`. -/
theorem pointedTrace_eq_sum_addScalar (z : ℂ) (B : LatticeLink (ι → ℤ) ι → ℝ) (N : ℕ) :
    F.pointedTrace B N = ∑ k ∈ range (N + 1),
      (N.choose k : ℂ) * z ^ (N - k) * (F.addScalar (-z)).pointedTrace B k := by
  set T := (F.addScalar (-z)).siteOpL B
  have hT : F.siteOpL B = T + z • 1 := by
    refine LinearMap.ext fun c ↦ ?_
    change F.siteOp B c = (F.addScalar (-z)).siteOp B c + z • c
    rw [siteOp_addScalar, neg_smul]
    abel
  have hc : Commute T (z • 1) := (Commute.one_right _).smul_right z
  have key (k : ℕ) (v : (ι → ℤ) → n → ℂ) :
      (T ^ k * (z • (1 : Module.End ℂ ((ι → ℤ) → n → ℂ))) ^ (N - k) *
        ((N.choose k : ℕ) : Module.End ℂ ((ι → ℤ) → n → ℂ))) v =
      ((N.choose k : ℂ) * z ^ (N - k)) • (T ^ k) v := by
    rw [smul_pow, one_pow, Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, map_nsmul, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_comm (z ^ (N - k))]
  rw [pointedTrace_eq_siteOpL_pow, hT, hc.add_pow]
  simp_rw [LinearMap.sum_apply, Finset.sum_apply, key, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pointedTrace_eq_siteOpL_pow, Finset.mul_sum]

theorem differentiableAt_pointedTrace_single (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) (t' t₀ : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ F.pointedTrace (Pi.single b t + Pi.single b' t') N) t₀ := by
  simp_rw [pointedTrace_single_add_single]
  refine DifferentiableAt.fun_sum fun w _ ↦ ?_
  split_ifs
  · have h1 : HasDerivAt (fun t : ℝ ↦ F.wordChain 0 w b * t + F.wordChain 0 w b' * t')
        (F.wordChain 0 w b) t₀ := by
      simpa using ((hasDerivAt_id t₀).const_mul (F.wordChain 0 w b)).add_const
        (F.wordChain 0 w b' * t')
    exact ((h1.ofReal_comp.const_mul I).cexp.mul_const _).differentiableAt
  · exact differentiableAt_const _

/-- **Linear relations between pointed traces pass to the pointed Hessian kernels.** -/
theorem hessN_eq_sum_of_pointedTrace {K' : Type*} [Fintype K'] (G : LinkFamily K' ι n) (N : ℕ)
    (s : Finset ℕ) (c : ℕ → ℂ)
    (h : ∀ B, F.pointedTrace B N = ∑ k ∈ s, c k * G.pointedTrace B k)
    (b b' : LatticeLink (ι → ℤ) ι) :
    F.hessN N b b' = ∑ k ∈ s, c k * G.hessN k b b' := by
  have e (t' : ℝ) : deriv (fun t : ℝ ↦ F.pointedTrace (Pi.single b t + Pi.single b' t') N) 0 =
      ∑ k ∈ s, c k * deriv (fun t : ℝ ↦ G.pointedTrace (Pi.single b t + Pi.single b' t') k) 0 := by
    simp_rw [h]
    rw [deriv_fun_sum fun k _ ↦ (G.differentiableAt_pointedTrace_single k b b' t' 0).const_mul
      (c k)]
    exact Finset.sum_congr rfl fun k _ ↦
      deriv_const_mul _ (G.differentiableAt_pointedTrace_single k b b' t' 0)
  have h1 := F.hasDerivAt_deriv_pointedTrace N b b'
  have h2 : HasDerivAt (fun t' : ℝ ↦ ∑ k ∈ s, c k *
      deriv (fun t : ℝ ↦ G.pointedTrace (Pi.single b t + Pi.single b' t') k) 0)
      (∑ k ∈ s, c k * G.hessN k b b') 0 :=
    HasDerivAt.fun_sum fun k _ ↦ (G.hasDerivAt_deriv_pointedTrace k b b').const_mul (c k)
  rw [show (fun t' : ℝ ↦ deriv (fun t : ℝ ↦
      F.pointedTrace (Pi.single b t + Pi.single b' t') N) 0) = _ from funext e] at h1
  exact h1.unique h2

/-- **The scalar shift of the pointed Hessian kernels**:
`hessN F N = ∑_k C(N,k) z^{N-k} hessN (F + (-z)) k`. -/
theorem hessN_eq_sum_addScalar (z : ℂ) (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) :
    F.hessN N b b' = ∑ k ∈ range (N + 1),
      (N.choose k : ℂ) * z ^ (N - k) * (F.addScalar (-z)).hessN k b b' :=
  F.hessN_eq_sum_of_pointedTrace (F.addScalar (-z)) N _ _
    (fun B ↦ F.pointedTrace_eq_sum_addScalar z B N) b b'

/-! ### Weighted path sums -/

/-- **The weight of a word** for the weight families `Q j : (ι → ℤ) → K → ℂ` from the site `y`:
`∏_j Q_j(y_j, w_j)`, `y_j = y - v_{w_0} - ⋯ - v_{w_{j-1}}`. -/
noncomputable def wordWeight : (y : ι → ℤ) → {N : ℕ} → (Fin N → (ι → ℤ) → K → ℂ) →
    (Fin N → K) → ℂ
  | _, 0, _, _ => 1
  | y, _ + 1, Q, w => Q 0 y (w 0) * wordWeight (y - F.v (w 0)) (Fin.tail Q) (Fin.tail w)

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem wordWeight_mul (y : ι → ℤ) {N : ℕ} (Q Q' : Fin N → (ι → ℤ) → K → ℂ) (w : Fin N → K) :
    F.wordWeight y (fun j y m ↦ Q j y m * Q' j y m) w =
      F.wordWeight y Q w * F.wordWeight y Q' w := by
  induction N generalizing y with
  | zero => simp [wordWeight]
  | succ N ih =>
    simp only [wordWeight]
    rw [show (Fin.tail fun j y m ↦ Q j y m * Q' j y m) =
      fun j y m ↦ Fin.tail Q j y m * Fin.tail Q' j y m from rfl, ih]
    ring

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem wordWeight_one (y : ι → ℤ) {N : ℕ} (w : Fin N → K) :
    F.wordWeight y (fun _ _ _ ↦ 1) w = 1 := by
  induction N generalizing y with
  | zero => simp [wordWeight]
  | succ N ih =>
    simp only [wordWeight, one_mul]
    exact ih _ _

/-- The weight family equal to `g` at the position `k` and to `1` elsewhere. -/
def posWeight {N : ℕ} (k : Fin N) (g : (ι → ℤ) → K → ℂ) : Fin N → (ι → ℤ) → K → ℂ :=
  fun j ↦ if j = k then g else fun _ _ ↦ 1

/-- The weight `γ_m(· - y)(b)` of the chain of a monomial placed at `y`, at the link `b`. -/
noncomputable def chainWeight (b : LatticeLink (ι → ℤ) ι) : (ι → ℤ) → K → ℂ :=
  fun y m ↦ (((F.γ m).mapDomain (linkTranslate y)) b : ℂ)

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem tail_posWeight_zero {N : ℕ} (g : (ι → ℤ) → K → ℂ) :
    Fin.tail (posWeight (0 : Fin (N + 1)) g) = fun _ _ _ ↦ 1 := by
  funext j
  simp [Fin.tail, posWeight, Fin.succ_ne_zero]

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem tail_posWeight_succ {N : ℕ} (k : Fin N) (g : (ι → ℤ) → K → ℂ) :
    Fin.tail (posWeight k.succ g) = posWeight k g := by
  funext j
  simp [Fin.tail, posWeight]

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem wordChain_apply_eq_sum (y : ι → ℤ) {N : ℕ} (w : Fin N → K)
    (b : LatticeLink (ι → ℤ) ι) :
    (F.wordChain y w b : ℂ) = ∑ k : Fin N, F.wordWeight y (posWeight k (F.chainWeight b)) w := by
  induction N generalizing y with
  | zero => simp [wordChain]
  | succ N ih =>
    rw [← Fin.cons_self_tail w, wordChain_cons, Finsupp.add_apply, Complex.ofReal_add, ih,
      Fin.sum_univ_succ]
    congr 1
    · rw [wordWeight, tail_posWeight_zero, wordWeight_one, mul_one]
      simp [posWeight, chainWeight]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [wordWeight, tail_posWeight_succ]
      simp [posWeight, (Fin.succ_ne_zero k).symm]

/-- **The weighted path sum** from `y`: `∑_w δ_{y - v_w} (Q-weight of w) M_w`. -/
noncomputable def pathSum (y : ι → ℤ) {N : ℕ} (Q : Fin N → (ι → ℤ) → K → ℂ) :
    (ι → ℤ) →₀ Matrix n n ℂ :=
  ∑ w : Fin N → K, Finsupp.single (y - wordSum F.v w) (F.wordWeight y Q w • wordProd F.M w)

/-- Left multiplication of a reduced kernel by a matrix. -/
noncomputable def lmulMat (A : Matrix n n ℂ) :
    ((ι → ℤ) →₀ Matrix n n ℂ) →+ ((ι → ℤ) →₀ Matrix n n ℂ) :=
  Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft A)

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem lmulMat_apply (A : Matrix n n ℂ) (k : (ι → ℤ) →₀ Matrix n n ℂ) (u : ι → ℤ) :
    lmulMat A k u = A * k u := by
  simp [lmulMat]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem lmulMat_single (A : Matrix n n ℂ) (u : ι → ℤ) (X : Matrix n n ℂ) :
    lmulMat A (Finsupp.single u X) = Finsupp.single u (A * X) := by
  simp [lmulMat]

omit [Fintype ι] [DecidableEq ι] in
theorem pathSum_succ (y : ι → ℤ) {N : ℕ} (Q : Fin (N + 1) → (ι → ℤ) → K → ℂ) :
    F.pathSum y Q = ∑ m, lmulMat (Q 0 y m • F.M m) (F.pathSum (y - F.v m) (Fin.tail Q)) := by
  rw [pathSum, ← (Fin.consEquiv fun _ : Fin (N + 1) ↦ K).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pathSum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  change Finsupp.single (y - wordSum F.v (Fin.cons m w : Fin (N + 1) → K))
    (F.wordWeight y Q (Fin.cons m w : Fin (N + 1) → K) •
      wordProd F.M (Fin.cons m w : Fin (N + 1) → K)) = _
  rw [lmulMat_single, wordSum_cons]
  simp only [wordWeight, wordProd, Fin.cons_zero, Fin.tail_cons, sub_sub, smul_mul_smul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem l1_lmulMat_le (A : Matrix n n ℂ) (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    l1 (lmulMat A k) ≤ ‖A‖ * l1 k := by
  have hs : (lmulMat A k).support ⊆ k.support := by
    intro u hu
    rw [Finsupp.mem_support_iff, lmulMat_apply] at hu
    rw [Finsupp.mem_support_iff]
    intro h
    exact hu (by rw [h, mul_zero])
  rw [l1_eq_sum_of_subset hs, l1, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ ↦ by
    rw [lmulMat_apply]
    exact norm_mul_le _ _

omit [DecidableEq ι] in
/-- **The `ℓ¹` bound of a weighted path sum by the product of the weighted `ℓ¹` norms of the
letters**: if `∑_v ‖∑_{v_m = v} Q_j(y, m) M_m‖ ≤ W_j` for all `j` and `y`, then the path sums have
`ℓ¹` norm at most `∏_j W_j`. -/
theorem l1_pathSum_le {N : ℕ} (Q : Fin N → (ι → ℤ) → K → ℂ) (W : Fin N → ℝ)
    (hW : ∀ j y, ∑ v ∈ univ.image F.v,
      ‖∑ m ∈ univ.filter (fun m ↦ F.v m = v), Q j y m • F.M m‖ ≤ W j) (y : ι → ℤ) :
    l1 (F.pathSum y Q) ≤ ∏ j, W j := by
  classical
  induction N generalizing y with
  | zero =>
    simp only [pathSum, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty]
    rw [l1_eq_sum_of_subset (Finsupp.support_single_subset)]
    simpa [wordWeight, wordProd] using norm_one_le (n := n)
  | succ N ih =>
    have hW0 : 0 ≤ ∏ j : Fin N, W j.succ := by
      refine Finset.prod_nonneg fun j _ ↦ ?_
      exact (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hW j.succ 0)
    have ih' (y' : ι → ℤ) : l1 (F.pathSum y' (Fin.tail Q)) ≤ ∏ j : Fin N, W j.succ :=
      ih (Fin.tail Q) (fun j ↦ W j.succ) (fun j y ↦ hW j.succ y) y'
    rw [pathSum_succ, Fin.prod_univ_succ]
    rw [← Finset.sum_fiberwise_of_maps_to (g := F.v) (t := univ.image F.v)
      (fun m _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ m))]
    have e (v : ι → ℤ) : ∑ m ∈ univ.filter (fun m ↦ F.v m = v),
        lmulMat (Q 0 y m • F.M m) (F.pathSum (y - F.v m) (Fin.tail Q)) =
        lmulMat (∑ m ∈ univ.filter (fun m ↦ F.v m = v), Q 0 y m • F.M m)
          (F.pathSum (y - v) (Fin.tail Q)) := by
      rw [Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.1 hm).2]]
      ext u
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, lmulMat_apply, Finset.sum_mul]
    simp_rw [e]
    refine (l1_finset_sum_le _ _).trans ?_
    calc ∑ v ∈ univ.image F.v, l1 (lmulMat
          (∑ m ∈ univ.filter (fun m ↦ F.v m = v), Q 0 y m • F.M m)
            (F.pathSum (y - v) (Fin.tail Q)))
        ≤ ∑ v ∈ univ.image F.v,
            ‖∑ m ∈ univ.filter (fun m ↦ F.v m = v), Q 0 y m • F.M m‖ * ∏ j : Fin N, W j.succ :=
          Finset.sum_le_sum fun v _ ↦ (l1_lmulMat_le _ _).trans
            (mul_le_mul_of_nonneg_left (ih' _) (norm_nonneg _))
      _ ≤ W 0 * ∏ j : Fin N, W j.succ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hW 0 y) hW0

/-! ### The sharp bound of the pointed Hessian kernel -/

omit [DecidableEq ι] [Fintype K] in
/-- The norms of a finitely supported kernel summed over any finite set of points are at most its
`ℓ¹` norm. -/
theorem _root_.MagneticKernel.sum_norm_le_l1 {G : Type*} [AddCommGroup G]
    (k : G →₀ Matrix n n ℂ) (T : Finset G) : ∑ u ∈ T, ‖k u‖ ≤ l1 k := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not T (· ∈ k.support)]
  have h0 : ∑ u ∈ T.filter (· ∉ k.support), ‖k u‖ = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      rw [Finsupp.notMem_support_iff.1 (Finset.mem_filter.1 hu).2, norm_zero]
  rw [h0, add_zero, l1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ (Finset.mem_filter.1 hu).2)
    fun _ _ _ ↦ norm_nonneg _

/-- **The `ℓ¹` norm of the operator at `B = 0`**: `∑_v ‖∑_{v_m = v} M_m‖`, the monomials of equal
displacement combined. -/
noncomputable def zeroNorm : ℝ :=
  ∑ v ∈ univ.image F.v, ‖∑ m ∈ univ.filter (fun m ↦ F.v m = v), F.M m‖

/-- The reduced kernel `∑_m δ_{v_m} M_m` of the operator at `B = 0`. -/
noncomputable def zeroKernel : (ι → ℤ) →₀ Matrix n n ℂ :=
  ∑ m, Finsupp.single (F.v m) (F.M m)

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem zeroKernel_apply (v : ι → ℤ) :
    F.zeroKernel v = ∑ m ∈ univ.filter (fun m ↦ F.v m = v), F.M m := by
  simp only [zeroKernel, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_filter]

omit [DecidableEq ι] in
theorem zeroNorm_eq_l1 : F.zeroNorm = l1 F.zeroKernel := by
  rw [zeroNorm, l1_eq_sum_of_subset (k := F.zeroKernel) (S := univ.image F.v) ?_]
  · exact Finset.sum_congr rfl fun v _ ↦ by rw [zeroKernel_apply]
  · intro v hv
    rw [Finsupp.mem_support_iff, zeroKernel_apply] at hv
    obtain ⟨m, hm, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, (Finset.mem_filter.1 hm).2⟩

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem zeroKernel_eq_affineFamily (a : LatticeLink (ι → ℤ) ι → ℝ) :
    F.zeroKernel = affineFamily F a 0 := by
  simp [zeroKernel, affineFamily]

omit [DecidableEq ι] in
theorem pathSum_apply_zero_trace {N : ℕ} (Q : Fin N → (ι → ℤ) → K → ℂ) :
    ((F.pathSum 0 Q) 0).trace = ∑ w : Fin N → K,
      if wordSum F.v w = 0 then F.wordWeight 0 Q w * (wordProd F.M w).trace else 0 := by
  simp only [pathSum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    zero_sub, neg_eq_zero, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · rw [Matrix.trace_smul, smul_eq_mul]
  · simp

omit [DecidableEq ι] in
/-- **The pointed Hessian kernel as a sum of weighted path sums**:
`hessN F N b b' = -∑_{k,l} tr (pathSum 0 Q_{kl})(0)`, `Q_{kl}` the weights `γ(b)` at `k`,
`γ(b')` at `l` and `1` elsewhere. -/
theorem hessN_eq_sum_pathSum (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) :
    F.hessN N b b' = -∑ k : Fin N, ∑ l : Fin N, ((F.pathSum 0 (fun j y m ↦
      posWeight k (F.chainWeight b) j y m * posWeight l (F.chainWeight b') j y m)) 0).trace := by
  simp only [pathSum_apply_zero_trace, wordWeight_mul]
  have e (w : Fin N → K) : (∑ k : Fin N, ∑ l : Fin N, if wordSum F.v w = 0 then
      F.wordWeight 0 (posWeight k (F.chainWeight b)) w *
        F.wordWeight 0 (posWeight l (F.chainWeight b')) w * (wordProd F.M w).trace else 0) =
      if wordSum F.v w = 0 then
        (F.wordChain 0 w b : ℂ) * (F.wordChain 0 w b' : ℂ) * (wordProd F.M w).trace else 0 := by
    split_ifs
    · rw [wordChain_apply_eq_sum, wordChain_apply_eq_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    · simp
  rw [hessN]
  calc ∑ w : Fin N → K, (if wordSum F.v w = 0 then
        -((wordProd F.M w).trace * (F.wordChain 0 w b : ℂ) * (F.wordChain 0 w b' : ℂ)) else 0)
      = -∑ w : Fin N → K, (if wordSum F.v w = 0 then
          (F.wordChain 0 w b : ℂ) * (F.wordChain 0 w b' : ℂ) * (wordProd F.M w).trace
          else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs
        · ring
        · simp
    _ = _ := by
        simp_rw [← e]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]

open Classical in
/-- **The pointed Hessian kernel of the words with displacement in `S`**:
`-∑_{w : v_w ∈ S} γ_w(b) γ_w(b') tr M_w`; `S = {0}` is `hessN` (`hessNWith_singleton_zero`). -/
noncomputable def hessNWith (S : Set (ι → ℤ)) (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) : ℂ :=
  ∑ w : Fin N → K, if wordSum F.v w ∈ S then
    -((wordProd F.M w).trace * (F.wordChain 0 w b : ℂ) * (F.wordChain 0 w b' : ℂ)) else 0

omit [DecidableEq ι] in
theorem hessNWith_singleton_zero (N : ℕ) : F.hessNWith {0} N = F.hessN N := by
  funext b b'
  simp [hessNWith, hessN]

omit [DecidableEq ι] in
open Classical in
/-- The traces of a path sum from `0` summed over the targets `-v_w`, `v_w ∈ S`. -/
theorem sum_trace_pathSum_apply (S : Set (ι → ℤ)) {N : ℕ} (Q : Fin N → (ι → ℤ) → K → ℂ) :
    ∑ u ∈ (univ.filter fun w : Fin N → K ↦ wordSum F.v w ∈ S).image (fun w ↦ -wordSum F.v w),
      ((F.pathSum 0 Q) u).trace = ∑ w : Fin N → K,
        if wordSum F.v w ∈ S then F.wordWeight 0 Q w * (wordProd F.M w).trace else 0 := by
  set T := (univ.filter fun w : Fin N → K ↦ wordSum F.v w ∈ S).image (fun w ↦ -wordSum F.v w)
  have hT (w : Fin N → K) : -wordSum F.v w ∈ T ↔ wordSum F.v w ∈ S := by
    constructor
    · intro h
      obtain ⟨w', hw', he⟩ := Finset.mem_image.1 h
      rw [neg_inj] at he
      rw [← he]
      exact (Finset.mem_filter.1 hw').2
    · intro h
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
  simp only [pathSum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, zero_sub,
    Matrix.trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [apply_ite Matrix.trace, Matrix.trace_zero]
  rw [Finset.sum_ite_eq, Matrix.trace_smul, smul_eq_mul]
  by_cases h : wordSum F.v w ∈ S
  · rw [ite_eq_left ((hT w).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h ((hT w).1 h')), ite_eq_right h]

omit [DecidableEq ι] in
open Classical in
/-- **`hessNWith` as a sum of weighted path sums over the targets.** -/
theorem hessNWith_eq_sum_pathSum (S : Set (ι → ℤ)) (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) :
    F.hessNWith S N b b' = -∑ k : Fin N, ∑ l : Fin N, ∑ u ∈ (univ.filter
      fun w : Fin N → K ↦ wordSum F.v w ∈ S).image (fun w ↦ -wordSum F.v w),
        ((F.pathSum 0 (fun j y m ↦ posWeight k (F.chainWeight b) j y m *
          posWeight l (F.chainWeight b') j y m)) u).trace := by
  simp only [sum_trace_pathSum_apply, wordWeight_mul]
  have e (w : Fin N → K) : (∑ k : Fin N, ∑ l : Fin N, if wordSum F.v w ∈ S then
      F.wordWeight 0 (posWeight k (F.chainWeight b)) w *
        F.wordWeight 0 (posWeight l (F.chainWeight b')) w * (wordProd F.M w).trace else 0) =
      if wordSum F.v w ∈ S then
        (F.wordChain 0 w b : ℂ) * (F.wordChain 0 w b' : ℂ) * (wordProd F.M w).trace else 0 := by
    split_ifs
    · rw [wordChain_apply_eq_sum, wordChain_apply_eq_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    · simp
  rw [hessNWith]
  calc ∑ w : Fin N → K, (if wordSum F.v w ∈ S then
        -((wordProd F.M w).trace * (F.wordChain 0 w b : ℂ) * (F.wordChain 0 w b' : ℂ)) else 0)
      = -∑ w : Fin N → K, (if wordSum F.v w ∈ S then
          (F.wordChain 0 w b : ℂ) * (F.wordChain 0 w b' : ℂ) * (wordProd F.M w).trace
          else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs
        · ring
        · simp
    _ = _ := by
        simp_rw [← e]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem prod_le_of_two {N : ℕ} (k l : Fin N) {A μ : ℝ} (hA : 0 ≤ A) (hμ : 0 ≤ μ)
    (W : Fin N → ℝ) (hW0 : ∀ j, 0 ≤ W j) (hWA : ∀ j, j = k ∨ j = l → W j ≤ A)
    (hWμ : ∀ j, j ≠ k → j ≠ l → W j ≤ μ) :
    ∏ j, W j ≤ (A ^ 2 + A * μ + A) * μ ^ (N - 2) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 fun h ↦ (h ▸ k).elim0
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hprod (S : Finset (Fin N)) (hS : ∀ j ∈ S, j ≠ k ∧ j ≠ l) :
      ∏ j ∈ S, W j ≤ μ ^ S.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ ↦ hW0 j) fun j hj ↦ hWμ j (hS j hj).1 (hS j hj).2
  have hWk := hWA k (Or.inl rfl)
  have hP0 : 0 ≤ ∏ j ∈ univ.erase k, W j := Finset.prod_nonneg fun j _ ↦ hW0 j
  by_cases hkl : l = k
  · subst hkl
    have h1 := hprod (univ.erase l) fun j hj ↦ ⟨Finset.ne_of_mem_erase hj,
      Finset.ne_of_mem_erase hj⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    calc W l * ∏ j ∈ univ.erase l, W j ≤ A * μ ^ (N - 1) :=
          mul_le_mul hWk h1 hP0 hA
      _ ≤ (A ^ 2 + A * μ + A) * μ ^ (N - 2) := by
          rcases Nat.lt_or_ge N 2 with h | h
          · have : N = 1 := by omega
            subst this
            simp only [Nat.sub_self, pow_zero, mul_one, Nat.reduceSub]
            nlinarith [sq_nonneg A, mul_nonneg hA hμ]
          · rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
            have := pow_nonneg hμ (N - 2)
            nlinarith [sq_nonneg A, mul_nonneg hA hμ, mul_nonneg (mul_nonneg hA hμ) this,
              mul_nonneg (sq_nonneg A) this, mul_nonneg hA this]
  · have hl : l ∈ univ.erase k := Finset.mem_erase.2 ⟨hkl, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hl]
    have h1 := hprod ((univ.erase k).erase l) fun j hj ↦
      ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj), Finset.ne_of_mem_erase hj⟩
    rw [Finset.card_erase_of_mem hl, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub] at h1
    have hWl := hWA l (Or.inr rfl)
    have hP1 : 0 ≤ ∏ j ∈ (univ.erase k).erase l, W j := Finset.prod_nonneg fun j _ ↦ hW0 j
    have hpow := pow_nonneg hμ (N - 2)
    calc W k * (W l * ∏ j ∈ (univ.erase k).erase l, W j) ≤ A * (A * μ ^ (N - 2)) :=
          mul_le_mul hWk (mul_le_mul hWl h1 hP1 hA) (mul_nonneg (hW0 l) hP1) hA
      _ ≤ (A ^ 2 + A * μ + A) * μ ^ (N - 2) := by
          nlinarith [mul_nonneg (mul_nonneg hA hμ) hpow, mul_nonneg hA hpow]

omit [DecidableEq ι] in
/-- **The sharp bound of the pointed Hessian kernel**, for the words with displacement in any
`S`: with `A = (Γ + Γ²) ∑_m ‖M_m‖` and `μ = zeroNorm F` the `ℓ¹` norm of the operator at `B = 0`,
`‖hessNWith F S N b b'‖ ≤ n N² (A² + A μ + A) μ^{N-2}`: the unweighted letters of the words
combine into the operator at `B = 0`, and the path sums are summed over all their targets. -/
theorem norm_hessNWith_le_zeroNorm (S : Set (ι → ℤ)) {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) :
    ‖F.hessNWith S N b b'‖ ≤ Fintype.card n * N ^ 2 *
      (((Γ + Γ ^ 2) * ∑ m, ‖F.M m‖) ^ 2 + (Γ + Γ ^ 2) * (∑ m, ‖F.M m‖) * F.zeroNorm +
        (Γ + Γ ^ 2) * ∑ m, ‖F.M m‖) * F.zeroNorm ^ (N - 2) := by
  classical
  set A := (Γ + Γ ^ 2) * ∑ m, ‖F.M m‖ with hAdef
  have hA : 0 ≤ A := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hμ : 0 ≤ F.zeroNorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hg (b₀ : LatticeLink (ι → ℤ) ι) (y : ι → ℤ) (m : K) : ‖F.chainWeight b₀ y m‖ ≤ Γ := by
    rw [chainWeight, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_apply_le_chainL1 _ _).trans (by rw [chainL1_mapDomain_linkTranslate]; exact hΓ m)
  set T := (univ.filter fun w : Fin N → K ↦ wordSum F.v w ∈ S).image (fun w ↦ -wordSum F.v w)
  have hterm (k l : Fin N) : ‖∑ u ∈ T, ((F.pathSum 0 (fun j y m ↦
      posWeight k (F.chainWeight b) j y m * posWeight l (F.chainWeight b') j y m)) u).trace‖ ≤
      Fintype.card n * ((A ^ 2 + A * F.zeroNorm + A) * F.zeroNorm ^ (N - 2)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ ↦ norm_trace_le _).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (sum_norm_le_l1 _ T).trans ((F.l1_pathSum_le _
      (fun j ↦ if j = k ∨ j = l then A else F.zeroNorm) (fun j y ↦ ?_) 0).trans ?_)
    · split_ifs with hj
      · have hQ (m : K) : ‖posWeight k (F.chainWeight b) j y m *
            posWeight l (F.chainWeight b') j y m‖ ≤ Γ + Γ ^ 2 := by
          rw [norm_mul]
          rcases hj with rfl | rfl
          · by_cases hjl : j = l
            · subst hjl
              simp only [posWeight, ↓reduceIte]
              nlinarith [hg b y m, hg b' y m, norm_nonneg (F.chainWeight b y m),
                norm_nonneg (F.chainWeight b' y m)]
            · simp only [posWeight, ↓reduceIte, hjl, norm_one, mul_one]
              nlinarith [hg b y m]
          · by_cases hjk : j = k
            · subst hjk
              simp only [posWeight, ↓reduceIte]
              nlinarith [hg b y m, hg b' y m, norm_nonneg (F.chainWeight b y m),
                norm_nonneg (F.chainWeight b' y m)]
            · simp only [posWeight, ↓reduceIte, hjk, norm_one, one_mul]
              nlinarith [hg b' y m]
        calc ∑ v ∈ univ.image F.v, ‖∑ m ∈ univ.filter (fun m ↦ F.v m = v),
              (posWeight k (F.chainWeight b) j y m * posWeight l (F.chainWeight b') j y m) •
                F.M m‖
            ≤ ∑ v ∈ univ.image F.v, ∑ m ∈ univ.filter (fun m ↦ F.v m = v),
                (Γ + Γ ^ 2) * ‖F.M m‖ :=
              Finset.sum_le_sum fun v _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
                (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hQ m) (norm_nonneg _)))
          _ = A := by
              rw [Finset.sum_fiberwise_of_maps_to (g := F.v)
                (fun m _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ m)), hAdef,
                Finset.mul_sum]
      · push Not at hj
        simp only [posWeight, hj.1, hj.2, ↓reduceIte, mul_one, one_smul]
        rfl
    · refine prod_le_of_two k l hA hμ _ (fun j ↦ ?_) (fun j hj ↦ ?_) (fun j hk hl ↦ ?_)
      · split_ifs
        · exact hA
        · exact hμ
      · simp [hj]
      · simp [hk, hl]
  rw [hessNWith_eq_sum_pathSum, norm_neg]
  calc ‖∑ k : Fin N, ∑ l : Fin N, ∑ u ∈ T, ((F.pathSum 0 (fun j y m ↦
        posWeight k (F.chainWeight b) j y m * posWeight l (F.chainWeight b') j y m)) u).trace‖
      ≤ ∑ k : Fin N, ∑ l : Fin N,
          Fintype.card n * ((A ^ 2 + A * F.zeroNorm + A) * F.zeroNorm ^ (N - 2)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun l _ ↦ hterm k l))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [DecidableEq ι] in
/-- **The sharp bound of the pointed Hessian kernel**: with `A = (Γ + Γ²) ∑_m ‖M_m‖` and
`μ = zeroNorm F` the `ℓ¹` norm of the operator at `B = 0`,
`‖hessN F N b b'‖ ≤ n N² (A² + A μ + A) μ^{N-2}`. -/
theorem norm_hessN_le_zeroNorm {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (N : ℕ)
    (b b' : LatticeLink (ι → ℤ) ι) :
    ‖F.hessN N b b'‖ ≤ Fintype.card n * N ^ 2 *
      (((Γ + Γ ^ 2) * ∑ m, ‖F.M m‖) ^ 2 + (Γ + Γ ^ 2) * (∑ m, ‖F.M m‖) * F.zeroNorm +
        (Γ + Γ ^ 2) * ∑ m, ‖F.M m‖) * F.zeroNorm ^ (N - 2) := by
  rw [← hessNWith_singleton_zero]
  exact F.norm_hessNWith_le_zeroNorm {0} hΓ0 hΓ N b b'

end LinkFamily

/-! ### Series bounds -/

section Series

open Nat

/-- `∑_N σ^N/N! N² ν^{N-2} ≤ σ (1 + 2σ) e^{σν}` for `σ, ν ≥ 0`. -/
theorem summable_and_tsum_pow_mul_sq_le {σ ν : ℝ} (hσ : 0 ≤ σ) (hν : 0 ≤ ν) :
    Summable (fun N : ℕ ↦ σ ^ N / N ! * ((N : ℝ) ^ 2 * ν ^ (N - 2))) ∧
      ∑' N : ℕ, σ ^ N / N ! * ((N : ℝ) ^ 2 * ν ^ (N - 2)) ≤
        σ * (1 + 2 * σ) * Real.exp (σ * ν) := by
  set s : ℕ → ℝ := fun N ↦ σ ^ N / N ! * ((N : ℝ) ^ 2 * ν ^ (N - 2))
  have hs0 (N : ℕ) : 0 ≤ s N := by positivity
  have hshift (M : ℕ) : s (M + 2) ≤ 2 * σ ^ 2 * ((σ * ν) ^ M / M !) := by
    simp only [s, show M + 2 - 2 = M by omega]
    have hf : ((M + 2)! : ℝ) = (M + 2) * (M + 1) * M ! := by
      push_cast [Nat.factorial_succ]
      ring
    rw [hf, mul_pow]
    have hM : (0 : ℝ) < M ! := by exact_mod_cast Nat.factorial_pos M
    have h1 : ((M + 2 : ℕ) : ℝ) ^ 2 / (((M : ℝ) + 2) * ((M : ℝ) + 1)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith
    have e : σ ^ (M + 2) / (((M : ℝ) + 2) * ((M : ℝ) + 1) * M !) *
        (((M + 2 : ℕ) : ℝ) ^ 2 * ν ^ M) = σ ^ 2 * (σ ^ M * ν ^ M / M !) *
          (((M + 2 : ℕ) : ℝ) ^ 2 / (((M : ℝ) + 2) * ((M : ℝ) + 1))) := by
      field_simp
      ring
    rw [e]
    calc σ ^ 2 * (σ ^ M * ν ^ M / M !) * (((M + 2 : ℕ) : ℝ) ^ 2 /
          (((M : ℝ) + 2) * ((M : ℝ) + 1)))
        ≤ σ ^ 2 * (σ ^ M * ν ^ M / M !) * 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * σ ^ 2 * (σ ^ M * ν ^ M / M !) := by ring
  have hsum2 : Summable fun M ↦ 2 * σ ^ 2 * ((σ * ν) ^ M / M !) :=
    (Real.summable_pow_div_factorial (σ * ν)).mul_left _
  have hS2 : Summable fun M ↦ s (M + 2) :=
    hsum2.of_nonneg_of_le (fun M ↦ hs0 _) hshift
  have hS : Summable s := (summable_nat_add_iff 2).1 hS2
  refine ⟨hS, ?_⟩
  rw [← hS.sum_add_tsum_nat_add 2]
  have h01 : ∑ i ∈ range 2, s i = σ := by
    simp [s, Finset.sum_range_succ]
  rw [h01]
  have hexp : ∑' M, 2 * σ ^ 2 * ((σ * ν) ^ M / M !) = 2 * σ ^ 2 * Real.exp (σ * ν) := by
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h2 := hS2.tsum_le_tsum hshift hsum2
  rw [hexp] at h2
  have he : 1 ≤ Real.exp (σ * ν) := Real.one_le_exp (by positivity)
  nlinarith

/-- A crude geometric bound for the heat series. -/
theorem summable_norm_heat {t : ℕ → ℂ} {D L : ℝ} (ht : ∀ N, ‖t N‖ ≤ D * L ^ N) (σ : ℝ) :
    Summable fun N ↦ ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ := by
  have hD : 0 ≤ D := by have := (norm_nonneg _).trans (ht 0); simpa using this
  refine ((Real.summable_pow_div_factorial (|σ| * |L|)).mul_left D).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast,
    mul_pow]
  calc |σ| ^ N / N ! * ‖t N‖ ≤ |σ| ^ N / N ! * (D * |L| ^ N) :=
        mul_le_mul_of_nonneg_left ((ht N).trans (mul_le_mul_of_nonneg_left
          (by rw [← abs_pow]; exact le_abs_self _) hD)) (by positivity)
    _ = D * (|σ| ^ N * |L| ^ N / N !) := by ring

end Series

/-! ### The heat Hessian kernel with the scalar shift -/

section Heat

open Nat

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

theorem sq_le_four_pow (N : ℕ) : (N : ℝ) ^ 2 ≤ 4 ^ N := by
  have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
  calc (N : ℝ) ^ 2 ≤ (2 ^ N) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) h1 2
    _ = 4 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem pow_sub_two_le {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) : μ ^ (N - 2) ≤ (1 + μ) ^ N :=
  (pow_le_pow_left₀ hμ (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith) (Nat.sub_le N 2))

omit [DecidableEq ι] in
/-- **A geometric bound of the pointed Hessian kernel.** -/
theorem LinkFamily.exists_norm_hessN_le_geom : ∃ D L : ℝ, 0 ≤ D ∧
    ∀ N b b', ‖F.hessN N b b'‖ ≤ D * L ^ N := by
  obtain ⟨R, Γ, hR, hΓ0, hv, hγ, hΓ⟩ := F.exists_bounds
  set A := (Γ + Γ ^ 2) * ∑ m, ‖F.M m‖
  have hA : 0 ≤ A := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hμ : 0 ≤ F.zeroNorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨Fintype.card n * (A ^ 2 + A * F.zeroNorm + A), 4 * (1 + F.zeroNorm),
    by positivity, fun N b b' ↦ (F.norm_hessN_le_zeroNorm hΓ0 hΓ N b b').trans ?_⟩
  have hX : 0 ≤ A ^ 2 + A * F.zeroNorm + A := by positivity
  calc (Fintype.card n : ℝ) * N ^ 2 * (A ^ 2 + A * F.zeroNorm + A) * F.zeroNorm ^ (N - 2)
      = Fintype.card n * ((A ^ 2 + A * F.zeroNorm + A) * ((N : ℝ) ^ 2 * F.zeroNorm ^ (N - 2))) := by
        ring
    _ ≤ Fintype.card n * ((A ^ 2 + A * F.zeroNorm + A) * (4 ^ N * (1 + F.zeroNorm) ^ N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul (sq_le_four_pow N)
          (pow_sub_two_le hμ N) (by positivity) (by positivity)) hX) (Nat.cast_nonneg _)
    _ = Fintype.card n * (A ^ 2 + A * F.zeroNorm + A) * (4 * (1 + F.zeroNorm)) ^ N := by
        rw [← mul_pow]
        ring

/-- **The scalar shift of the heat Hessian kernel**:
`hessHeat F σ = e^{-σλ} hessHeat (F - λ) σ`. -/
theorem hessHeat_eq_exp_mul_addScalar (lam : ℝ) (σ : ℝ) (b b' : LatticeLink (ι → ℤ) ι) :
    hessHeat F σ b b' =
      (Real.exp (-(σ * lam)) : ℂ) * hessHeat (F.addScalar (-(lam : ℂ))) σ b b' := by
  set G := F.addScalar (-(lam : ℂ))
  set a : ℕ → ℂ := fun m ↦ (((-(σ * lam)) ^ m / m ! : ℝ) : ℂ) with ha_def
  have ha : HasSum a (Real.exp (-(σ * lam)) : ℂ) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-(σ * lam))
    rw [← Real.exp_eq_exp_ℝ] at h
    exact Complex.hasSum_ofReal.2 h
  have hna : Summable fun m ↦ ‖a m‖ := by
    refine (Real.summable_pow_div_factorial |σ * lam|).congr fun m ↦ ?_
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      Nat.abs_cast]
  obtain ⟨D, L, -, hDL⟩ := G.exists_norm_hessN_le_geom
  have hnb := summable_norm_heat (t := fun N ↦ G.hessN N b b') (fun N ↦ hDL N b b') σ
  rw [mul_comm, ← ha.tsum_eq, hessHeat, hessHeat,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnb hna]
  refine tsum_congr fun N ↦ ?_
  rw [F.hessN_eq_sum_addScalar (lam : ℂ) N b b', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkN
  simp only [a, Nat.add_sub_cancel_left]
  rw [Nat.cast_choose ℂ (Nat.le_add_right k j), Nat.add_sub_cancel_left]
  have h1 : ((k + j)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : ((k)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : ((j)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp
  ring

theorem pow_sub_two_mul_pow_le {μ q : ℝ} (hq : 1 ≤ q) (N : ℕ) :
    μ ^ (N - 2) * q ^ (N + 1) ≤ q ^ 3 * (μ * q) ^ (N - 2) := by
  rcases Nat.lt_or_ge N 2 with h | h
  · have hN : N - 2 = 0 := by omega
    rw [hN, pow_zero, pow_zero, one_mul, mul_one]
    exact pow_le_pow_right₀ hq (by omega)
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show 2 + M - 2 = M by omega, show 2 + M + 1 = M + 3 by omega, mul_pow, pow_add]
    ring_nf
    exact le_refl _

/-- **The heat series under a quadratic-geometric bound**: if `‖t_N‖ ≤ c N² ν^{N-2}`, then
`‖∑_N (-σ)^N/N! t_N‖ ≤ c σ (1 + 2σ) e^{σν}` for `σ ≥ 0`. -/
theorem norm_tsum_heat_le_sq {t : ℕ → ℂ} {c ν σ : ℝ} (hc : 0 ≤ c) (hν : 0 ≤ ν) (hσ : 0 ≤ σ)
    (ht : ∀ N, ‖t N‖ ≤ c * ((N : ℝ) ^ 2 * ν ^ (N - 2))) :
    ‖∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ ≤ c * (σ * (1 + 2 * σ) * Real.exp (σ * ν)) := by
  obtain ⟨hS, hSle⟩ := summable_and_tsum_pow_mul_sq_le hσ hν
  have hterm (N : ℕ) : ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ ≤
      c * (σ ^ N / N ! * ((N : ℝ) ^ 2 * ν ^ (N - 2))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast,
      abs_of_nonneg hσ]
    calc σ ^ N / N ! * ‖t N‖ ≤ σ ^ N / N ! * (c * ((N : ℝ) ^ 2 * ν ^ (N - 2))) :=
          mul_le_mul_of_nonneg_left (ht N) (by positivity)
      _ = _ := by ring
  have hnorm : Summable fun N ↦ ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ :=
    (hS.mul_left c).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖
      ≤ ∑' N, ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' N, c * (σ ^ N / N ! * ((N : ℝ) ^ 2 * ν ^ (N - 2))) :=
        hnorm.tsum_le_tsum hterm (hS.mul_left c)
    _ = c * ∑' N : ℕ, σ ^ N / N ! * ((N : ℝ) ^ 2 * ν ^ (N - 2)) := tsum_mul_left
    _ ≤ c * (σ * (1 + 2 * σ) * Real.exp (σ * ν)) := mul_le_mul_of_nonneg_left hSle hc

omit [DecidableEq ι] in
/-- `hessNWith S N` vanishes unless both links are within `NR + R` of the origin. -/
theorem LinkFamily.hessNWith_eq_zero_of_lt (S : Set (ι → ℤ)) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ m, oneNorm (F.v m) ≤ R) (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R)
    (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι)
    (h : N * R + R < oneNorm b.site ∨ N * R + R < oneNorm b'.site) :
    F.hessNWith S N b b' = 0 := by
  classical
  have h0 : oneNorm (0 : ι → ℤ) = 0 := by simp [oneNorm]
  have hz (w : Fin N → K) (l : LatticeLink (ι → ℤ) ι) (hl : N * R + R < oneNorm l.site) :
      F.wordChain 0 w l = 0 := by
    by_contra hne
    have := oneNorm_site_le_of_mem_wordChain hR hv hγ 0 w l (Finsupp.mem_support_iff.2 hne)
    rw [h0] at this
    linarith
  unfold LinkFamily.hessNWith
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  split_ifs
  · rcases h with h | h
    · simp [hz w b h]
    · simp [hz w b' h]
  · rfl

omit [DecidableEq ι] in
/-- **The exponential weight of the pointed Hessian kernels**: a bound `D N² μ^{N-2}` and the
support of `hessNWith S N` in the ball of radius `NR + R` give, for `δ ≥ 0` and `q = e^{2δR}`,
`‖hessNWith S N b b'‖ ≤ D q³ e^{-δ(|x_b|₁ + |x_{b'}|₁)} N² (μ q)^{N-2}`. -/
theorem LinkFamily.norm_hessNWith_le_weighted (S : Set (ι → ℤ)) {R μ D δ : ℝ} (hR : 0 ≤ R)
    (hv : ∀ m, oneNorm (F.v m) ≤ R) (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R)
    (hμ : 0 ≤ μ) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hb : ∀ N b b', ‖F.hessNWith S N b b'‖ ≤ D * ((N : ℝ) ^ 2 * μ ^ (N - 2))) (N : ℕ)
    (b b' : LatticeLink (ι → ℤ) ι) :
    ‖F.hessNWith S N b b'‖ ≤ D * Real.exp (2 * δ * R) ^ 3 *
      Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) *
        ((N : ℝ) ^ 2 * (μ * Real.exp (2 * δ * R)) ^ (N - 2)) := by
  have hq : 1 ≤ Real.exp (2 * δ * R) := Real.one_le_exp (by positivity)
  have hE : 0 ≤ Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) := (Real.exp_pos _).le
  by_cases hz : N * R + R < oneNorm b.site ∨ N * R + R < oneNorm b'.site
  · rw [F.hessNWith_eq_zero_of_lt S hR hv hγ N b b' hz, norm_zero]
    positivity
  · push Not at hz
    have hexp : 1 ≤ Real.exp (2 * δ * R) ^ (N + 1) *
        Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.one_le_exp ?_
      push_cast
      nlinarith
    calc ‖F.hessNWith S N b b'‖ ≤ D * ((N : ℝ) ^ 2 * μ ^ (N - 2)) := hb N b b'
      _ ≤ D * ((N : ℝ) ^ 2 * μ ^ (N - 2)) * (Real.exp (2 * δ * R) ^ (N + 1) *
            Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site)))) :=
          le_mul_of_one_le_right (by positivity) hexp
      _ = D * Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) * (N : ℝ) ^ 2 *
            (μ ^ (N - 2) * Real.exp (2 * δ * R) ^ (N + 1)) := by ring
      _ ≤ D * Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) * (N : ℝ) ^ 2 *
            (Real.exp (2 * δ * R) ^ 3 * (μ * Real.exp (2 * δ * R)) ^ (N - 2)) :=
          mul_le_mul_of_nonneg_left (pow_sub_two_mul_pow_le (μ := μ) hq N) (by positivity)
      _ = _ := by ring

omit [DecidableEq ι] in
/-- **The exponential weight of the pointed Hessian kernel**: a bound `D N² μ^{N-2}` and the
support of `hessN N` in the ball of radius `NR + R` give, for `δ ≥ 0` and `q = e^{2δR}`,
`‖hessN N b b'‖ ≤ D q³ e^{-δ(|x_b|₁ + |x_{b'}|₁)} N² (μ q)^{N-2}`. -/
theorem LinkFamily.norm_hessN_le_weighted {R μ D δ : ℝ} (hR : 0 ≤ R)
    (hv : ∀ m, oneNorm (F.v m) ≤ R) (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R)
    (hμ : 0 ≤ μ) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hb : ∀ N b b', ‖F.hessN N b b'‖ ≤ D * ((N : ℝ) ^ 2 * μ ^ (N - 2))) (N : ℕ)
    (b b' : LatticeLink (ι → ℤ) ι) :
    ‖F.hessN N b b'‖ ≤ D * Real.exp (2 * δ * R) ^ 3 *
      Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) *
        ((N : ℝ) ^ 2 * (μ * Real.exp (2 * δ * R)) ^ (N - 2)) := by
  rw [← hessNWith_singleton_zero]
  exact F.norm_hessNWith_le_weighted {0} hR hv hγ hμ hD hδ
    (fun N b b' ↦ by rw [hessNWith_singleton_zero]; exact hb N b b') N b b'

/-- **The heat Hessian kernel with exponential weights, uniformly in the proper time**: for the
scalar shift `λ` and `μ = zeroNorm (F - λ)`, there is `R ≥ 0` such that for every `δ ≥ 0`
`‖hessHeat F σ b b'‖ ≤ C σ (1 + 2σ) e^{(μ e^{2δR} - λ)σ} e^{-δ(|x_b|₁ + |x_{b'}|₁)}` for
`σ ≥ 0`. -/
theorem LinkFamily.exists_norm_hessHeat_le_weighted (lam : ℝ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ δ : ℝ, 0 ≤ δ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ b b' : LatticeLink (ι → ℤ) ι,
      ‖hessHeat F σ b b'‖ ≤ C * (σ * (1 + 2 * σ)) *
        Real.exp (((F.addScalar (-(lam : ℂ))).zeroNorm * Real.exp (2 * δ * R) - lam) * σ) *
          Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) := by
  obtain ⟨R, Γ, hR, hΓ0, hv, hγ, hΓ⟩ := (F.addScalar (-(lam : ℂ))).exists_bounds
  refine ⟨R, hR, fun δ hδ ↦ ?_⟩
  have hμ : 0 ≤ (F.addScalar (-(lam : ℂ))).zeroNorm :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hA : 0 ≤ (Γ + Γ ^ 2) * ∑ m, ‖(F.addScalar (-(lam : ℂ))).M m‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  obtain ⟨D, hD, hDb⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ N b b', ‖(F.addScalar (-(lam : ℂ))).hessN N b b'‖ ≤
      D * ((N : ℝ) ^ 2 * (F.addScalar (-(lam : ℂ))).zeroNorm ^ (N - 2)) := by
    refine ⟨Fintype.card n * (((Γ + Γ ^ 2) * ∑ m, ‖(F.addScalar (-(lam : ℂ))).M m‖) ^ 2 +
      (Γ + Γ ^ 2) * (∑ m, ‖(F.addScalar (-(lam : ℂ))).M m‖) *
        (F.addScalar (-(lam : ℂ))).zeroNorm +
      (Γ + Γ ^ 2) * ∑ m, ‖(F.addScalar (-(lam : ℂ))).M m‖), by positivity, fun N b b' ↦
      ((F.addScalar (-(lam : ℂ))).norm_hessN_le_zeroNorm hΓ0 hΓ N b b').trans (le_of_eq ?_)⟩
    ring
  have hq0 : 0 ≤ Real.exp (2 * δ * R) := (Real.exp_pos _).le
  refine ⟨D * Real.exp (2 * δ * R) ^ 3, by positivity, fun σ hσ b b' ↦ ?_⟩
  have hG := norm_tsum_heat_le_sq (t := fun N ↦ (F.addScalar (-(lam : ℂ))).hessN N b b')
    (by positivity) (mul_nonneg hμ hq0) hσ
    ((F.addScalar (-(lam : ℂ))).norm_hessN_le_weighted hR hv hγ hμ hD hδ hDb · b b')
  rw [hessHeat_eq_exp_mul_addScalar F lam σ b b', norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [← hessHeat] at hG
  refine (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [show ((F.addScalar (-(lam : ℂ))).zeroNorm * Real.exp (2 * δ * R) - lam) * σ =
    -(σ * lam) + σ * ((F.addScalar (-(lam : ℂ))).zeroNorm * Real.exp (2 * δ * R)) by ring,
    Real.exp_add]
  ring

/-- **σ-uniform bound of the heat Hessian kernel**: if the operator at `B = 0` shifted by `λ`
has `ℓ¹` norm at most `λ` (diagonal dominance), then `‖hessHeat F σ b b'‖ ≤ C σ (1 + 2σ)` for all
`σ ≥ 0`, uniformly in the links. -/
theorem LinkFamily.exists_norm_hessHeat_le_uniform {lam : ℝ}
    (hμ : (F.addScalar (-(lam : ℂ))).zeroNorm ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ b b' : LatticeLink (ι → ℤ) ι,
      ‖hessHeat F σ b b'‖ ≤ C * (σ * (1 + 2 * σ)) := by
  obtain ⟨R, -, hR⟩ := F.exists_norm_hessHeat_le_weighted lam
  obtain ⟨C, hC, hb⟩ := hR 0 le_rfl
  refine ⟨C, hC, fun σ hσ b b' ↦ (hb σ hσ b b').trans ?_⟩
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, neg_zero]
  have : Real.exp (((F.addScalar (-(lam : ℂ))).zeroNorm - lam) * σ) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hσ)
  calc C * (σ * (1 + 2 * σ)) * Real.exp (((F.addScalar (-(lam : ℂ))).zeroNorm - lam) * σ)
      ≤ C * (σ * (1 + 2 * σ)) * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = C * (σ * (1 + 2 * σ)) := mul_one _

omit [DecidableEq ι] in
theorem LinkFamily.continuous_hessHeat (b b' : LatticeLink (ι → ℤ) ι) :
    Continuous fun σ ↦ hessHeat F σ b b' := by
  obtain ⟨D, L, -, hDL⟩ := F.exists_norm_hessN_le_geom
  exact continuous_tsum_heat (t := fun N ↦ F.hessN N b b') fun N ↦ hDL N b b'

/-- **The proper-time Hessian kernel** `K_m(b, b') = -∫_0^∞ σ⁻¹ e^{-mσ} Re hessHeat F σ b b' dσ`:
the Hessian at `B = 0` of the proper-time logarithmic determinant `log det (H_B + m)` per cell. -/
noncomputable def LinkFamily.properTimeKernel (m : ℝ) (b b' : LatticeLink (ι → ℤ) ι) : ℝ :=
  -∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) * (hessHeat F σ b b').re

theorem one_add_two_mul_exp_le {σ a : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a) :
    (1 + 2 * σ) * Real.exp (-(2 * a * σ)) ≤ (1 + 2 / a) * Real.exp (-(a * σ)) := by
  have h1 : a * σ ≤ Real.exp (a * σ) := by
    have := Real.add_one_le_exp (a * σ)
    linarith
  have h2 : σ * Real.exp (-(a * σ)) ≤ 1 / a := by
    rw [show Real.exp (-(a * σ)) = (Real.exp (a * σ))⁻¹ by rw [Real.exp_neg]]
    rw [mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, one_mul, le_div_iff₀ ha]
    linarith
  have he : Real.exp (-(2 * a * σ)) = Real.exp (-(a * σ)) * Real.exp (-(a * σ)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [he]
  have hpos := (Real.exp_pos (-(a * σ))).le
  have hle : Real.exp (-(a * σ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  calc (1 + 2 * σ) * (Real.exp (-(a * σ)) * Real.exp (-(a * σ)))
      = Real.exp (-(a * σ)) * Real.exp (-(a * σ)) +
          2 * (σ * Real.exp (-(a * σ))) * Real.exp (-(a * σ)) := by ring
    _ ≤ 1 * Real.exp (-(a * σ)) + 2 * (1 / a) * Real.exp (-(a * σ)) := by
        gcongr
    _ = (1 + 2 / a) * Real.exp (-(a * σ)) := by ring

/-- **The proper-time integrand decays exponentially in the links and in the proper time**: under
diagonal dominance at `B = 0`, for `m > 0` there are `δ > 0` and `C` with
`|σ⁻¹ e^{-mσ} Re hessHeat F σ b b'| ≤ C e^{-δ(|x_b|₁ + |x_{b'}|₁)} e^{-mσ/4}` for `σ > 0`. -/
theorem LinkFamily.exists_abs_properTimeIntegrand_le {lam : ℝ}
    (hμ : (F.addScalar (-(lam : ℂ))).zeroNorm ≤ lam) {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 < σ → ∀ b b' : LatticeLink (ι → ℤ) ι,
      |σ⁻¹ * Real.exp (-(m * σ)) * (hessHeat F σ b b').re| ≤
        C * Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) *
          Real.exp (-(m / 4 * σ)) := by
  set μ := (F.addScalar (-(lam : ℂ))).zeroNorm
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hlam : 0 ≤ lam := hμ0.trans hμ
  obtain ⟨R, hR, hw⟩ := F.exists_norm_hessHeat_le_weighted lam
  set x := 1 + m / (2 * (lam + 1))
  have hx : 1 < x := by
    have : 0 < m / (2 * (lam + 1)) := by positivity
    linarith
  set δ := Real.log x / (2 * R + 2)
  have hδ : 0 < δ := div_pos (Real.log_pos hx) (by linarith)
  have hq : Real.exp (2 * δ * R) ≤ x := by
    calc Real.exp (2 * δ * R) ≤ Real.exp (Real.log x) := by
          refine Real.exp_le_exp.2 ?_
          have hl := (Real.log_pos hx).le
          rw [show 2 * δ * R = Real.log x * (2 * R / (2 * R + 2)) by
            simp only [δ]
            field_simp]
          exact mul_le_of_le_one_right hl ((div_le_one (by linarith)).2 (by linarith))
      _ = x := Real.exp_log (by linarith)
  have hμq : μ * Real.exp (2 * δ * R) - lam ≤ m / 2 := by
    have h1 : μ * Real.exp (2 * δ * R) ≤ μ * x := mul_le_mul_of_nonneg_left hq hμ0
    have h2 : μ * x ≤ lam + m / 2 := by
      simp only [x]
      have : μ * (m / (2 * (lam + 1))) ≤ m / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    linarith
  obtain ⟨C, hC, hb⟩ := hw δ hδ.le
  refine ⟨δ, hδ, C * (1 + 2 / (m / 4)), by positivity, fun σ hσ b b' ↦ ?_⟩
  set E := Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site)))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have h1 := hb σ hσ.le b b'
  rw [abs_mul, abs_mul, abs_inv, abs_of_pos hσ, abs_of_pos (Real.exp_pos _)]
  have hre : |(hessHeat F σ b b').re| ≤ C * (σ * (1 + 2 * σ)) * Real.exp (m / 2 * σ) * E := by
    refine (Complex.abs_re_le_norm _).trans (h1.trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hμq hσ.le)) (by positivity)) hE
  calc σ⁻¹ * Real.exp (-(m * σ)) * |(hessHeat F σ b b').re|
      ≤ σ⁻¹ * Real.exp (-(m * σ)) * (C * (σ * (1 + 2 * σ)) * Real.exp (m / 2 * σ) * E) :=
        mul_le_mul_of_nonneg_left hre (by positivity)
    _ = C * E * ((1 + 2 * σ) * Real.exp (-(2 * (m / 4) * σ))) := by
        rw [show Real.exp (-(2 * (m / 4) * σ)) = Real.exp (-(m * σ)) * Real.exp (m / 2 * σ) by
          rw [← Real.exp_add]; ring_nf]
        field_simp
    _ ≤ C * E * ((1 + 2 / (m / 4)) * Real.exp (-(m / 4 * σ))) :=
        mul_le_mul_of_nonneg_left (one_add_two_mul_exp_le hσ.le (by positivity))
          (by positivity)
    _ = C * (1 + 2 / (m / 4)) * E * Real.exp (-(m / 4 * σ)) := by ring

omit [DecidableEq ι] in
theorem LinkFamily.continuousOn_properTimeIntegrand (m : ℝ) (b b' : LatticeLink (ι → ℤ) ι) :
    ContinuousOn (fun σ ↦ σ⁻¹ * Real.exp (-(m * σ)) * (hessHeat F σ b b').re)
      (Set.Ioi 0) := by
  refine ContinuousOn.mul (ContinuousOn.mul (continuousOn_inv₀.mono fun σ hσ ↦ ?_)
    (by fun_prop)) (Complex.continuous_re.comp (F.continuous_hessHeat b b')).continuousOn
  exact ne_of_gt hσ

/-- **The proper-time Hessian kernel decays exponentially**: under diagonal dominance at
`B = 0`, for every `m > 0` there are `δ > 0` and `C` with
`|K_m(b, b')| ≤ C e^{-δ(|x_b|₁ + |x_{b'}|₁)}`. -/
theorem LinkFamily.exists_abs_properTimeKernel_le {lam : ℝ}
    (hμ : (F.addScalar (-(lam : ℂ))).zeroNorm ≤ lam) {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ b b' : LatticeLink (ι → ℤ) ι,
      |F.properTimeKernel m b b'| ≤ C * Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) := by
  obtain ⟨δ, hδ, C, hC, hb⟩ := F.exists_abs_properTimeIntegrand_le hμ hm
  refine ⟨δ, hδ, C * (4 / m), by positivity, fun b b' ↦ ?_⟩
  set E := Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site)))
  have hint : MeasureTheory.IntegrableOn (fun σ : ℝ ↦ C * E * Real.exp (-(m / 4 * σ)))
      (Set.Ioi 0) := by
    have h0 : MeasureTheory.IntegrableOn (fun σ : ℝ ↦ C * E * Real.exp (-(m / 4) * σ))
        (Set.Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (show 0 < m / 4 by positivity)).const_mul (C * E)
    exact h0.congr_fun (fun σ _ ↦ by simp only [neg_mul]) measurableSet_Ioi
  rw [LinkFamily.properTimeKernel, abs_neg]
  calc |∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) * (hessHeat F σ b b').re|
      ≤ ∫ σ in Set.Ioi (0 : ℝ), C * E * Real.exp (-(m / 4 * σ)) := by
        rw [← Real.norm_eq_abs]
        refine MeasureTheory.norm_integral_le_of_norm_le hint ?_
        refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
          (Filter.Eventually.of_forall fun σ hσ ↦ ?_)
        rw [Real.norm_eq_abs]
        exact hb σ hσ b b'
    _ = C * E * (1 / (m / 4)) := by
        rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul (by positivity)]
    _ = C * (4 / m) * E := by field_simp

/-- **The proper-time transform of the coefficient along the constant curvature field is the
coefficient of the proper-time kernel**: under diagonal dominance at `B = 0`, for `m > 0`,
`-∫_0^∞ σ⁻¹ e^{-mσ} cf(Re hessHeat F σ, f) dσ = cf(K_m, f)`. -/
theorem LinkFamily.integral_cfCoeffD_hessHeat {lam : ℝ}
    (hμ : (F.addScalar (-(lam : ℂ))).zeroNorm ≤ lam) {m : ℝ} (hm : 0 < m) (f : ι → ι → ℝ) :
    -∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) *
        cfCoeffD (fun b b' ↦ (hessHeat F σ b b').re) f = cfCoeffD (F.properTimeKernel m) f := by
  obtain ⟨δ, hδ, C, hC, hb⟩ := F.exists_abs_properTimeIntegrand_le hμ hm
  set a := affineField f
  set Φ : ℝ := ∑ x, ∑ y, |f x y|
  have hΦ : 0 ≤ Φ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha (l : LatticeLink (ι → ℤ) ι) : |a l| ≤ Φ * (1 + oneNorm l.site) := by
    simpa using abs_affineField_le f l
  set P := LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι
  set E : P → ℝ := fun p ↦ Real.exp (-(δ * (oneNorm p.1.site + oneNorm p.2.site)))
  set G : P → ℝ → ℝ := fun p σ ↦
    σ⁻¹ * Real.exp (-(m * σ)) * (hessHeat F σ p.1 p.2).re * a p.1 * a p.2
  have hG (p : P) (σ : ℝ) (hσ : 0 < σ) :
      |G p σ| ≤ C * E p * |a p.1| * |a p.2| * Real.exp (-(m / 4 * σ)) := by
    simp only [G, abs_mul]
    have := hb σ hσ p.1 p.2
    rw [abs_mul, abs_mul] at this
    calc |σ⁻¹| * |Real.exp (-(m * σ))| * |(hessHeat F σ p.1 p.2).re| * |a p.1| * |a p.2|
        ≤ C * E p * Real.exp (-(m / 4 * σ)) * |a p.1| * |a p.2| := by
          gcongr
      _ = _ := by ring
  have hbint (p : P) : MeasureTheory.IntegrableOn
      (fun σ : ℝ ↦ C * E p * |a p.1| * |a p.2| * Real.exp (-(m / 4 * σ))) (Set.Ioi 0) := by
    have h0 : MeasureTheory.IntegrableOn
        (fun σ : ℝ ↦ C * E p * |a p.1| * |a p.2| * Real.exp (-(m / 4) * σ)) (Set.Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (show 0 < m / 4 by positivity)).const_mul _
    exact h0.congr_fun (fun σ _ ↦ by simp only [neg_mul]) measurableSet_Ioi
  have hGcont (p : P) : ContinuousOn (G p) (Set.Ioi 0) :=
    ((F.continuousOn_properTimeIntegrand m p.1 p.2).mul continuousOn_const).mul
      continuousOn_const
  have hGint (p : P) : MeasureTheory.IntegrableOn (G p) (Set.Ioi 0) := by
    refine MeasureTheory.Integrable.mono' (hbint p)
      ((hGcont p).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun σ hσ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hG p σ hσ
  have hGnorm (p : P) : ∫ σ in Set.Ioi (0 : ℝ), ‖G p σ‖ ≤
      C * E p * |a p.1| * |a p.2| * (4 / m) := by
    calc ∫ σ in Set.Ioi (0 : ℝ), ‖G p σ‖
        ≤ ∫ σ in Set.Ioi (0 : ℝ), C * E p * |a p.1| * |a p.2| * Real.exp (-(m / 4 * σ)) :=
          MeasureTheory.setIntegral_mono_on (hGint p).norm (hbint p) measurableSet_Ioi
            fun σ hσ ↦ by rw [Real.norm_eq_abs]; exact hG p σ hσ
      _ = C * E p * |a p.1| * |a p.2| * (1 / (m / 4)) := by
          rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul (by positivity)]
      _ = C * E p * |a p.1| * |a p.2| * (4 / m) := by field_simp
  have hEsum : MomentSummable fun b b' : LatticeLink (ι → ℤ) ι ↦
      Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) :=
    MomentSummable.of_abs_le_exp (C := 1) hδ fun b b' ↦ by
      rw [abs_of_pos (Real.exp_pos _), one_mul, neg_mul]
  have hsum : Summable fun p : P ↦ ∫ σ in Set.Ioi (0 : ℝ), ‖G p σ‖ := by
    refine Summable.of_nonneg_of_le (fun p ↦ MeasureTheory.integral_nonneg fun _ ↦
      norm_nonneg _) hGnorm ?_
    refine (hEsum.mul_left (C * Φ ^ 2 * (4 / m))).of_nonneg_of_le (fun p ↦ by positivity)
      fun p ↦ ?_
    have h1 := ha p.1
    have h2 := ha p.2
    have n1 := oneNorm_nonneg p.1.site
    have n2 := oneNorm_nonneg p.2.site
    have hEp : 0 ≤ E p := (Real.exp_pos _).le
    have hprod : |a p.1| * |a p.2| ≤ Φ ^ 2 * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 := by
      calc |a p.1| * |a p.2| ≤ (Φ * (1 + oneNorm p.1.site)) * (Φ * (1 + oneNorm p.2.site)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ ≤ Φ ^ 2 * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 := by
            have : (1 + oneNorm p.1.site) * (1 + oneNorm p.2.site) ≤
                (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 := by nlinarith
            calc Φ * (1 + oneNorm p.1.site) * (Φ * (1 + oneNorm p.2.site))
                = Φ ^ 2 * ((1 + oneNorm p.1.site) * (1 + oneNorm p.2.site)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    calc C * E p * |a p.1| * |a p.2| * (4 / m)
        = C * (4 / m) * E p * (|a p.1| * |a p.2|) := by ring
      _ ≤ C * (4 / m) * E p * (Φ ^ 2 * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = C * Φ ^ 2 * (4 / m) * (|E p| * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2) := by
          rw [abs_of_nonneg hEp]
          ring
  have hint := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) hGint hsum
  have hcf (σ : ℝ) : σ⁻¹ * Real.exp (-(m * σ)) * cfCoeffD (fun b b' ↦ (hessHeat F σ b b').re) f =
      1 / 2 * ∑' p : P, G p σ := by
    rw [cfCoeffD, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    simp only [G, a]
    ring
  have hKm (p : P) : ∫ σ in Set.Ioi (0 : ℝ), G p σ = -(F.properTimeKernel m p.1 p.2) * a p.1 *
      a p.2 := by
    simp only [G, LinkFamily.properTimeKernel, neg_neg]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
  simp_rw [hcf]
  rw [MeasureTheory.integral_const_mul, ← hint, cfCoeffD]
  simp_rw [hKm]
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun p ↦ ?_
  simp only [a]
  ring

/-- **The proper-time kernel of a covariant family annihilates the gradients of quadratic
growth**: under diagonal dominance at `B = 0`, `∑_{b'} K_m(b, b') (dλ)(b') = 0` when
`|dλ(l)| ≤ A (1 + |x_l|₁)²`. -/
theorem LinkFamily.IsCovariant.tsum_properTimeKernel_mul_linkGrad {q : ℝ}
    (hF : F.IsCovariant q) {lam : ℝ} (hμ : (F.addScalar (-(lam : ℂ))).zeroNorm ≤ lam) {m : ℝ}
    (hm : 0 < m) {A : ℝ} (g : (ι → ℤ) → ℝ)
    (hg : ∀ l, |linkGrad g l| ≤ A * (1 + oneNorm l.site) ^ 2) (b : LatticeLink (ι → ℤ) ι) :
    Summable (fun b' ↦ F.properTimeKernel m b b' * linkGrad g b') ∧
      ∑' b', F.properTimeKernel m b b' * linkGrad g b' = 0 := by
  obtain ⟨δ, hδ, C, hC, hb⟩ := F.exists_abs_properTimeIntegrand_le hμ hm
  obtain ⟨R, Γ, hR, hΓ0, hv, hγ, hΓ⟩ := F.exists_bounds
  set G : LatticeLink (ι → ℤ) ι → ℝ → ℝ := fun b' σ ↦
    σ⁻¹ * Real.exp (-(m * σ)) * (hessHeat F σ b b').re * linkGrad g b'
  set E : LatticeLink (ι → ℤ) ι → ℝ := fun b' ↦
    Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site)))
  have hG (b' : LatticeLink (ι → ℤ) ι) (σ : ℝ) (hσ : 0 < σ) :
      |G b' σ| ≤ C * E b' * |linkGrad g b'| * Real.exp (-(m / 4 * σ)) := by
    simp only [G]
    rw [abs_mul]
    calc |σ⁻¹ * Real.exp (-(m * σ)) * (hessHeat F σ b b').re| * |linkGrad g b'|
        ≤ C * E b' * Real.exp (-(m / 4 * σ)) * |linkGrad g b'| :=
          mul_le_mul_of_nonneg_right (hb σ hσ b b') (abs_nonneg _)
      _ = _ := by ring
  have hbint (b' : LatticeLink (ι → ℤ) ι) : MeasureTheory.IntegrableOn
      (fun σ : ℝ ↦ C * E b' * |linkGrad g b'| * Real.exp (-(m / 4 * σ))) (Set.Ioi 0) := by
    have h0 : MeasureTheory.IntegrableOn
        (fun σ : ℝ ↦ C * E b' * |linkGrad g b'| * Real.exp (-(m / 4) * σ)) (Set.Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (show 0 < m / 4 by positivity)).const_mul _
    exact h0.congr_fun (fun σ _ ↦ by simp only [neg_mul]) measurableSet_Ioi
  have hGint (b' : LatticeLink (ι → ℤ) ι) : MeasureTheory.IntegrableOn (G b') (Set.Ioi 0) := by
    refine MeasureTheory.Integrable.mono' (hbint b')
      (((F.continuousOn_properTimeIntegrand m b b').mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioi) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun σ hσ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hG b' σ hσ
  have hGnorm (b' : LatticeLink (ι → ℤ) ι) : ∫ σ in Set.Ioi (0 : ℝ), ‖G b' σ‖ ≤
      C * (4 / m) * |A| * ((1 + oneNorm b'.site) ^ 2 * Real.exp (-δ * oneNorm b'.site)) := by
    have hE : E b' ≤ Real.exp (-δ * oneNorm b'.site) := by
      refine Real.exp_le_exp.2 ?_
      have := oneNorm_nonneg b.site
      nlinarith
    have hgb : |linkGrad g b'| ≤ |A| * (1 + oneNorm b'.site) ^ 2 :=
      (hg b').trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
    calc ∫ σ in Set.Ioi (0 : ℝ), ‖G b' σ‖
        ≤ ∫ σ in Set.Ioi (0 : ℝ), C * E b' * |linkGrad g b'| * Real.exp (-(m / 4 * σ)) :=
          MeasureTheory.setIntegral_mono_on (hGint b').norm (hbint b') measurableSet_Ioi
            fun σ hσ ↦ by rw [Real.norm_eq_abs]; exact hG b' σ hσ
      _ = C * E b' * |linkGrad g b'| * (1 / (m / 4)) := by
          rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul (by positivity)]
      _ = C * (4 / m) * (E b' * |linkGrad g b'|) := by field_simp
      _ ≤ C * (4 / m) * (Real.exp (-δ * oneNorm b'.site) * (|A| * (1 + oneNorm b'.site) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hE hgb (abs_nonneg _) (Real.exp_pos _).le)
            (by positivity)
      _ = _ := by ring
  have hsum : Summable fun b' ↦ ∫ σ in Set.Ioi (0 : ℝ), ‖G b' σ‖ := by
    refine Summable.of_nonneg_of_le (fun b' ↦ MeasureTheory.integral_nonneg fun _ ↦
      norm_nonneg _) hGnorm ?_
    refine ((summable_exp_neg_mul_oneNorm_site (ι := ι) (half_pos hδ)).mul_left
      (C * (4 / m) * |A| * (1 + 4 / δ) ^ 2)).of_nonneg_of_le (fun b' ↦ by positivity)
      fun b' ↦ ?_
    calc C * (4 / m) * |A| * ((1 + oneNorm b'.site) ^ 2 * Real.exp (-δ * oneNorm b'.site))
        ≤ C * (4 / m) * |A| * ((1 + 4 / δ) ^ 2 * Real.exp (-(δ / 2) * oneNorm b'.site)) :=
          mul_le_mul_of_nonneg_left (one_add_sq_mul_exp_neg_le hδ (oneNorm_nonneg _))
            (by positivity)
      _ = _ := by ring
  have hint := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) hGint hsum
  have hzero (σ : ℝ) : ∑' b', G b' σ = 0 := by
    simp only [G]
    rw [tsum_congr fun b' ↦ show σ⁻¹ * Real.exp (-(m * σ)) * (hessHeat F σ b b').re *
        linkGrad g b' = σ⁻¹ * Real.exp (-(m * σ)) * ((hessHeat F σ b b').re * linkGrad g b') by
      ring, tsum_mul_left, LatticeGauge.tsum_re_hessHeat_mul_linkGrad hF hR hv hγ hΓ0 hΓ g hg σ b,
      mul_zero]
  have hGK (b' : LatticeLink (ι → ℤ) ι) :
      ∫ σ in Set.Ioi (0 : ℝ), G b' σ = -(F.properTimeKernel m b b' * linkGrad g b') := by
    simp only [G, LinkFamily.properTimeKernel, neg_mul, neg_neg]
    rw [MeasureTheory.integral_mul_const]
  have hS : Summable fun b' ↦ ∫ σ in Set.Ioi (0 : ℝ), G b' σ :=
    Summable.of_norm_bounded hsum fun b' ↦ MeasureTheory.norm_integral_le_integral_norm _
  simp_rw [hzero, MeasureTheory.integral_zero, hGK] at hint
  simp_rw [hGK] at hS
  refine ⟨hS.neg.congr fun b' ↦ neg_neg _, ?_⟩
  rw [tsum_neg] at hint
  exact neg_eq_zero.1 hint

end Heat

end LatticeGauge
