/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HeatHessianKernel

/-!
# Uniform bounds for the heat Hessian kernel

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

theorem siteOpL_apply (B : LatticeLink (ι → ℤ) ι → ℝ) (c : (ι → ℤ) → n → ℂ) :
    F.siteOpL B c = F.siteOp B c := rfl

theorem pointedTrace_eq_siteOpL_pow (B : LatticeLink (ι → ℤ) ι → ℝ) (N : ℕ) :
    F.pointedTrace B N =
      ∑ j, ((F.siteOpL B ^ N) (fun y ↦ if y = 0 then Pi.single j 1 else 0)) 0 j := by
  rw [← sum_siteOp_iterate_apply_single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Module.End.pow_apply]
  rfl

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
    F.wordWeight y (fun j y m ↦ Q j y m * Q' j y m) w = F.wordWeight y Q w * F.wordWeight y Q' w := by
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
  fun y m ↦ (((F.γ m).mapDomain (linkShift y)) b : ℂ)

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
noncomputable def lmulMat (A : Matrix n n ℂ) : ((ι → ℤ) →₀ Matrix n n ℂ) →+ ((ι → ℤ) →₀ Matrix n n ℂ) :=
  Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft A)

theorem lmulMat_apply (A : Matrix n n ℂ) (k : (ι → ℤ) →₀ Matrix n n ℂ) (u : ι → ℤ) :
    lmulMat A k u = A * k u := by
  simp [lmulMat]

theorem lmulMat_single (A : Matrix n n ℂ) (u : ι → ℤ) (X : Matrix n n ℂ) :
    lmulMat A (Finsupp.single u X) = Finsupp.single u (A * X) := by
  simp [lmulMat]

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
  simp only [wordWeight, wordProd, Fin.cons_zero, Fin.tail_cons, sub_sub, smul_mul_smul_comm,
    smul_smul]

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
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, lmulMat_apply, Finset.sum_mul]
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

/-- **The `ℓ¹` norm of the operator at `B = 0`**: `∑_v ‖∑_{v_m = v} M_m‖`, the monomials of equal
displacement combined. -/
noncomputable def zeroNorm : ℝ :=
  ∑ v ∈ univ.image F.v, ‖∑ m ∈ univ.filter (fun m ↦ F.v m = v), F.M m‖

/-- The reduced kernel `∑_m δ_{v_m} M_m` of the operator at `B = 0`. -/
noncomputable def zeroKernel : (ι → ℤ) →₀ Matrix n n ℂ :=
  ∑ m, Finsupp.single (F.v m) (F.M m)

theorem zeroKernel_apply (v : ι → ℤ) :
    F.zeroKernel v = ∑ m ∈ univ.filter (fun m ↦ F.v m = v), F.M m := by
  simp only [zeroKernel, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_filter]

theorem zeroNorm_eq_l1 : F.zeroNorm = l1 F.zeroKernel := by
  rw [zeroNorm, l1_eq_sum_of_subset (k := F.zeroKernel) (S := univ.image F.v) ?_]
  · exact Finset.sum_congr rfl fun v _ ↦ by rw [zeroKernel_apply]
  · intro v hv
    rw [Finsupp.mem_support_iff, zeroKernel_apply] at hv
    obtain ⟨m, hm, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, (Finset.mem_filter.1 hm).2⟩

theorem zeroKernel_eq_affineFamily (a : LatticeLink (ι → ℤ) ι → ℝ) :
    F.zeroKernel = affineFamily F a 0 := by
  simp [zeroKernel, affineFamily]

theorem pathSum_apply_zero_trace {N : ℕ} (Q : Fin N → (ι → ℤ) → K → ℂ) :
    ((F.pathSum 0 Q) 0).trace = ∑ w : Fin N → K,
      if wordSum F.v w = 0 then F.wordWeight 0 Q w * (wordProd F.M w).trace else 0 := by
  simp only [pathSum, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply,
    zero_sub, neg_eq_zero, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · rw [Matrix.trace_smul, smul_eq_mul]
  · simp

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

/-- **The sharp bound of the pointed Hessian kernel**: with `A = (Γ + Γ²) ∑_m ‖M_m‖` and
`μ = zeroNorm F` the `ℓ¹` norm of the operator at `B = 0`,
`‖hessN F N b b'‖ ≤ n N² (A² + A μ + A) μ^{N-2}`: the unweighted letters of the words combine into
the operator at `B = 0`. -/
theorem norm_hessN_le_zeroNorm {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (N : ℕ)
    (b b' : LatticeLink (ι → ℤ) ι) :
    ‖F.hessN N b b'‖ ≤ Fintype.card n * N ^ 2 *
      (((Γ + Γ ^ 2) * ∑ m, ‖F.M m‖) ^ 2 + (Γ + Γ ^ 2) * (∑ m, ‖F.M m‖) * F.zeroNorm +
        (Γ + Γ ^ 2) * ∑ m, ‖F.M m‖) * F.zeroNorm ^ (N - 2) := by
  classical
  set A := (Γ + Γ ^ 2) * ∑ m, ‖F.M m‖ with hAdef
  have hA : 0 ≤ A := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hμ : 0 ≤ F.zeroNorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hg (b₀ : LatticeLink (ι → ℤ) ι) (y : ι → ℤ) (m : K) : ‖F.chainWeight b₀ y m‖ ≤ Γ := by
    rw [chainWeight, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_apply_le_chainL1 _ _).trans (by rw [chainL1_mapDomain_linkShift]; exact hΓ m)
  have hterm (k l : Fin N) : ‖((F.pathSum 0 (fun j y m ↦ posWeight k (F.chainWeight b) j y m *
      posWeight l (F.chainWeight b') j y m)) 0).trace‖ ≤
      Fintype.card n * ((A ^ 2 + A * F.zeroNorm + A) * F.zeroNorm ^ (N - 2)) := by
    refine (norm_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine (norm_apply_le_l1 _ _).trans ((F.l1_pathSum_le _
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
  rw [hessN_eq_sum_pathSum, norm_neg]
  calc ‖∑ k : Fin N, ∑ l : Fin N, ((F.pathSum 0 (fun j y m ↦ posWeight k (F.chainWeight b) j y m *
        posWeight l (F.chainWeight b') j y m)) 0).trace‖
      ≤ ∑ k : Fin N, ∑ l : Fin N,
          Fintype.card n * ((A ^ 2 + A * F.zeroNorm + A) * F.zeroNorm ^ (N - 2)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun l _ ↦ hterm k l))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end LinkFamily

end LatticeGauge
