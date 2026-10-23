/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusFamily
public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetHessian

/-!
# The Hessian of the torus determinant of a local family

For a local family `F` on the torus `(ℤ/M)^ι` and a constant `c`, the functional
`B ↦ log |det (c + T_B)|` of the real link fields `B` of the torus (`T_B = LinkFamily.torusOp`):

* `LinkFamily.torusResolventKernel F c b b' = tr (A⁻¹ ∂_b∂_{b'} T) - tr (A⁻¹ ∂_{b'} T A⁻¹ ∂_b T)`,
  `A = c + T_0`: the resolvent form of the Hessian at `B = 0`;
* `LinkFamily.hasDerivAt_deriv_log_det_torusOp`: **it is the Hessian at `B = 0` of
  `log |det (c + T_B)|`** in the directions `δ_b`, `δ_{b'}` (real part), whenever `c + T_0` is
  invertible;
* `LinkFamily.hasSum_torusHessN`: **the logarithmic series**: if the row sums of `T_0` are at most
  `r < |c|`, then `∑_N (-1)^{N+1}/(N c^N) torusHessN F N b b' = torusResolventKernel F c b b'`;
* `LinkFamily.torusResolventKernel_addScalar`: the scalar shift `(F - λ, c + λ)` leaves the
  kernel unchanged, and `LinkFamily.sum_norm_torusOp_addScalar_zero_le`: **for a family whose
  operator at `B = 0` is the lattice Laplacian, `T_0 - 2d` has row sums at most `2d`** (diagonal
  dominance on the torus), so the series converges for `c = 2d + m`, `m > 0`.
-/

@[expose] public section

open Complex Finset MagneticKernel Filter Topology
open scoped Matrix

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

/-! ### The weighted torus operators -/

/-- **The torus operator with weights** `f(y, m)` on the monomials:
`(T^f_B)_{(y,i),(y',j)} = ∑_{m : y' = y - π v_m} f(y, m) e^{i⟨γ_m(· - y), B⟩} (M_m)_{ij}`; the
derivatives of `T_B` in the link field are weighted torus operators. -/
noncomputable def torusOpW (f : (ι → ZMod M) → K → ℂ) (B : LatticeLink (ι → ZMod M) ι → ℂ) :
    Matrix ((ι → ZMod M) × n) ((ι → ZMod M) × n) ℂ :=
  Matrix.of fun p p' ↦ ∑ m, if p'.1 = p.1 - torusProj M (F.v m) then
    f p.1 m * exp (I * torusPair (torusPush M p.1 (F.γ m)) B) * F.M m p.2 p'.2 else 0

omit [Fintype n] [DecidableEq n] in
theorem torusOp_eq_torusOpW (B : LatticeLink (ι → ZMod M) ι → ℂ) :
    F.torusOp B = F.torusOpW (fun _ _ ↦ 1) B := by
  ext p p'
  simp [torusOp, torusOpW]

omit [DecidableEq n] [Fintype n] in
/-- The derivative of a weighted torus operator along `z ↦ z δ_b + z' δ_{b'}`. -/
theorem hasDerivAt_torusOpW_fst [Finite n] (f : (ι → ZMod M) → K → ℂ)
    (b b' : LatticeLink (ι → ZMod M) ι) (z z' : ℂ) :
    HasDerivAt (fun w ↦ F.torusOpW f (Pi.single b w + Pi.single b' z'))
      (F.torusOpW (fun y m ↦ f y m * (I * torusPush M y (F.γ m) b))
        (Pi.single b z + Pi.single b' z')) z := by
  have := Fintype.ofFinite n
  refine hasDerivAt_pi.2 fun p ↦ hasDerivAt_pi.2 fun p' ↦ ?_
  simp only [torusOpW, Matrix.of_apply, torusPair_single_add_single]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  split_ifs
  · have h1 : HasDerivAt (fun w : ℂ ↦ I * ((torusPush M p.1 (F.γ m) b : ℂ) * w +
        (torusPush M p.1 (F.γ m) b' : ℂ) * z')) (I * (torusPush M p.1 (F.γ m) b : ℂ)) z := by
      simpa using (((hasDerivAt_id z).const_mul (torusPush M p.1 (F.γ m) b : ℂ)).add_const
        ((torusPush M p.1 (F.γ m) b' : ℂ) * z')).const_mul I
    convert (h1.cexp.const_mul (f p.1 m)).mul_const (F.M m p.2 p'.2) using 1
    ring
  · exact hasDerivAt_const _ _

omit [DecidableEq n] [Fintype n] in
/-- The derivative of a weighted torus operator along `z' ↦ z δ_b + z' δ_{b'}`. -/
theorem hasDerivAt_torusOpW_snd [Finite n] (f : (ι → ZMod M) → K → ℂ)
    (b b' : LatticeLink (ι → ZMod M) ι) (z z' : ℂ) :
    HasDerivAt (fun w ↦ F.torusOpW f (Pi.single b z + Pi.single b' w))
      (F.torusOpW (fun y m ↦ f y m * (I * torusPush M y (F.γ m) b'))
        (Pi.single b z + Pi.single b' z')) z' := by
  have := Fintype.ofFinite n
  refine hasDerivAt_pi.2 fun p ↦ hasDerivAt_pi.2 fun p' ↦ ?_
  simp only [torusOpW, Matrix.of_apply, torusPair_single_add_single]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  split_ifs
  · have h1 : HasDerivAt (fun w : ℂ ↦ I * ((torusPush M p.1 (F.γ m) b : ℂ) * z +
        (torusPush M p.1 (F.γ m) b' : ℂ) * w)) (I * (torusPush M p.1 (F.γ m) b' : ℂ)) z' := by
      simpa using (((hasDerivAt_id z').const_mul (torusPush M p.1 (F.γ m) b' : ℂ)).const_add
        ((torusPush M p.1 (F.γ m) b : ℂ) * z)).const_mul I
    convert (h1.cexp.const_mul (f p.1 m)).mul_const (F.M m p.2 p'.2) using 1
    ring
  · exact hasDerivAt_const _ _

/-! ### The resolvent kernel -/

/-- **The Hessian of `log det (c + T_B)` at `B = 0` in resolvent form**:
`tr (A⁻¹ ∂_b∂_{b'} T) - tr (A⁻¹ ∂_{b'} T A⁻¹ ∂_b T)`, `A = c + T_0`. -/
noncomputable def torusResolventKernel (c : ℂ) (b b' : LatticeLink (ι → ZMod M) ι) : ℂ :=
  ((c • 1 + F.torusOp 0)⁻¹ * F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b *
      (I * torusPush M y (F.γ m) b')) 0).trace -
    ((c • 1 + F.torusOp 0)⁻¹ * F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b') 0 *
      (c • 1 + F.torusOp 0)⁻¹ * F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b) 0).trace

omit [NeZero M] in
theorem single_add_single_zero (b b' : LatticeLink (ι → ZMod M) ι) :
    (Pi.single b (0 : ℂ) + Pi.single b' 0 : LatticeLink (ι → ZMod M) ι → ℂ) = 0 := by
  simp

omit [DecidableEq n] [Fintype n] in
/-- The four matrix curves of the Hessian of the torus determinant. -/
theorem torusOp_derivs [Finite n] (b b' : LatticeLink (ι → ZMod M) ι) :
    (∀ z', HasDerivAt (fun z ↦ F.torusOp (Pi.single b z + Pi.single b' z'))
      (F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b) (Pi.single b 0 + Pi.single b' z')) 0) ∧
    HasDerivAt (fun z' ↦ F.torusOp (Pi.single b 0 + Pi.single b' z'))
      (F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b') 0) 0 ∧
    HasDerivAt (fun z' ↦ F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b)
      (Pi.single b 0 + Pi.single b' z'))
      (F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b * (I * torusPush M y (F.γ m) b')) 0)
      0 := by
  refine ⟨fun z' ↦ ?_, ?_, ?_⟩
  · simp_rw [torusOp_eq_torusOpW]
    simpa using F.hasDerivAt_torusOpW_fst (fun _ _ ↦ 1) b b' 0 z'
  · simp_rw [torusOp_eq_torusOpW]
    simpa using F.hasDerivAt_torusOpW_snd (fun _ _ ↦ 1) b b' 0 0
  · simpa using F.hasDerivAt_torusOpW_snd (fun y m ↦ I * torusPush M y (F.γ m) b) b b' 0 0

/-- **The Hessian of the torus determinant**: if `c + T_0` is invertible, the real function
`(t, t') ↦ log |det (c + T_{t δ_b + t' δ_{b'}})|` has mixed second derivative
`Re (torusResolventKernel F c b b')` at `0`. -/
theorem hasDerivAt_deriv_log_det_torusOp {c : ℂ}
    (hc : (c • 1 + F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ)).det ≠ 0)
    (b b' : LatticeLink (ι → ZMod M) ι) :
    HasDerivAt (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ Real.log ‖(c • 1 + F.torusOp
      (fun l ↦ ((Pi.single b t + Pi.single b' t' : LatticeLink (ι → ZMod M) ι → ℝ) l : ℂ))).det‖)
      0) (F.torusResolventKernel c b b').re 0 := by
  obtain ⟨h1, h2, h3⟩ := F.torusOp_derivs b b'
  set X : ℂ → ℂ → Matrix ((ι → ZMod M) × n) ((ι → ZMod M) × n) ℂ :=
    fun z z' ↦ F.torusOp (Pi.single b z + Pi.single b' z')
  have hX0 : X 0 0 = F.torusOp 0 := by simp [X]
  set d := (c • 1 + F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ)).det
  obtain ⟨hu, hu1⟩ := Complex.star_div_norm_mul_mem_slitPlane hc
  set u := star d / (‖d‖ : ℂ)
  have hud : u * (c • 1 + X 0 0).det ∈ Complex.slitPlane := by rwa [hX0]
  have hH := hasDerivAt_deriv_log_det (X := X) h1 h2 h3 hud
  have hd := eventually_differentiableAt_log_det h1 h2 hud
  have hre := hasDerivAt_deriv_re_of_complex hd hH
  have hval : ((c • 1 + X 0 0)⁻¹ *
      F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b * (I * torusPush M y (F.γ m) b')) 0).trace
      - ((c • 1 + X 0 0)⁻¹ * F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b') 0 *
        (c • 1 + X 0 0)⁻¹ *
          F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b) (Pi.single b 0 + Pi.single b' 0)
          ).trace = F.torusResolventKernel c b b' := by
    rw [hX0, single_add_single_zero, torusResolventKernel]
  rw [hval] at hre
  have e (t t' : ℝ) :
      (fun l ↦ ((Pi.single b t + Pi.single b' t' : LatticeLink (ι → ZMod M) ι → ℝ) l : ℂ)) =
        Pi.single b (t : ℂ) + Pi.single b' (t' : ℂ) := by
    funext l
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp
  refine hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t' ↦ ?_)
  change deriv _ 0 = deriv _ 0
  congr 1
  funext t
  rw [e t t', Complex.log_re, norm_mul, hu1, one_mul]

/-- **The logarithmic series of the torus Hessian**: if the row sums of `T_0` are at most
`r < |c|`, then `∑_N (-1)^{N+1}/(N c^N) torusHessN F N b b' = torusResolventKernel F c b b'`. -/
theorem hasSum_torusHessN {c : ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hrow : ∀ p, ∑ p', ‖F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ) p p'‖ ≤ r) (hr : r < ‖c‖)
    (b b' : LatticeLink (ι → ZMod M) ι) :
    HasSum (fun N : ℕ ↦ (-1) ^ (N + 1) / (N * c ^ N) * F.torusHessN N b b')
      (F.torusResolventKernel c b b') := by
  obtain ⟨h1, h2, h3⟩ := F.torusOp_derivs b b'
  set X : ℂ → ℂ → Matrix ((ι → ZMod M) × n) ((ι → ZMod M) × n) ℂ :=
    fun z z' ↦ F.torusOp (Pi.single b z + Pi.single b' z')
  have hX0 : X 0 0 = F.torusOp 0 := by simp [X]
  have hQ (N : ℕ) := hasDerivAt_deriv_matrix_trace_pow (X := X) h1 h2 h3 N
  have hT (N : ℕ) := F.hasDerivAt_deriv_trace_torusOp_pow N b b'
  have heq (N : ℕ) := (hQ N).unique (hT N)
  have hS := Matrix.hasSum_logDet_hessian (X₀ := F.torusOp 0)
    (X₁ := F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b) 0)
    (X₁' := F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b') 0)
    (X₂ := F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) b * (I * torusPush M y (F.γ m) b')) 0)
    (c := c) hr0 hrow hr
  rw [torusResolventKernel]
  convert hS using 2 with N
  rw [← heq N, hX0, single_add_single_zero]

/-! ### The scalar shift and diagonal dominance -/

omit [Fintype n] in
theorem torusOp_addScalar (z : ℂ) (B : LatticeLink (ι → ZMod M) ι → ℂ) :
    (F.addScalar z).torusOp B = z • 1 + F.torusOp B := by
  ext p p'
  rw [Matrix.add_apply, Matrix.smul_apply, torusOp_apply, torusOp_apply, Fintype.sum_option]
  congr 1
  obtain ⟨y, i⟩ := p
  obtain ⟨y', j⟩ := p'
  by_cases hy : y' = y
  · subst hy
    by_cases hij : i = j
    · subst hij
      simp [addScalar, torusProj_zero]
    · simp [addScalar, torusProj_zero, hij]
  · have hy' : y ≠ y' := Ne.symm hy
    simp [addScalar, torusProj_zero, hy, hy']

omit [Fintype n] in
theorem torusOpW_addScalar (z : ℂ) {f : (ι → ZMod M) → Option K → ℂ} (hf : ∀ y, f y none = 0)
    (B : LatticeLink (ι → ZMod M) ι → ℂ) :
    (F.addScalar z).torusOpW f B = F.torusOpW (fun y m ↦ f y (some m)) B := by
  ext p p'
  rw [torusOpW, torusOpW, Matrix.of_apply, Matrix.of_apply, Fintype.sum_option]
  simp only [hf, zero_mul, ite_self, zero_add]
  rfl

/-- **The scalar shift leaves the resolvent kernel unchanged**:
`torusResolventKernel (F - λ) (c + λ) = torusResolventKernel F c`. -/
theorem torusResolventKernel_addScalar (lam c : ℂ) (b b' : LatticeLink (ι → ZMod M) ι) :
    (F.addScalar (-lam)).torusResolventKernel (c + lam) b b' = F.torusResolventKernel c b b' := by
  have hA : (c + lam) • (1 : Matrix ((ι → ZMod M) × n) _ ℂ) + (F.addScalar (-lam)).torusOp 0 =
      c • 1 + F.torusOp 0 := by
    rw [torusOp_addScalar, ← add_assoc, ← add_smul, add_neg_cancel_right]
  have hw (g : (ι → ZMod M) → (LatticeLink (ι → ℤ) ι →₀ ℝ) → ℂ) (hg : ∀ y, g y 0 = 0) :
      (F.addScalar (-lam)).torusOpW (fun y o ↦ g y ((F.addScalar (-lam)).γ o)) 0 =
        F.torusOpW (fun y m ↦ g y (F.γ m)) 0 :=
    F.torusOpW_addScalar (-lam) (fun y ↦ hg y) 0
  rw [torusResolventKernel, torusResolventKernel, hA,
    hw (fun y γ ↦ I * torusPush M y γ b * (I * torusPush M y γ b')) (fun y ↦ by simp),
    hw (fun y γ ↦ I * torusPush M y γ b') (fun y ↦ by simp),
    hw (fun y γ ↦ I * torusPush M y γ b) (fun y ↦ by simp)]

omit [DecidableEq n] in
/-- **The row sums of the torus operator at `B = 0`** are bounded by the row sums of the reduced
kernel `∑_m δ_{v_m} M_m` (`zeroKernel`). -/
theorem sum_norm_torusOp_zero_le (p : (ι → ZMod M) × n) :
    ∑ p', ‖F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ) p p'‖ ≤
      ∑ v ∈ univ.image F.v, ∑ j, ‖F.zeroKernel v p.2 j‖ := by
  classical
  have hval (p' : (ι → ZMod M) × n) : F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ) p p' =
      ∑ v ∈ univ.image F.v, if p'.1 = p.1 - torusProj M v then F.zeroKernel v p.2 p'.2
        else 0 := by
    rw [torusOp_apply, ← Finset.sum_fiberwise_of_maps_to (g := F.v)
      (fun m _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ m))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [zeroKernel_apply, Matrix.sum_apply, torusPair_zero_right, mul_zero,
      Complex.exp_zero, one_mul]
    split_ifs with h
    · exact Finset.sum_congr rfl fun m hm ↦
        ite_eq_left (by rwa [(Finset.mem_filter.1 hm).2])
    · exact Finset.sum_eq_zero fun m hm ↦
        ite_eq_right (by rwa [(Finset.mem_filter.1 hm).2])
  calc ∑ p', ‖F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ) p p'‖
      ≤ ∑ p' : (ι → ZMod M) × n, ∑ v ∈ univ.image F.v,
          (if p'.1 = p.1 - torusProj M v then ‖F.zeroKernel v p.2 p'.2‖ else 0) := by
        refine Finset.sum_le_sum fun p' _ ↦ ?_
        rw [hval]
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun v _ ↦ ?_))
        split_ifs <;> simp
    _ = ∑ v ∈ univ.image F.v, ∑ j, ‖F.zeroKernel v p.2 j‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp

theorem sum_norm_laplaceKernel_sub_le (S : Finset (ι → ℤ)) (i : n) :
    ∑ v ∈ S, ∑ j, ‖(laplaceKernel ι n - (((2 * Fintype.card ι : ℕ) : ℝ) : ℂ) •
      Finsupp.single 0 1 : (ι → ℤ) →₀ Matrix n n ℂ) v i j‖ ≤ 2 * Fintype.card ι := by
  classical
  have e : laplaceKernel ι n - (((2 * Fintype.card ι : ℕ) : ℝ) : ℂ) • Finsupp.single 0 1 =
      -∑ μ, (Finsupp.single (Pi.single μ 1) 1 + Finsupp.single (-Pi.single μ 1) 1) := by
    rw [laplaceKernel, Complex.ofReal_natCast]
    exact sub_sub_cancel_left _ _
  have hterm (a v : ι → ℤ) :
      ∑ j, ‖(Finsupp.single a (1 : Matrix n n ℂ)) v i j‖ = if a = v then 1 else 0 := by
    have h1 (x : n) : ‖(1 : Matrix n n ℂ) i x‖ = if i = x then 1 else 0 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    rw [Finsupp.single_apply]
    split_ifs <;> simp [h1]
  have hv (v : ι → ℤ) : ∑ j, ‖(laplaceKernel ι n - (((2 * Fintype.card ι : ℕ) : ℝ) : ℂ) •
      Finsupp.single 0 1 : (ι → ℤ) →₀ Matrix n n ℂ) v i j‖ ≤
        ∑ μ, ((if Pi.single μ 1 = v then (1 : ℝ) else 0) +
          (if -Pi.single μ 1 = v then 1 else 0)) := by
    rw [e]
    simp only [Finsupp.neg_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.add_apply,
      Matrix.neg_apply, Matrix.sum_apply, Matrix.add_apply, norm_neg]
    calc ∑ j, ‖∑ μ, ((Finsupp.single (Pi.single μ 1) (1 : Matrix n n ℂ)) v i j +
          (Finsupp.single (-Pi.single μ 1) (1 : Matrix n n ℂ)) v i j)‖
        ≤ ∑ j, ∑ μ, (‖(Finsupp.single (Pi.single μ 1) (1 : Matrix n n ℂ)) v i j‖ +
            ‖(Finsupp.single (-Pi.single μ 1) (1 : Matrix n n ℂ)) v i j‖) :=
          Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun μ _ ↦ norm_add_le _ _)
      _ = _ := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_add_distrib, hterm]
  calc _ ≤ ∑ v ∈ S, ∑ μ, ((if Pi.single μ 1 = v then (1 : ℝ) else 0) +
          (if -Pi.single μ 1 = v then 1 else 0)) := Finset.sum_le_sum fun v _ ↦ hv v
    _ = ∑ μ, ((∑ v ∈ S, if Pi.single μ 1 = v then (1 : ℝ) else 0) +
          ∑ v ∈ S, if -Pi.single μ 1 = v then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib]
    _ ≤ ∑ _μ : ι, ((1 : ℝ) + 1) := by
        refine Finset.sum_le_sum fun μ _ ↦ add_le_add ?_ ?_ <;>
        · rw [Finset.sum_ite_eq]
          split_ifs <;> norm_num
    _ = 2 * Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Diagonal dominance on the torus**: for a family whose operator at `B = 0` is the lattice
Laplacian, `T_0 - 2d` has row sums at most `2d`. -/
theorem sum_norm_torusOp_addScalar_zero_le (hF : F.zeroKernel = laplaceKernel ι n)
    (p : (ι → ZMod M) × n) :
    ∑ p', ‖(F.addScalar (-(latticeShift ι : ℂ))).torusOp
      (0 : LatticeLink (ι → ZMod M) ι → ℂ) p p'‖ ≤ latticeShift ι := by
  refine ((F.addScalar _).sum_norm_torusOp_zero_le p).trans ?_
  rw [LinkFamily.zeroKernel_addScalar, hF]
  have e : laplaceKernel ι n + Finsupp.single 0 (-(latticeShift ι : ℂ) • (1 : Matrix n n ℂ)) =
      laplaceKernel ι n - (((2 * Fintype.card ι : ℕ) : ℝ) : ℂ) • Finsupp.single 0 1 := by
    rw [Finsupp.smul_single, neg_smul, Finsupp.single_neg, ← sub_eq_add_neg]
  rw [e]
  exact (sum_norm_laplaceKernel_sub_le _ p.2).trans (by rw [latticeShift]; push_cast; exact le_rfl)

/-- **The Hessian of the torus determinant of a Laplacian-type family**: for a family whose
operator at `B = 0` is the lattice Laplacian and `m > 0`, the Hessian at `B = 0` of
`log |det (m + T_B)|` is `Re (torusResolventKernel F m)`, and it is the logarithmic series of the
torus Hessians of `T - 2d` with `c = 2d + m`. -/
theorem hasDerivAt_deriv_log_det_torusOp_of_laplace (hF : F.zeroKernel = laplaceKernel ι n)
    {m : ℝ} (hm : 0 < m) (b b' : LatticeLink (ι → ZMod M) ι) :
    HasDerivAt (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ Real.log ‖((m : ℂ) • 1 + F.torusOp
      (fun l ↦ ((Pi.single b t + Pi.single b' t' : LatticeLink (ι → ZMod M) ι → ℝ) l : ℂ))).det‖)
      0) (F.torusResolventKernel m b b').re 0 ∧
    HasSum (fun N : ℕ ↦ (-1) ^ (N + 1) / (N * ((m + latticeShift ι : ℝ) : ℂ) ^ N) *
      (F.addScalar (-(latticeShift ι : ℂ))).torusHessN N b b') (F.torusResolventKernel m b b') := by
  have hrow := F.sum_norm_torusOp_addScalar_zero_le (M := M) hF
  have hL : 0 ≤ latticeShift ι := by positivity
  have hc : latticeShift ι < ‖((m + latticeShift ι : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hK : (F.addScalar (-(latticeShift ι : ℂ))).torusResolventKernel
      ((m + latticeShift ι : ℝ) : ℂ) b b' = F.torusResolventKernel m b b' := by
    push_cast
    exact F.torusResolventKernel_addScalar _ _ b b'
  have hA (B : LatticeLink (ι → ZMod M) ι → ℂ) :
      ((m + latticeShift ι : ℝ) : ℂ) • 1 + (F.addScalar (-(latticeShift ι : ℂ))).torusOp B =
        (m : ℂ) • 1 + F.torusOp B := by
    rw [torusOp_addScalar, ← add_assoc, ← add_smul,
      show ((m + latticeShift ι : ℝ) : ℂ) + -(latticeShift ι : ℂ) = (m : ℂ) by push_cast; ring]
  refine ⟨?_, by
    rw [← hK]
    exact (F.addScalar (-(latticeShift ι : ℂ))).hasSum_torusHessN hL hrow hc b b'⟩
  have hdet : (((m + latticeShift ι : ℝ) : ℂ) • 1 +
      (F.addScalar (-(latticeShift ι : ℂ))).torusOp
        (0 : LatticeLink (ι → ZMod M) ι → ℂ)).det ≠ 0 :=
    Matrix.det_smul_one_add_ne_zero hrow hc
  have hfun : (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ Real.log ‖((m : ℂ) • 1 + F.torusOp
      (fun l ↦ ((Pi.single b t + Pi.single b' t' : LatticeLink (ι → ZMod M) ι → ℝ) l : ℂ))).det‖)
      0) = fun t' : ℝ ↦ deriv (fun t : ℝ ↦ Real.log ‖(((m + latticeShift ι : ℝ) : ℂ) • 1 +
        (F.addScalar (-(latticeShift ι : ℂ))).torusOp
          (fun l ↦ ((Pi.single b t + Pi.single b' t' :
          LatticeLink (ι → ZMod M) ι → ℝ) l : ℂ))).det‖) 0 := by
    funext t'
    congr 1
    funext t
    rw [hA]
  rw [hfun, ← hK]
  exact (F.addScalar (-(latticeShift ι : ℂ))).hasDerivAt_deriv_log_det_torusOp hdet b b'

end LinkFamily

end LatticeGauge
