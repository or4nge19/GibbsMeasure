/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.SampledMultiplication
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusVertexField
public import GibbsMeasure.Mathlib.Analysis.BoxIntegral.GridRiemannSum
public import GibbsMeasure.Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceTotal

/-!
# The sampled multiplications converge to the torus multiplication

[QED3], proof of `prop:response-fourth`, *The sampled vertices* (L16014–16020). Along `N → ∞` at
spacing `η = R/N`, let `φ_N` be functions on the chamber torus `(ℤ/N)³` with `|φ_N| ≤ C` and
`|φ_N(x) - a(η x)| ≤ ε_N → 0` uniformly in `x` (read by `ZMod.val`, so `η x` runs over the grid of
the box `[0, R)³`), for a bounded continuous `a`. The sampled multiplications `D_{φ_N}`, carried to
`ℋ_R` by `ι` (`AffineSignedPerm.fourierEmbedding`), converge to the torus multiplication
`V^R[a • 1]` (`MeasureTheory.Lp.diracTorusVertex`, box corner `0`). These are reductions of the
quoted sentences to that uniform approximation (L16010–16012); their application to the sampled
periodic probe `A_{η,ν}` and `a^R` is owed (Divergences row QED3-RESPONSE-FOURTH, rs42 10h):

* `AffineSignedPerm.tendsto_inner_single_fourierEmbedding_comp_diagonal_comp_adjoint_single`:
  "the sampled matrix element is a Riemann sum with weights `η³/48` and tends to `⟪a u, w⟫`", on
  single momenta;
* `AffineSignedPerm.tendsto_fourierEmbedding_comp_diagonal_comp_adjoint_apply`: "the squared norm
  of the sampled product with `u` tends to `‖a u‖²` … weak convergence plus convergence of norms
  gives strong convergence";
* `AffineSignedPerm.tendsto_adjoint_fourierEmbedding_comp_diagonal_comp_adjoint_apply`: "applying
  this to conjugate multipliers also proves adjoint-strong convergence".

Helpers: `ZMod.star_torusChar_intCast_mul_torusChar_intCast` (the sampled plane waves are the box
waves at the grid points), `AffineSignedPerm.eventually_antiperiodicRep_intCast` (each integer
momentum lies in the band `𝓑_η` for large `N`), the uniform bound
`AffineSignedPerm.norm_fourierEmbedding_comp_diagonal_comp_adjoint_le` (`‖ι D_φ ι*‖ ≤ sup |φ|`) and
the norms `AffineSignedPerm.tendsto_norm_fourierEmbedding_comp_diagonal_comp_adjoint_single`.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L16014–16020.
-/

@[expose] public section

open Filter Finset Matrix ContinuousLinearMap MeasureTheory MeasureTheory.Lp EuclideanSpace
open scoped Topology InnerProductSpace RealInnerProductSpace BoundedContinuousFunction
  Matrix.Norms.L2Operator

noncomputable section

/-- **Sampled plane waves are box waves at the grid points**: for integer momenta `k, k'`,
`\bar e_{k'}(x) e_k(x) = 𝐞(-⟪(R/N) x, ξ_{k'} - ξ_k⟫)`, `ξ_k = (k + θ)/R`. -/
theorem ZMod.star_torusChar_intCast_mul_torusChar_intCast {ι : Type*} [Fintype ι] {N : ℕ}
    [NeZero N] {R : ℝ} (hR : R ≠ 0) (θ : ι → ℝ) (k k' : ι → ℤ) (x : ι → ZMod N) :
    star (ZMod.torusChar N (fun μ ↦ (k' μ : ZMod N)) x) *
        ZMod.torusChar N (fun μ ↦ (k μ : ZMod N)) x =
      ((Real.fourierChar (-⟪(WithLp.toLp 2 fun μ ↦ R / N * ((x μ).val : ℝ) :
          EuclideanSpace ℝ ι), shiftedFreq R θ k' - shiftedFreq R θ k⟫) : Circle) : ℂ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hk : -(fun μ ↦ (k' μ : ZMod N)) + (fun μ ↦ (k μ : ZMod N)) =
      fun μ ↦ (((k - k') μ : ℤ) : ZMod N) := funext fun μ ↦ by
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Int.cast_sub]
    ring
  have hin : ⟪(WithLp.toLp 2 fun μ ↦ R / N * ((x μ).val : ℝ) : EuclideanSpace ℝ ι),
      shiftedFreq R θ k' - shiftedFreq R θ k⟫ =
        -∑ μ, ((k - k') μ : ℝ) * ((x μ).val : ℝ) / N := by
    rw [shiftedFreq_sub, PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [Pi.sub_apply, Int.cast_sub, RCLike.inner_apply, conj_trivial]
    field_simp
    ring
  rw [ZMod.star_torusChar, ← ZMod.torusChar_add_left, hk, ZMod.torusChar_intCast,
    Real.fourierChar_apply, hin, neg_neg]
  congr 1
  push_cast
  rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

namespace AffineSignedPerm

/-- **Each integer momentum is eventually in the band**: `k(z mod N) = z` for large `N`. -/
theorem eventually_antiperiodicRep_intCast (z : ℤ) :
    ∀ᶠ N : ℕ+ in atTop, antiperiodicRep N (z : ZMod N) = z := by
  filter_upwards [eventually_ge_atTop (⟨2 * z.natAbs + 2, by omega⟩ : ℕ+)] with N hN
  have hN' : 2 * z.natAbs + 2 ≤ (N : ℕ) := hN
  have hw := neg_lt_two_mul_antiperiodicRep_add_one (N := N) (z : ZMod N)
  have hd : (N : ℤ) ∣ antiperiodicRep N (z : ZMod N) - z :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub z (antiperiodicRep N z) N).1
      (antiperiodicRep_cast _).symm
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

/-- Every integer momentum vector is eventually the representative of its class. -/
theorem eventually_antiperiodicRep_intCast_pi {ι : Type*} [Finite ι] (k : ι → ℤ) :
    ∀ᶠ N : ℕ+ in atTop, (fun μ ↦ antiperiodicRep N ((k μ : ℤ) : ZMod N)) = k := by
  filter_upwards [eventually_all.2 fun μ ↦ eventually_antiperiodicRep_intCast (k μ)] with N hN
  exact funext hN

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The sampled matrix elements converge** ([QED3], proof of `prop:response-fourth`,
L16014–16016: "for finite antiperiodic Fourier polynomials `u, w`, the sampled matrix element is a
Riemann sum … and tends to `⟪a^R_ν u, w⟫`"): on single momenta,
`⟪δ_{k'} ⊗ v, ι D_{φ_N} ι* (δ_k ⊗ w)⟫ → ⟪δ_{k'} ⊗ v, V^R[a • 1] (δ_k ⊗ w)⟫` when `φ_N(x)` is
uniformly within `ε_N → 0` of `a((R/N) x)`. -/
theorem tendsto_inner_single_fourierEmbedding_comp_diagonal_comp_adjoint_single {R : ℝ}
    (hR : 0 < R) (a : EuclideanSpace ℝ (Fin 3) →ᵇ ℂ)
    {φ : ∀ N : ℕ+, (Fin (2 + 1) → ZMod (N : ℕ)) → ℂ} {ε : ℕ+ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hφ : ∀ N x, ‖φ N x - a (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))‖ ≤ ε N)
    (k k' : Fin 3 → ℤ) (v w : EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)) :
    Tendsto (fun N : ℕ+ ↦ ⟪(lp.single 2 k' v : lp (fun _ : Fin 3 → ℤ ↦
        EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)) 2),
      (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L toEuclideanCLM (𝕜 := ℂ)
          (diagonal fun c : ((Fin (2 + 1) → ZMod (N : ℕ)) × SignedPerm (Fin (2 + 1))) × s ↦
            φ N c.1.1) ∘L adjoint (fourierEmbedding (N : ℕ))) (lp.single 2 k w)⟫_ℂ)
      atTop (𝓝 ⟪lp.single 2 k' v, diracTorusVertex hR 0 (a • 1) (lp.single 2 k w)⟫_ℂ) := by
  set G : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦
    ((Real.fourierChar (-⟪y, shiftedFreq R halfShift k' - shiftedFreq R halfShift k⟫) :
      Circle) : ℂ) with hG
  have hGc : Continuous G := by
    refine continuous_subtype_val.comp (Real.continuous_fourierChar.comp ?_)
    exact (continuous_id.inner continuous_const).neg
  have hR3 := tendsto_inv_pow_mul_sum_gridPoint_mul (G := G) (a := a) hGc a.continuous
    (B := 1) (fun y ↦ by simp [G]) 0 hR hε (φ := φ) (fun N x ↦ by
      simpa only [Pi.zero_apply, zero_add] using hφ N x)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at hR3
  have hlim := hR3.mul_const ⟪v, w⟫_ℂ
  have hint : ∫ x in boxIco 0 R, ((Real.fourierChar
        (-⟪x, shiftedFreq R halfShift k' - shiftedFreq R halfShift k⟫) : Circle) : ℂ) *
        ⟪v, (a • (1 : EuclideanSpace ℝ (Fin 3) →ᵇ
          (EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
            EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)))) x w⟫_ℂ =
      (∫ y in boxIco 0 R, G y * a y) * ⟪v, w⟫_ℂ := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change G x * ⟪v, a x • w⟫_ℂ = G x * a x * ⟪v, w⟫_ℂ
    rw [inner_smul_right, mul_assoc]
  rw [inner_single_diracTorusVertex_single_eq_setIntegral hR 0 (a • 1) k' k v w, hint,
    ← mul_assoc]
  refine hlim.congr' ?_
  filter_upwards [eventually_antiperiodicRep_intCast_pi k,
    eventually_antiperiodicRep_intCast_pi k'] with N hN hN'
  have hsw : ⟪(lp.single 2 k' v : lp (fun _ : Fin 3 → ℤ ↦
      EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)) 2),
      (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L toEuclideanCLM (𝕜 := ℂ)
          (diagonal fun c : ((Fin (2 + 1) → ZMod (N : ℕ)) × SignedPerm (Fin (2 + 1))) × s ↦
            φ N c.1.1) ∘L adjoint (fourierEmbedding (N : ℕ))) (lp.single 2 k w)⟫_ℂ =
      ⟪(lp.single 2 (fun μ ↦ antiperiodicRep N ((k' μ : ℤ) : ZMod N)) v : lp (fun _ : Fin 3 → ℤ ↦
        EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)) 2),
      (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L toEuclideanCLM (𝕜 := ℂ)
          (diagonal fun c : ((Fin (2 + 1) → ZMod (N : ℕ)) × SignedPerm (Fin (2 + 1))) × s ↦
            φ N c.1.1) ∘L adjoint (fourierEmbedding (N : ℕ)))
        (lp.single 2 (fun μ ↦ antiperiodicRep N ((k μ : ℤ) : ZMod N)) w)⟫_ℂ := by
    rw [hN, hN']
  rw [hsw, inner_single_fourierEmbedding_comp_diagonal_comp_adjoint_single (φ N)
    (fun μ ↦ ((k' μ : ℤ) : ZMod N)) (fun μ ↦ ((k μ : ℤ) : ZMod N)) v w]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ZMod.star_torusChar_intCast_mul_torusChar_intCast hR.ne' halfShift k k' x]

/-- **The sampled multiplications are bounded by the multiplier**: `‖ι D_φ ι*‖ ≤ C` if
`|φ| ≤ C`, since `ι` is an isometry. -/
theorem norm_fourierEmbedding_comp_diagonal_comp_adjoint_le {n : ℕ} {N : ℕ} [NeZero N]
    (φ : (Fin (n + 1) → ZMod N) → ℂ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    ‖fourierEmbedding (n := n) (s := s) N ∘L toEuclideanCLM (𝕜 := ℂ)
        (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ φ c.1.1) ∘L
        adjoint (fourierEmbedding N)‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hι : ‖fourierEmbedding (n := n) (s := s) N‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [(norm_map_iff_adjoint_comp_self _).2 adjoint_fourierEmbedding_comp_fourierEmbedding f,
        one_mul]
  have hD : ‖toEuclideanCLM (𝕜 := ℂ) (diagonal fun c : ((Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1))) × s ↦ φ c.1.1)‖ ≤ C := by
    rw [l2_opNorm_toEuclideanCLM, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hC0).2 fun c ↦ hC c.1.1
  have hι' : ‖adjoint (fourierEmbedding (n := n) (s := s) N)‖ ≤ 1 :=
    (LinearIsometryEquiv.norm_map _ _).trans_le hι
  refine (opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul hι (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact (mul_le_mul hD hι' (norm_nonneg _) hC0).trans_eq (mul_one C)

/-- **The sampled square norms**: `re ⟪u, ι D_{|φ|²} ι* u⟫ = ‖ι D_φ ι* u‖²`, from
`ι D_{\bar φ φ} ι* = (ι D_φ ι*)* (ι D_φ ι*)`. -/
theorem re_inner_fourierEmbedding_comp_diagonal_star_mul_comp_adjoint {n N : ℕ} [NeZero N]
    (φ : (Fin (n + 1) → ZMod N) → ℂ)
    (u : lp (fun _ : Fin (n + 1) → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s))
      2) :
    RCLike.re ⟪u, (fourierEmbedding (n := n) (s := s) N ∘L toEuclideanCLM (𝕜 := ℂ)
        (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          star (φ c.1.1) * φ c.1.1) ∘L adjoint (fourierEmbedding N)) u⟫_ℂ =
      ‖(fourierEmbedding (n := n) (s := s) N ∘L toEuclideanCLM (𝕜 := ℂ)
        (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ φ c.1.1) ∘L
        adjoint (fourierEmbedding N)) u‖ ^ 2 := by
  have e1 := fourierEmbedding_comp_diagonal_comp_adjoint_comp (n := n) (s := s)
    (fun x ↦ star (φ x)) φ
  rw [← adjoint_fourierEmbedding_comp_diagonal_comp_adjoint (n := n) (s := s) φ] at e1
  rw [← e1]
  exact (apply_norm_sq_eq_inner_adjoint_right _ u).symm

/-- **The sampled norms converge** ([QED3], proof of `prop:response-fourth`, L16016–16017: "the
squared norm of the sampled product with `u` tends to `‖a^R_ν u‖²`"): on single momenta,
`‖ι D_{φ_N} ι* (δ_k ⊗ w)‖ → ‖V^R[a • 1] (δ_k ⊗ w)‖`, from the matrix elements of
`ι D_{|φ_N|²} ι* = (ι D_{φ_N} ι*)* (ι D_{φ_N} ι*)` and `V^R[|a|² • 1] = V^R[a • 1]* V^R[a • 1]`. -/
theorem tendsto_norm_fourierEmbedding_comp_diagonal_comp_adjoint_single {R : ℝ} (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 3) →ᵇ ℂ) {φ : ∀ N : ℕ+, (Fin (2 + 1) → ZMod (N : ℕ)) → ℂ}
    {C : ℝ} (hC : ∀ N x, ‖φ N x‖ ≤ C) {ε : ℕ+ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hφ : ∀ N x, ‖φ N x - a (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))‖ ≤ ε N)
    (k : Fin 3 → ℤ) (w : EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)) :
    Tendsto (fun N : ℕ+ ↦ ‖(fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L
        toEuclideanCLM (𝕜 := ℂ) (diagonal fun c : ((Fin (2 + 1) → ZMod (N : ℕ)) ×
          SignedPerm (Fin (2 + 1))) × s ↦ φ N c.1.1) ∘L adjoint (fourierEmbedding (N : ℕ)))
            (lp.single 2 k w)‖) atTop
      (𝓝 ‖diracTorusVertex hR 0 (a • 1) (lp.single 2 k w)‖) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 0)
  have hε' : Tendsto (fun N ↦ ε N * (C + ‖a‖)) atTop (𝓝 0) := by
    simpa using hε.mul_const (C + ‖a‖)
  have h2 := tendsto_inner_single_fourierEmbedding_comp_diagonal_comp_adjoint_single (s := s)
    hR (star a * a) (φ := fun N x ↦ star (φ N x) * φ N x) hε' (fun N x ↦ by
      set y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ)
      change ‖star (φ N x) * φ N x - star (a y) * a y‖ ≤ ε N * (C + ‖a‖)
      have e : star (φ N x) * φ N x - star (a y) * a y =
          star (φ N x) * (φ N x - a y) + star (φ N x - a y) * a y := by
        rw [star_sub]
        ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star, norm_star, mul_add]
      have h1 := hφ N x
      have h5 : 0 ≤ ‖φ N x - a y‖ := norm_nonneg _
      exact add_le_add ((mul_le_mul (hC N x) h1 h5 hC0).trans_eq (mul_comm _ _))
        (mul_le_mul h1 (a.norm_coe_le_norm y) (norm_nonneg _) (h5.trans h1))) k k w w
  have hV : diracTorusVertex hR 0 ((star a * a) • (1 : EuclideanSpace ℝ (Fin 3) →ᵇ
      (EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
        EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)))) =
      adjoint (diracTorusVertex (F := EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s))
        hR 0 (a • 1)) * diracTorusVertex hR 0 (a • 1) := by
    rw [adjoint_diracTorusVertex_eq, diracTorusVertex_mul_diracTorusVertex]
    congr 1
    ext1 x
    change (star (a x) * a x) • (1 : EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)
        →L[ℂ] EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)) =
      star (a x • 1) * (a x • 1)
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul]
  rw [hV, mul_apply_eq_comp, adjoint_inner_right] at h2
  have h3 := (RCLike.continuous_re.tendsto _).comp h2
  rw [inner_self_eq_norm_sq] at h3
  have hsq : Tendsto (fun N : ℕ+ ↦ ‖(fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L
      toEuclideanCLM (𝕜 := ℂ) (diagonal fun c : ((Fin (2 + 1) → ZMod (N : ℕ)) ×
        SignedPerm (Fin (2 + 1))) × s ↦ φ N c.1.1) ∘L adjoint (fourierEmbedding (N : ℕ)))
          (lp.single 2 k w)‖ ^ 2) atTop
      (𝓝 (‖diracTorusVertex hR 0 (a • 1) (lp.single 2 k w)‖ ^ 2)) :=
    h3.congr fun N ↦ re_inner_fourierEmbedding_comp_diagonal_star_mul_comp_adjoint (φ N) _
  have h4 := hsq.sqrt
  rw [Real.sqrt_sq (norm_nonneg (diracTorusVertex hR 0 (a • 1) (lp.single 2 k w)))] at h4
  exact h4.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)

/-- **The sampled multiplications converge strongly** ([QED3], proof of `prop:response-fourth`,
L16014–16020: "uniform operator bounds extend weak convergence … and weak convergence plus
convergence of norms gives strong convergence"): if `|φ_N| ≤ C` and `φ_N(x)` is uniformly within
`ε_N → 0` of `a((R/N) x)`, then `ι D_{φ_N} ι* → V^R[a • 1]` strongly on `ℋ_R`. -/
theorem tendsto_fourierEmbedding_comp_diagonal_comp_adjoint_apply {R : ℝ} (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 3) →ᵇ ℂ) {φ : ∀ N : ℕ+, (Fin (2 + 1) → ZMod (N : ℕ)) → ℂ}
    {C : ℝ} (hC : ∀ N x, ‖φ N x‖ ≤ C) {ε : ℕ+ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hφ : ∀ N x, ‖φ N x - a (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))‖ ≤ ε N)
    (u : lp (fun _ : Fin 3 → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)) 2) :
    Tendsto (fun N : ℕ+ ↦ (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L toEuclideanCLM (𝕜 := ℂ)
          (diagonal fun c : ((Fin (2 + 1) → ZMod (N : ℕ)) × SignedPerm (Fin (2 + 1))) × s ↦
            φ N c.1.1) ∘L adjoint (fourierEmbedding (N : ℕ))) u)
      atTop (𝓝 (diracTorusVertex hR 0 (a • 1) u)) := by
  set b := lp.singleHilbertBasis (I := Fin 3 → ℤ)
    (EuclideanSpace.basisFun ((Unit × SignedPerm (Fin (2 + 1))) × s) ℂ)
  refine tendsto_apply_of_tendsto_inner_of_tendsto_norm
    (fun N ↦ norm_fourierEmbedding_comp_diagonal_comp_adjoint_le (φ N) (hC N))
    b.dense_span b.dense_span ?_ ?_ u
  · rintro _ ⟨⟨k, j⟩, rfl⟩ _ ⟨⟨k', j'⟩, rfl⟩
    simp only [b, lp.singleHilbertBasis_apply]
    exact tendsto_inner_single_fourierEmbedding_comp_diagonal_comp_adjoint_single hR a hε hφ
      k k' _ _
  · rintro _ ⟨⟨k, j⟩, rfl⟩
    simp only [b, lp.singleHilbertBasis_apply]
    exact tendsto_norm_fourierEmbedding_comp_diagonal_comp_adjoint_single hR a hC hε hφ k _

/-- **The sampled multiplications converge adjoint-strongly** ([QED3], proof of
`prop:response-fourth`, L16019–16020: "applying this to conjugate multipliers also proves
adjoint-strong convergence"): under the hypotheses of
`tendsto_fourierEmbedding_comp_diagonal_comp_adjoint_apply`,
`(ι D_{φ_N} ι*)* → V^R[a • 1]*` strongly on `ℋ_R`. -/
theorem tendsto_adjoint_fourierEmbedding_comp_diagonal_comp_adjoint_apply {R : ℝ} (hR : 0 < R)
    (a : EuclideanSpace ℝ (Fin 3) →ᵇ ℂ) {φ : ∀ N : ℕ+, (Fin (2 + 1) → ZMod (N : ℕ)) → ℂ}
    {C : ℝ} (hC : ∀ N x, ‖φ N x‖ ≤ C) {ε : ℕ+ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hφ : ∀ N x, ‖φ N x - a (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))‖ ≤ ε N)
    (u : lp (fun _ : Fin 3 → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)) 2) :
    Tendsto (fun N : ℕ+ ↦ adjoint (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L
        toEuclideanCLM (𝕜 := ℂ)
          (diagonal fun c : ((Fin (2 + 1) → ZMod (N : ℕ)) × SignedPerm (Fin (2 + 1))) × s ↦
            φ N c.1.1) ∘L adjoint (fourierEmbedding (N : ℕ))) u)
      atTop (𝓝 (adjoint (diracTorusVertex hR 0 (a • 1)) u)) := by
  have h := tendsto_fourierEmbedding_comp_diagonal_comp_adjoint_apply hR (star a)
    (φ := fun N x ↦ star (φ N x)) (C := C) (fun N x ↦ (norm_star _).trans_le (hC N x)) hε
    (fun N x ↦ by
      change ‖star (φ N x) - star (a _)‖ ≤ ε N
      rw [← star_sub, norm_star]
      exact hφ N x) u
  have hstar : star (a • (1 : EuclideanSpace ℝ (Fin 3) →ᵇ
      (EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
        EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)))) = star a • 1 := by
    ext1 x
    change star (a x • (1 : EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
        EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s))) = star (a x) • 1
    rw [star_smul, star_one]
  rw [adjoint_diracTorusVertex_eq, hstar]
  refine h.congr fun N ↦ ?_
  rw [adjoint_fourierEmbedding_comp_diagonal_comp_adjoint]

end AffineSignedPerm
