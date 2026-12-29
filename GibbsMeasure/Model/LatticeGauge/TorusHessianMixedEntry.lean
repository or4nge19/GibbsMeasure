/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrection
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationCounterexample
public import GibbsMeasure.Mathlib.Analysis.Analytic.LagrangeMultiplier
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExpTrace

/-!
# The Hessian of `U(3)` couples the centre and `𝔰𝔲(3)` at curved backgrounds

T. Bałaban, CMP 99 (1985), 389, p. 392, gives the operator `Δ(U)` of (3.10) for `U(N)`. At
backgrounds on `SU(2)` the torus Hessian has no entry between a central and a traceless direction
(`torusHessianMatrix_eq_zero_of_traceless_of_central`); at `SU(3)` it has. Let `W` be
`exp (i Θ)`, `Θ = diag θ` real, on one link `l₀` and `1` elsewhere, and `τ = α re tr`. The second
derivative of the action in the directions `δ_{l₀} s 1` and `δ_{l₀} diag x` is
`α ∑_p m_p² s ∑_k x_k cos (m_p θ_k)`, `m_p` the curl of the indicator of `l₀`. At `θ = (t, -t, 0)`
and `x = (1, 1, -2)` it is `2 α s ∑_p m_p² (cos (m_p t) - 1) < 0` for `α, s > 0`, `0 < t ≤ π`.

* `fderiv_fderiv_plaquetteAction_twistField_single_of_diagonal`: the mixed second derivative;
* `torusHessianMatrix_centre_traceless_lt_zero`: the entry of the torus Hessian at `SU(3)`;
* `exists_torusHessianMatrix_centre_traceless_ne_zero`: a curved `SU(3)` field with a nonzero
  entry between the centre and `𝔰𝔲(3)`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- The derivative of `t ↦ 1 - cos (m (a + t x + θ))`. -/
theorem hasDerivAt_one_sub_cos_mul_add (m' a x θ t₀ : ℝ) :
    HasDerivAt (fun t ↦ 1 - Real.cos (m' * ((a + t * x) + θ)))
      (Real.sin (m' * ((a + t₀ * x) + θ)) * (m' * x)) t₀ := by
  have h := ((((hasDerivAt_id t₀).mul_const x).const_add a).add_const θ).const_mul m'
  have h2 := ((Real.hasDerivAt_cos _).comp t₀ h).const_sub 1
  simp only [Function.comp_def, id] at h2
  convert h2 using 1
  ring

/-- The derivative of `u ↦ sin (m (u a + θ)) c`. -/
theorem hasDerivAt_sin_mul_add_mul (m' a θ c t₀ : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (m' * (u * a + θ)) * c)
      (Real.cos (m' * (t₀ * a + θ)) * (m' * a) * c) t₀ := by
  have h := (((hasDerivAt_id t₀).mul_const a).add_const θ).const_mul m'
  have h2 := ((Real.hasDerivAt_sin _).comp t₀ h).mul_const c
  simp only [Function.comp_def, id] at h2
  convert h2 using 1
  ring

variable {m : Type*} [Fintype m] [DecidableEq m]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- **A single-link twist of a single-link field is a field along a generator**: if `W` is
`exp (i Θ)` on `l₀` and `1` elsewhere, with `Θ`, `Z` real diagonal, then the twist of `W` by
`δ_{l₀} Z` is `exp (i c(l) (Z + Θ))`, `c` the indicator of `l₀`. -/
theorem twistField_single_eq_lineField (l₀ : LatticeLink (ι → ZMod n) ι)
    {Θ Z : selfAdjoint (Matrix m m ℂ)} {θ z : m → ℝ}
    (hΘ : (Θ : Matrix m m ℂ) = diagonal fun k ↦ (θ k : ℂ))
    (hZ : (Z : Matrix m m ℂ) = diagonal fun k ↦ (z k : ℂ)) :
    twistField (fun l ↦ if l = l₀ then selfAdjoint.expUnitary Θ else 1) (Pi.single l₀ Z) =
      lineField (Z + Θ) (fun l ↦ if l = l₀ then 1 else 0) := by
  funext l
  simp only [twistField, lineField]
  by_cases hl : l = l₀
  · subst hl
    rw [Pi.single_eq_same, ite_eq_left rfl, ite_eq_left rfl, one_smul]
    refine (Commute.expUnitary_add ?_).symm
    rw [hZ, hΘ]
    exact commute_diagonal _ _
  · rw [Pi.single_eq_of_ne hl, ite_eq_right hl, ite_eq_right hl, zero_smul,
      selfAdjoint.expUnitary_zero, mul_one]

/-- **The action on a single-link field at a single-link background**: for `τ = α re tr`, `W`
equal to `exp (i Θ)` on `l₀` and `1` elsewhere and `Θ`, `Z` real diagonal, the plaquette action
at the twist of `W` by `δ_{l₀} Z` is `α ∑_p ∑_k (1 - cos (m_p (z_k + θ_k)))`, `m_p` the curl of the
indicator of `l₀` on `p`. -/
theorem plaquetteAction_twistField_single_of_diagonal {τ : Matrix m m ℂ →L[ℝ] ℝ} {α : ℝ}
    (hτ : ∀ x, τ x = α * (trace x).re) (l₀ : LatticeLink (ι → ZMod n) ι)
    {Θ Z : selfAdjoint (Matrix m m ℂ)} {θ z : m → ℝ}
    (hΘ : (Θ : Matrix m m ℂ) = diagonal fun k ↦ (θ k : ℂ))
    (hZ : (Z : Matrix m m ℂ) = diagonal fun k ↦ (z k : ℂ)) :
    plaquetteAction (Pi.single · 1) τ univ
        (twistField (fun l ↦ if l = l₀ then selfAdjoint.expUnitary Θ else 1) (Pi.single l₀ Z)) =
      ∑ p, α * ∑ k, (1 - Real.cos (Abelian.curl (Pi.single · 1)
        (fun l ↦ if l = l₀ then (1 : ℝ) else 0) p * (z k + θ k))) := by
  rw [twistField_single_eq_lineField l₀ hΘ hZ, plaquetteAction]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hB : ((Z + Θ : selfAdjoint (Matrix m m ℂ)) : Matrix m m ℂ) =
      diagonal fun k ↦ ((z k + θ k : ℝ) : ℂ) := by
    rw [AddSubgroup.coe_add, hZ, hΘ, diagonal_add]
    congr 1
    funext k
    simp
  rw [plaquetteHolonomy_lineField, map_sub, hτ, hτ, re_trace_expUnitary_smul_of_coe_eq_diagonal hB,
    trace_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Complex.natCast_re]
  ring

/-- **The mixed second derivative of the action at a single-link background** (T. Bałaban, CMP 99
(1985), 389, (3.10), p. 392, at `U(N)`; here all links of the torus): for `τ = α re tr`, `W` equal
to `exp (i Θ)` on `l₀` and `1` elsewhere, `Θ = diag θ` real, the second derivative of
`Y ↦ ∑_p τ (1 - U_p (exp (i Y) W))` at `0` in the directions `δ_{l₀} s 1` and `δ_{l₀} diag x` is
`α ∑_p ∑_k m_p² s x_k cos (m_p θ_k)`, `m_p` the curl of the indicator of `l₀` on `p`. -/
theorem fderiv_fderiv_plaquetteAction_twistField_single_of_diagonal
    {τ : Matrix m m ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (trace x).re)
    (l₀ : LatticeLink (ι → ZMod n) ι) {Θ Y₁ Y₂ : selfAdjoint (Matrix m m ℂ)} {θ x : m → ℝ}
    {s : ℝ} (hΘ : (Θ : Matrix m m ℂ) = diagonal fun k ↦ (θ k : ℂ))
    (hY₁ : (Y₁ : Matrix m m ℂ) = diagonal fun _ ↦ (s : ℂ))
    (hY₂ : (Y₂ : Matrix m m ℂ) = diagonal fun k ↦ (x k : ℂ)) :
    fderiv ℝ (fderiv ℝ fun Y : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ) ↦
        plaquetteAction (Pi.single · 1) τ univ
          (twistField (fun l ↦ if l = l₀ then selfAdjoint.expUnitary Θ else 1) Y)) 0
        (Pi.single l₀ Y₁) (Pi.single l₀ Y₂) =
      ∑ p, α * ∑ k, Abelian.curl (Pi.single · 1) (fun l ↦ if l = l₀ then (1 : ℝ) else 0) p ^ 2 *
        s * x k * Real.cos (Abelian.curl (Pi.single · 1)
          (fun l ↦ if l = l₀ then (1 : ℝ) else 0) p * θ k) := by
  obtain ⟨F, hF⟩ : ∃ F : (LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ)) → ℝ,
      F = fun Y ↦ plaquetteAction (Pi.single · 1) τ univ
        (twistField (fun l ↦ if l = l₀ then selfAdjoint.expUnitary Θ else 1) Y) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : LatticePlaquette (ι → ZMod n) ι → ℝ,
      c = Abelian.curl (Pi.single · 1) (fun l ↦ if l = l₀ then (1 : ℝ) else 0) := ⟨_, rfl⟩
  obtain ⟨h₁, hh₁⟩ : ∃ h : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ),
      h = Pi.single l₀ Y₁ := ⟨_, rfl⟩
  obtain ⟨h₂, hh₂⟩ : ∃ h : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ),
      h = Pi.single l₀ Y₂ := ⟨_, rfl⟩
  rw [← hF, ← hc, ← hh₁, ← hh₂]
  have hFa (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ)) : AnalyticAt ℝ F Y := by
    rw [hF]
    exact analyticAt_plaquetteAction_twistField (Pi.single · 1) τ univ _ Y
  have hplane (u v : ℝ) : F (u • h₁
      + v • h₂) =
      ∑ p, α * ∑ k, (1 - Real.cos (c p * ((u * s + v * x k) + θ k))) := by
    have hsingle : u • h₁ + v • h₂ =
        Pi.single l₀ (u • Y₁ + v • Y₂) := by
      rw [hh₁, hh₂]
      funext l
      by_cases hl : l = l₀
      · subst hl
        simp
      · simp [Pi.single_eq_of_ne hl]
    have hZ : ((u • Y₁ + v • Y₂ : selfAdjoint (Matrix m m ℂ)) : Matrix m m ℂ) =
        diagonal fun k ↦ ((u * s + v * x k : ℝ) : ℂ) := by
      rw [AddSubgroup.coe_add, selfAdjoint.val_smul, selfAdjoint.val_smul, hY₁, hY₂]
      ext i j
      by_cases h : i = j
      · subst h
        simp
      · simp [diagonal_apply_ne _ h]
    rw [hsingle, hF, hc]
    exact plaquetteAction_twistField_single_of_diagonal hτ l₀ hΘ hZ
  have hψ (u : ℝ) : fderiv ℝ F (u • h₁) (h₂) =
      ∑ p, α * ∑ k, Real.sin (c p * ((u * s + 0 * x k) + θ k)) * (c p * x k) := by
    refine fderiv_apply_eq_of_hasDerivAt_line (hFa _).differentiableAt ?_
    have e : (fun t : ℝ ↦ F (u • h₁ + t • h₂)) =
        fun t ↦ ∑ p, α * ∑ k, (1 - Real.cos (c p * ((u * s + t * x k) + θ k))) :=
      funext fun t ↦ hplane u t
    rw [e]
    exact HasDerivAt.fun_sum fun p _ ↦ (HasDerivAt.fun_sum fun k _ ↦
      hasDerivAt_one_sub_cos_mul_add (c p) (u * s) (x k) (θ k) 0).const_mul α
  have hl : HasDerivAt (fun t : ℝ ↦ (0 : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ)) +
      t • h₁) (h₁) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (h₁)).const_add
      (0 : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ))
  have hg := ((hFa 0).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
    (by simp)).clm_apply (hasDerivAt_const (0 : ℝ) (h₂))
  simp only [map_zero, add_zero, zero_add, Function.comp_apply] at hg
  have e2 : (fun t : ℝ ↦ fderiv ℝ F (t • h₁) (h₂)) =
      fun t ↦ ∑ p, α * ∑ k, Real.sin (c p * (t * s + θ k)) * (c p * x k) := by
    funext t
    rw [hψ t]
    simp only [zero_mul, add_zero]
  rw [e2] at hg
  have hd : HasDerivAt (fun t : ℝ ↦ ∑ p, α * ∑ k, Real.sin (c p * (t * s + θ k)) * (c p * x k))
      (∑ p, α * ∑ k, Real.cos (c p * (0 * s + θ k)) * (c p * s) * (c p * x k)) 0 :=
    HasDerivAt.fun_sum fun p _ ↦ (HasDerivAt.fun_sum fun k _ ↦
      hasDerivAt_sin_mul_add_mul (c p) s (θ k) (c p * x k) 0).const_mul α
  rw [hg.unique hd]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (α * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [zero_mul, zero_add]
  ring

/-- **The mixed entry of the torus Hessian of `U(3)` at a single-link `SU(3)` background**: for
`τ = α re tr`, `W` equal to `exp (i diag (t, -t, 0))` on `l₀` and `1` elsewhere, and basis vectors
`b c₀ = s 1`, `b a₀ = diag (1, 1, -2)`, the entry of the torus Hessian between `(l₀, c₀)` and
`(l₀, a₀)` is `2 α s ∑_p m_p² (cos (m_p t) - 1)`, `m_p` the curl of the indicator of `l₀`. -/
theorem torusHessianMatrix_centre_traceless_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ)))
    {τ : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (trace x).re)
    {c₀ a₀ : κ} {s : ℝ} (hc₀ : (b c₀ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun _ ↦ (s : ℂ))
    (ha₀ : (b a₀ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun k ↦ ((![1, 1, -2] k : ℝ) : ℂ))
    (l₀ : LatticeLink (ι → ZMod n) ι) {Θ : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ)} {t : ℝ}
    (hΘ : (Θ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun k ↦ ((![t, -t, 0] k : ℝ) : ℂ)) :
    torusHessianMatrix b τ (fun l ↦ if l = l₀ then selfAdjoint.expUnitary Θ else 1)
        ((l₀.site, l₀.dir), c₀) ((l₀.site, l₀.dir), a₀) =
      ((2 * α * s * ∑ p, Abelian.curl (Pi.single · 1)
        (fun l ↦ if l = l₀ then (1 : ℝ) else 0) p ^ 2 * (Real.cos (Abelian.curl (Pi.single · 1)
          (fun l ↦ if l = l₀ then (1 : ℝ) else 0) p * t) - 1) : ℝ) : ℂ) := by
  rw [torusHessianMatrix_apply]
  refine congrArg Complex.ofReal
    ((fderiv_fderiv_plaquetteAction_twistField_single_of_diagonal hτ l₀ hΘ hc₀ ha₀).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_neg, Real.cos_neg, mul_zero, Real.cos_zero]
  ring

omit [NeZero n] in
/-- The curl of the indicator of `l₀` is `1` on the plaquette at the site of `l₀` spanned by its
direction and a larger one, on a torus of side `n ≥ 2`. -/
theorem curl_indicator_eq_one (hn : 2 ≤ n) (l₀ : LatticeLink (ι → ZMod n) ι) {ν : ι}
    (hν : l₀.dir < ν) :
    Abelian.curl (Pi.single · 1) (fun l ↦ if l = l₀ then (1 : ℝ) else 0)
      ⟨l₀.site, l₀.dir, ν, hν⟩ = 1 := by
  have : Fact (1 < n) := ⟨hn⟩
  have h1 : (⟨l₀.site + Pi.single l₀.dir 1, ν⟩ : LatticeLink (ι → ZMod n) ι) ≠ l₀ :=
    fun h ↦ hν.ne' (congrArg LatticeLink.dir h)
  have h2 : (⟨l₀.site + Pi.single ν 1, l₀.dir⟩ : LatticeLink (ι → ZMod n) ι) ≠ l₀ := fun h ↦ by
    have hs := congrArg (fun l : LatticeLink (ι → ZMod n) ι ↦ l.site ν) h
    simp at hs
  have h3 : (⟨l₀.site, ν⟩ : LatticeLink (ι → ZMod n) ι) ≠ l₀ :=
    fun h ↦ hν.ne' (congrArg LatticeLink.dir h)
  have h0 : (⟨l₀.site, l₀.dir⟩ : LatticeLink (ι → ZMod n) ι) = l₀ := rfl
  rw [Abelian.curl_apply]
  simp [h0, h1, h2, h3]

/-- **The torus Hessian of `U(3)` couples the centre and `𝔰𝔲(3)` at a curved `SU(3)` field**:
under the hypotheses of `torusHessianMatrix_centre_traceless_eq`, for `α, s > 0`, a side `n ≥ 2`,
a direction `ν > l₀.dir` and `0 < t ≤ π`, the entry is not `0` (it is negative). -/
theorem torusHessianMatrix_centre_traceless_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ)))
    {τ : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (trace x).re)
    {c₀ a₀ : κ} {s : ℝ} (hc₀ : (b c₀ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun _ ↦ (s : ℂ))
    (ha₀ : (b a₀ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun k ↦ ((![1, 1, -2] k : ℝ) : ℂ))
    (l₀ : LatticeLink (ι → ZMod n) ι) {Θ : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ)} {t : ℝ}
    (hΘ : (Θ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun k ↦ ((![t, -t, 0] k : ℝ) : ℂ))
    (hα : 0 < α) (hs : 0 < s) (hn : 2 ≤ n) {ν : ι} (hν : l₀.dir < ν) (ht : 0 < t)
    (htπ : t ≤ Real.pi) :
    torusHessianMatrix b τ (fun l ↦ if l = l₀ then selfAdjoint.expUnitary Θ else 1)
      ((l₀.site, l₀.dir), c₀) ((l₀.site, l₀.dir), a₀) ≠ 0 := by
  rw [torusHessianMatrix_centre_traceless_eq b hτ hc₀ ha₀ l₀ hΘ, Ne, Complex.ofReal_eq_zero]
  obtain ⟨c, hc⟩ : ∃ c : LatticePlaquette (ι → ZMod n) ι → ℝ,
      c = Abelian.curl (Pi.single · 1) (fun l ↦ if l = l₀ then (1 : ℝ) else 0) := ⟨_, rfl⟩
  rw [← hc]
  have h0 : c ⟨l₀.site, l₀.dir, ν, hν⟩ = 1 := by
    rw [hc]
    exact curl_indicator_eq_one hn l₀ hν
  have hlt : ∑ p, c p ^ 2 * (Real.cos (c p * t) - 1) < 0 := by
    have h := Finset.sum_lt_sum (s := univ) (f := fun p ↦ c p ^ 2 * (Real.cos (c p * t) - 1))
      (g := fun _ ↦ (0 : ℝ))
      (fun p _ ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 (Real.cos_le_one _)))
      ⟨⟨l₀.site, l₀.dir, ν, hν⟩, mem_univ _, by
        rw [h0, one_pow, one_mul, one_mul, sub_neg]
        exact (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl htπ ht).trans_eq Real.cos_zero⟩
    simpa using h
  have hpos : 0 < 2 * α * s := by positivity
  exact (mul_neg_of_pos_of_neg hpos hlt).ne

/-- **A curved `SU(3)` field at which the Hessian of `U(3)` couples the centre and `𝔰𝔲(3)`** (the
decoupling `torusHessianMatrix_eq_zero_of_traceless_of_central` holds at `SU(2)` only; T. Bałaban,
CMP 99 (1985), 389, p. 392: the `SU(N)` operator is the traceless compression of the `U(N)` form,
not a block of it, for `N = 3`): for `τ = α re tr`, `α > 0`, basis vectors `b c₀ = s 1`, `s > 0`,
and `b a₀ = diag (1, 1, -2)`, on a torus of side `n ≥ 2` with a direction `ν > l₀.dir` there is a
field with values in `SU(3)`, not flat on the plaquette at `l₀` spanned by `l₀.dir` and `ν`, at
which the entry of the torus Hessian between `(l₀, c₀)` and `(l₀, a₀)` is not `0`. -/
theorem exists_torusHessianMatrix_centre_traceless_ne_zero {κ : Type*} [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ)))
    {τ : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (trace x).re)
    {c₀ a₀ : κ} {s : ℝ} (hc₀ : (b c₀ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun _ ↦ (s : ℂ))
    (ha₀ : (b a₀ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun k ↦ ((![1, 1, -2] k : ℝ) : ℂ))
    (hα : 0 < α) (hs : 0 < s) (hn : 2 ≤ n) (l₀ : LatticeLink (ι → ZMod n) ι) {ν : ι}
    (hν : l₀.dir < ν) :
    ∃ W : LatticeLink (ι → ZMod n) ι → unitary (Matrix (Fin 3) (Fin 3) ℂ),
      (∀ l, (W l : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) ∧
      plaquetteHolonomy (Pi.single · 1) W ⟨l₀.site, l₀.dir, ν, hν⟩ ≠ 1 ∧
      torusHessianMatrix b τ W ((l₀.site, l₀.dir), c₀) ((l₀.site, l₀.dir), a₀) ≠ 0 := by
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ), (Θ : Matrix (Fin 3) (Fin 3) ℂ) =
      diagonal fun k ↦ ((![Real.pi / 2, -(Real.pi / 2), 0] k : ℝ) : ℂ) :=
    ⟨⟨_, Matrix.isHermitian_iff_isSelfAdjoint.1
      (isHermitian_diagonal_of_self_adjoint _ (by funext k; simp))⟩, rfl⟩
  refine ⟨fun l ↦ if l = l₀ then selfAdjoint.expUnitary Θ else 1, fun l ↦ ?_, fun h ↦ ?_,
    torusHessianMatrix_centre_traceless_ne_zero b hτ hc₀ ha₀ l₀ hΘ hα hs hn hν
      (by positivity) (by linarith [Real.pi_pos])⟩
  · beta_reduce
    by_cases hl : l = l₀
    · rw [ite_eq_left hl, selfAdjoint.expUnitary_coe, hΘ]
      exact exp_I_smul_diagonal_ofReal_mem_specialUnitaryGroup (by simp [Fin.sum_univ_three])
    · rw [ite_eq_right hl, OneMemClass.coe_one]
      exact one_mem _
  · have hZ : ((0 : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ)) : Matrix (Fin 3) (Fin 3) ℂ) =
        diagonal fun _ ↦ ((0 : ℝ) : ℂ) := by
      simp
    have hW := twistField_single_eq_lineField l₀ hΘ hZ
    rw [Pi.single_zero, twistField_zero] at hW
    rw [hW, plaquetteHolonomy_lineField, curl_indicator_eq_one hn l₀ hν] at h
    have hB : ((0 + Θ : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ)) : Matrix (Fin 3) (Fin 3) ℂ) =
        diagonal fun k ↦ ((![Real.pi / 2, -(Real.pi / 2), 0] k : ℝ) : ℂ) := by
      rw [zero_add, hΘ]
    have h3 := re_trace_expUnitary_smul_of_coe_eq_diagonal hB 1
    rw [h] at h3
    norm_num [Fin.sum_univ_three] at h3

/-- **A basis of the Hermitian `3 × 3` matrices through `1` and `diag (1, 1, -2)`** (witness of
the hypotheses `hc₀`, `ha₀` of `exists_torusHessianMatrix_centre_traceless_ne_zero` at `s = 1`):
`Module.Basis.extend` of the linearly independent pair. -/
theorem exists_basis_eq_one_and_eq_diagonal :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ))) (c₀ a₀ : κ),
      (b c₀ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal (fun _ ↦ ((1 : ℝ) : ℂ)) ∧
      (b a₀ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun k ↦ ((![1, 1, -2] k : ℝ) : ℂ) := by
  classical
  have : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ)) :=
    FiniteDimensional.finiteDimensional_submodule
      (selfAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ))
  obtain ⟨Y₁, hY₁⟩ : ∃ Y : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ),
      (Y : Matrix (Fin 3) (Fin 3) ℂ) = diagonal (fun _ ↦ ((1 : ℝ) : ℂ)) :=
    ⟨⟨_, Matrix.isHermitian_iff_isSelfAdjoint.1
      (isHermitian_diagonal_of_self_adjoint _ (by funext k; simp))⟩, rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ Y : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ),
      (Y : Matrix (Fin 3) (Fin 3) ℂ) = diagonal fun k ↦ ((![1, 1, -2] k : ℝ) : ℂ) :=
    ⟨⟨_, Matrix.isHermitian_iff_isSelfAdjoint.1
      (isHermitian_diagonal_of_self_adjoint _ (by funext k; simp))⟩, rfl⟩
  have hx : Y₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg
      (fun Y : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ) ↦ ((Y : Matrix (Fin 3) (Fin 3) ℂ) 0 0).re) h
    simp [hY₁] at h0
  have hy : ∀ a : ℝ, a • Y₁ ≠ Y₂ := fun a h ↦ by
    have h0 := congrArg
      (fun Y : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ) ↦ ((Y : Matrix (Fin 3) (Fin 3) ℂ) 0 0).re) h
    have h2 := congrArg
      (fun Y : selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ) ↦ ((Y : Matrix (Fin 3) (Fin 3) ℂ) 2 2).re) h
    simp [hY₁, hY₂, selfAdjoint.val_smul] at h0 h2
    linarith
  have hli := linearIndepOn_id_pair hx hy
  have : Finite (hli.extend (Set.subset_univ _)) :=
    Module.Finite.finite_basis (Module.Basis.extend hli)
  exact ⟨hli.extend (Set.subset_univ _), Fintype.ofFinite _, inferInstance,
    Module.Basis.extend hli, ⟨Y₁, Module.Basis.subset_extend hli (by simp)⟩,
    ⟨Y₂, Module.Basis.subset_extend hli (by simp)⟩,
    by rw [Module.Basis.extend_apply_self]; exact hY₁,
    by rw [Module.Basis.extend_apply_self]; exact hY₂⟩

/-- **The centre and `𝔰𝔲(N)` do not decouple in the Hessian of `U(N)` for `N = 3`** (the sentence
"the torus Hessian has no entry between a traceless and a central basis vector at backgrounds on
`SU(N)`", true at `N = 2` by `torusHessianMatrix_eq_zero_of_traceless_of_central`, is false at
`N = 3`): on `(ℤ/2)²` with `τ = re tr` and the basis of `exists_basis_eq_one_and_eq_diagonal`, some
`SU(3)` field has a nonzero entry between `(l, 1)` and `(l, diag (1, 1, -2))`. -/
theorem not_forall_torusHessianMatrix_centre_traceless_eq_zero :
    ¬ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
      (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ))) (c₀ a₀ : κ),
      (b c₀ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal (fun _ ↦ ((1 : ℝ) : ℂ)) →
      (b a₀ : Matrix (Fin 3) (Fin 3) ℂ) = diagonal (fun k ↦ ((![1, 1, -2] k : ℝ) : ℂ)) →
      ∀ W : LatticeLink (Fin 2 → ZMod 2) (Fin 2) → unitary (Matrix (Fin 3) (Fin 3) ℂ),
        (∀ l, (W l : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) →
        ∀ l : LatticeLink (Fin 2 → ZMod 2) (Fin 2),
          torusHessianMatrix b (reTrace (Fin 3)) W ((l.site, l.dir), c₀) ((l.site, l.dir), a₀) =
            0 := by
  intro h
  obtain ⟨κ, _, _, b, c₀, a₀, hc₀, ha₀⟩ := exists_basis_eq_one_and_eq_diagonal
  obtain ⟨W, hW, -, hne⟩ := exists_torusHessianMatrix_centre_traceless_ne_zero (ι := Fin 2)
    (n := 2) b (τ := reTrace (Fin 3)) (α := 1) (fun x ↦ by rw [reTrace_apply, one_mul]) hc₀ ha₀
    one_pos one_pos le_rfl ⟨0, 0⟩ (ν := 1) (by decide)
  exact hne (h κ b c₀ a₀ hc₀ ha₀ W hW ⟨0, 0⟩)

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.hasDerivAt_one_sub_cos_mul_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.hasDerivAt_one_sub_cos_mul_add

/-- info:
'LatticeGauge.hasDerivAt_sin_mul_add_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.hasDerivAt_sin_mul_add_mul

/-- info:
'LatticeGauge.twistField_single_eq_lineField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.twistField_single_eq_lineField

/-- info:
'LatticeGauge.plaquetteAction_twistField_single_of_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteAction_twistField_single_of_diagonal

/-- info:
'LatticeGauge.fderiv_fderiv_plaquetteAction_twistField_single_of_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_fderiv_plaquetteAction_twistField_single_of_diagonal

/-- info:
'LatticeGauge.torusHessianMatrix_centre_traceless_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusHessianMatrix_centre_traceless_eq

/-- info:
'LatticeGauge.curl_indicator_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.curl_indicator_eq_one

/-- info:
'LatticeGauge.torusHessianMatrix_centre_traceless_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusHessianMatrix_centre_traceless_ne_zero

/-- info:
'LatticeGauge.exists_torusHessianMatrix_centre_traceless_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_torusHessianMatrix_centre_traceless_ne_zero

/-- info:
'LatticeGauge.exists_basis_eq_one_and_eq_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_basis_eq_one_and_eq_diagonal

/-- info:
'LatticeGauge.not_forall_torusHessianMatrix_centre_traceless_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.not_forall_torusHessianMatrix_centre_traceless_eq_zero
