/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ReferenceKernel
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Decay

/-!
# The reference Hessian on the torus and on the linearised background field

The Hessian kernel of the reference functional, built on `ℤ^ι` (`referenceKernel`), passed to the
torus carriers of the background field (W94, Wave 2A).

* `latticePeriodise`: **the periodisation** `g_M(ū) = ∑_{u ↦ ū} g(u)` of a function on `ℤ^ι` to the
  torus `(ℤ/M)^ι` (the fibre sums of the reduction `torusProj`; W100's `periodise` is the
  continuum version on `ℝ^ι`); `abs_latticePeriodise_le`: an exponentially decaying `g` has an
  exponentially decaying periodisation in the torus distance, uniformly in `M`;
  `abs_latticePeriodise_torusProj_sub_le`: `g_M(π u) → g(u)` exponentially in `M`.
* `torusTotalKernel M K`: the periodised translation-invariant kernel
  `K^T(l, l') = ∑_{u ↦ x_{l'} - x_l} Π_{μν}(u)`, the Hessian of the sum over the torus of the
  translates of a pointed functional; `exists_abs_torusTotalKernel_le`,
  `exists_abs_torusTotalKernel_sub_le`: volume-uniform decay and convergence to `Π`.
* `torusReferenceKernel`: the reference kernel on the torus, with
  `exists_abs_torusReferenceKernel_le` and `exists_abs_torusReferenceKernel_sub_le`.
* `coarseReferenceKernel L N o q c m`: **the reference Hessian on the linearised background
  field** `∑_{l,l'} h_c(l) K^T(l, l') h_{c'}(l')`, `h_c = abelianBackground L N o δ_c` the
  linearised background field `ψ′(0) δ_c` of W94
  (`IsBackgroundFieldChart.fderiv_eq_abelianBackground`);
  `sum_abelianBackground_mul_torusReferenceKernel`: its quadratic form is that of `K^T` on
  `h_B = ψ′(0) B`; `exists_norm_coarseReferenceKernel_le`: **it decays exponentially between the
  blocks, uniformly in the volume**, from W94 (T2) / Wave 2A (T1).

The identification of `K^T` with the Hessian of a torus determinant (the method of images for the
torus operators) is not formalised here: `K^T` is the periodisation of the infinite-volume
kernel, which is what the torus objects need in the limit.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Periodisation of lattice functions onto the torus -/

section Periodise

/-- The reduction `ℤ^ι → (ℤ/M)^ι`. -/
def torusProj (M : ℕ) (u : ι → ℤ) : ι → ZMod M := fun μ ↦ (u μ : ZMod M)

/-- **The periodisation** `∑_{u ↦ ū} g(u)` of a function on `ℤ^ι` to the torus `(ℤ/M)^ι`: the
sum over the fibre of the reduction. -/
noncomputable def latticePeriodise (M : ℕ) (g : (ι → ℤ) → ℝ) (ū : ι → ZMod M) : ℝ :=
  ∑' u : {u : ι → ℤ // torusProj M u = ū}, g u

omit [DecidableEq ι] in
theorem oneNorm_neg (u : ι → ℤ) : oneNorm (-u) = oneNorm u := by
  simp [oneNorm]

omit [DecidableEq ι] in
/-- The torus distance between the reductions is at most the `ℓ¹` norm of any lift of the
displacement. -/
theorem torusDist_le_oneNorm {M : ℕ} [NeZero M] {x y : ι → ZMod M} {u : ι → ℤ}
    (hu : torusProj M u = y - x) : torusDist x y ≤ oneNorm u := by
  unfold torusDist oneNorm
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  have h : (((-u) ν : ℤ) : ZMod M) = x ν - y ν := by
    have := congrFun hu ν
    simp only [torusProj, Pi.sub_apply] at this
    simp only [Pi.neg_apply, Int.cast_neg, this, neg_sub]
  have := natAbs_valMinAbs_le_of_intCast_eq h
  simp only [Pi.neg_apply, Int.natAbs_neg] at this
  calc (((x ν - y ν).valMinAbs.natAbs : ℕ) : ℝ) ≤ ((u ν).natAbs : ℝ) := by exact_mod_cast this
    _ = |((u ν : ℤ) : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

omit [DecidableEq ι] in
/-- **The periodisation of an exponentially decaying function decays in the torus distance,
uniformly in the size of the torus.** -/
theorem abs_latticePeriodise_le {M : ℕ} [NeZero M] {g : (ι → ℤ) → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ u, |g u| ≤ C * Real.exp (-(δ * oneNorm u))) (x y : ι → ZMod M) :
    |latticePeriodise M g (y - x)| ≤
      C * (∑' u : ι → ℤ, Real.exp (-(δ / 2 * oneNorm u))) *
        Real.exp (-(δ / 2 * torusDist x y)) := by
  have hS : Summable fun u : ι → ℤ ↦ Real.exp (-(δ / 2 * oneNorm u)) := by
    simpa only [neg_mul] using summable_exp_neg_mul_oneNorm (ι := ι) (half_pos hδ)
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hg 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  set D := torusDist x y
  have hbound (u : {u : ι → ℤ // torusProj M u = y - x}) :
      ‖g u‖ ≤ C * Real.exp (-(δ / 2 * D)) * Real.exp (-(δ / 2 * oneNorm (u : ι → ℤ))) := by
    rw [Real.norm_eq_abs]
    refine (hg u).trans ?_
    have hD : D ≤ oneNorm (u : ι → ℤ) := torusDist_le_oneNorm u.2
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    nlinarith
  have hsub : Summable fun u : {u : ι → ℤ // torusProj M u = y - x} ↦
      C * Real.exp (-(δ / 2 * D)) * Real.exp (-(δ / 2 * oneNorm (u : ι → ℤ))) :=
    (hS.subtype _).mul_left _
  rw [← Real.norm_eq_abs, latticePeriodise]
  refine (tsum_of_norm_bounded hsub.hasSum hbound).trans ?_
  rw [tsum_mul_left, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (Real.exp_pos _).le
  exact hS.tsum_subtype_le _ {u | torusProj M u = y - x} fun _ ↦ (Real.exp_pos _).le

omit [DecidableEq ι] in
theorem oneNorm_zsmul (k : ℤ) (s : ι → ℤ) : oneNorm (k • s) = |(k : ℝ)| * oneNorm s := by
  simp [oneNorm, Finset.mul_sum, abs_mul]

omit [DecidableEq ι] in
theorem one_le_oneNorm {s : ι → ℤ} (hs : s ≠ 0) : 1 ≤ oneNorm s := by
  obtain ⟨μ, hμ⟩ : ∃ μ, s μ ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (funext h)
  have h1 : (1 : ℝ) ≤ |(s μ : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hμ
  exact h1.trans (Finset.single_le_sum (f := fun ν ↦ |(s ν : ℝ)|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ μ))

omit [DecidableEq ι] in
/-- The fibre of the reduction over `π u` is `u + Mℤ^ι`. -/
noncomputable def fibreEquiv (M : ℕ) [NeZero M] (u : ι → ℤ) :
    (ι → ℤ) ≃ {u' : ι → ℤ // torusProj M u' = torusProj M u} where
  toFun s := ⟨u + (M : ℤ) • s, by
    funext μ
    simp [torusProj]⟩
  invFun u' := fun μ ↦ ((u' : ι → ℤ) μ - u μ) / M
  left_inv s := by
    funext μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne M)
  right_inv u' := by
    ext μ
    have h := congrFun u'.2 μ
    simp only [torusProj] at h
    have hd : (M : ℤ) ∣ (u' : ι → ℤ) μ - u μ :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.mul_ediv_cancel' hd]
    ring

omit [DecidableEq ι] [Fintype ι] in
theorem latticePeriodise_torusProj (M : ℕ) [NeZero M] (g : (ι → ℤ) → ℝ) (u : ι → ℤ) :
    latticePeriodise M g (torusProj M u) = ∑' s : ι → ℤ, g (u + (M : ℤ) • s) := by
  rw [latticePeriodise, ← (fibreEquiv M u).tsum_eq]
  rfl

omit [DecidableEq ι] in
/-- **The periodisation converges to the function, exponentially in the size of the torus**:
`|g_M(π u) - g(u)| ≤ C S e^{δ|u|₁} e^{-δ(M - 1)}`, `S = ∑_s e^{-δ|s|₁}`. -/
theorem abs_latticePeriodise_torusProj_sub_le {M : ℕ} [NeZero M] {g : (ι → ℤ) → ℝ} {C δ : ℝ}
    (hδ : 0 < δ) (hg : ∀ u, |g u| ≤ C * Real.exp (-(δ * oneNorm u))) (u : ι → ℤ) :
    |latticePeriodise M g (torusProj M u) - g u| ≤
      C * (∑' s : ι → ℤ, Real.exp (-(δ * oneNorm s))) * Real.exp (δ * oneNorm u) *
        Real.exp (-(δ * ((M : ℝ) - 1))) := by
  have hS : Summable fun s : ι → ℤ ↦ Real.exp (-(δ * oneNorm s)) := by
    simpa only [neg_mul] using summable_exp_neg_mul_oneNorm (ι := ι) hδ
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hg 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  set K₀ := C * Real.exp (δ * oneNorm u) * Real.exp (-(δ * ((M : ℝ) - 1)))
  have hK₀ : 0 ≤ K₀ := by positivity
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hbound (s : ι → ℤ) : ‖if s = 0 then 0 else g (u + (M : ℤ) • s)‖ ≤
      K₀ * Real.exp (-(δ * oneNorm s)) := by
    split_ifs with hs
    · rw [norm_zero]
      positivity
    · rw [Real.norm_eq_abs]
      refine (hg _).trans ?_
      have h1 := one_le_oneNorm hs
      have h2 : oneNorm ((M : ℤ) • s) ≤ oneNorm (u + (M : ℤ) • s) + oneNorm u := by
        have := oneNorm_sub_le' (u + (M : ℤ) • s) u
        rwa [add_sub_cancel_left] at this
      rw [oneNorm_zsmul, Int.cast_natCast, abs_of_nonneg (by positivity)] at h2
      have h3 : (M : ℝ) * oneNorm s ≥ ((M : ℝ) - 1) + oneNorm s := by nlinarith
      simp only [K₀]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      nlinarith
  have hsum : Summable fun s : ι → ℤ ↦ g (u + (M : ℤ) • s) := by
    refine Summable.of_norm_bounded (hS.mul_left (C * Real.exp (δ * oneNorm u)))
      fun s ↦ ?_
    rw [Real.norm_eq_abs]
    refine (hg _).trans ?_
    have h2 : oneNorm ((M : ℤ) • s) ≤ oneNorm (u + (M : ℤ) • s) + oneNorm u := by
      have := oneNorm_sub_le' (u + (M : ℤ) • s) u
      rwa [add_sub_cancel_left] at this
    rw [oneNorm_zsmul, Int.cast_natCast, abs_of_nonneg (by positivity)] at h2
    have h3 : oneNorm s ≤ (M : ℝ) * oneNorm s := le_mul_of_one_le_left (oneNorm_nonneg _) hM
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    nlinarith
  rw [latticePeriodise_torusProj, hsum.tsum_eq_add_tsum_ite 0]
  simp only [smul_zero, add_zero, add_sub_cancel_left]
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (hS.mul_left K₀).hasSum hbound).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  simp only [K₀]
  ring

/-! ### The translation-invariant kernel on the torus -/

omit [DecidableEq ι] in
/-- **The translation-invariant kernel decays exponentially** when the pointed kernel does. -/
theorem abs_transKernelD_le {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ} {C δ : ℝ}
    (hδ : 0 < δ) (hK : ∀ b b', |K b b'| ≤ C * Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))))
    (μ ν : ι) (u : ι → ℤ) :
    |transKernelD K μ ν u| ≤ C * (∑' x : ι → ℤ, Real.exp (-(δ / 2 * oneNorm x))) *
      Real.exp (-(δ / 2 * oneNorm u)) := by
  have hS : Summable fun x : ι → ℤ ↦ Real.exp (-(δ / 2 * oneNorm x)) := by
    simpa only [neg_mul] using summable_exp_neg_mul_oneNorm (ι := ι) (half_pos hδ)
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hK ⟨0, μ⟩ ⟨0, μ⟩)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hbound (x : ι → ℤ) : ‖K ⟨x, μ⟩ ⟨x + u, ν⟩‖ ≤
      C * Real.exp (-(δ / 2 * oneNorm u)) * Real.exp (-(δ / 2 * oneNorm x)) := by
    rw [Real.norm_eq_abs]
    refine (hK _ _).trans ?_
    have h1 : oneNorm u ≤ oneNorm (x + u) + oneNorm x := by
      have := oneNorm_sub_le' (x + u) x
      rwa [add_sub_cancel_left] at this
    have h2 := oneNorm_nonneg x
    have h3 := oneNorm_nonneg (x + u)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le, mul_nonneg hδ.le h3, mul_nonneg hδ.le h2]
  rw [← Real.norm_eq_abs, transKernelD]
  refine (tsum_of_norm_bounded (hS.mul_left _).hasSum hbound).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  ring

/-- **The total kernel on the torus** `(ℤ/M)^ι` of a pointed kernel `K` on the links of `ℤ^ι`:
the periodisation of its translation-invariant kernel `Π_{μν}(u) = ∑_x K((x,μ),(x+u,ν))`,
`K^T(l, l') = ∑_{u ↦ x_{l'} - x_l} Π_{μ_l μ_{l'}}(u)` — the Hessian of the sum over the torus of
the translates of the pointed functional, the windings included. -/
noncomputable def torusTotalKernel (M : ℕ) (K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ)
    (l l' : LatticeLink (ι → ZMod M) ι) : ℝ :=
  latticePeriodise M (transKernelD K l.dir l'.dir) (l'.site - l.site)

omit [DecidableEq ι] in
/-- **The total kernel on the torus decays exponentially in the torus distance, uniformly in
the size of the torus.** -/
theorem exists_abs_torusTotalKernel_le {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    {C δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ b b', |K b b'| ≤ C * Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site)))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (M : ℕ) [NeZero M] (l l' : LatticeLink (ι → ZMod M) ι),
      |torusTotalKernel M K l l'| ≤ C' * Real.exp (-(δ / 4 * torusDist l.site l'.site)) := by
  set S₁ := ∑' x : ι → ℤ, Real.exp (-(δ / 2 * oneNorm x))
  set S₂ := ∑' x : ι → ℤ, Real.exp (-(δ / 2 / 2 * oneNorm x))
  have hS₁ : 0 ≤ S₁ := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  by_cases hC : 0 ≤ C
  · refine ⟨C * S₁ * S₂, by positivity, fun M _ l l' ↦ ?_⟩
    have hPi (u : ι → ℤ) : |transKernelD K l.dir l'.dir u| ≤
        C * S₁ * Real.exp (-(δ / 2 * oneNorm u)) := abs_transKernelD_le hδ hK _ _ u
    have := abs_latticePeriodise_le (M := M) (half_pos hδ) hPi l.site l'.site
    rw [torusTotalKernel]
    refine this.trans (le_of_eq ?_)
    rw [show δ / 2 / 2 = δ / 4 by ring]
    simp only [S₂, show δ / 2 / 2 = δ / 4 by ring]
  · refine ⟨0, le_rfl, fun M _ l l' ↦ ?_⟩
    exfalso
    have h0 := (abs_nonneg _).trans (hK ⟨0, l.dir⟩ ⟨0, l.dir⟩)
    exact hC (nonneg_of_mul_nonneg_left h0 (Real.exp_pos _))

omit [DecidableEq ι] in
/-- **The total kernel on the torus converges to the translation-invariant kernel,
exponentially in the size of the torus**: for the links `(x, μ)` and `(x + π u, ν)`,
`|K^T - Π_{μν}(u)| ≤ C e^{δ|u|₁/2} e^{-δ(M - 1)/2}`. -/
theorem exists_abs_torusTotalKernel_sub_le
    {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ b b', |K b b'| ≤ C * Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site)))) :
    ∃ C' : ℝ, ∀ (M : ℕ) [NeZero M] (x : ι → ZMod M) (μ ν : ι) (u : ι → ℤ),
      |torusTotalKernel M K ⟨x, μ⟩ ⟨x + torusProj M u, ν⟩ - transKernelD K μ ν u| ≤
        C' * Real.exp (δ / 2 * oneNorm u) * Real.exp (-(δ / 2 * ((M : ℝ) - 1))) := by
  set S₁ := ∑' x : ι → ℤ, Real.exp (-(δ / 2 * oneNorm x))
  refine ⟨C * S₁ * ∑' s : ι → ℤ, Real.exp (-(δ / 2 * oneNorm s)), fun M _ x μ ν u ↦ ?_⟩
  have hPi (u' : ι → ℤ) : |transKernelD K μ ν u'| ≤ C * S₁ * Real.exp (-(δ / 2 * oneNorm u')) :=
    abs_transKernelD_le hδ hK _ _ u'
  have := abs_latticePeriodise_torusProj_sub_le (M := M) (half_pos hδ) hPi u
  rw [torusTotalKernel]
  simp only [add_sub_cancel_left]
  exact this

/-! ### The reference kernel on the torus -/

section Reference

variable [LinearOrder ι]

/-- **The Hessian kernel of the reference functional on the torus** `(ℤ/M)^ι`. -/
noncomputable def torusReferenceKernel (M : ℕ) (q c m : ℝ) :
    LatticeLink (ι → ZMod M) ι → LatticeLink (ι → ZMod M) ι → ℝ :=
  torusTotalKernel M (referenceKernel q c m)

/-- **The reference kernel on the torus decays exponentially, uniformly in the torus.** -/
theorem exists_abs_torusReferenceKernel_le (q c : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (l l' : LatticeLink (ι → ZMod M) ι),
      |torusReferenceKernel M q c m l l'| ≤ C * Real.exp (-(δ * torusDist l.site l'.site)) := by
  obtain ⟨δ, hδ, C, -, hK⟩ := exists_abs_referenceKernel_le (ι := ι) q c hm
  obtain ⟨C', hC', h⟩ := exists_abs_torusTotalKernel_le hδ hK
  exact ⟨δ / 4, by positivity, C', hC', fun M _ l l' ↦ h M l l'⟩

/-- **The reference kernel on the torus converges to the translation-invariant reference
kernel, exponentially in the size of the torus.** -/
theorem exists_abs_torusReferenceKernel_sub_le (q c : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ (M : ℕ) [NeZero M] (x : ι → ZMod M) (μ ν : ι) (u : ι → ℤ),
      |torusReferenceKernel M q c m ⟨x, μ⟩ ⟨x + torusProj M u, ν⟩ -
          transKernelD (referenceKernel q c m) μ ν u| ≤
        C * Real.exp (δ * oneNorm u) * Real.exp (-(δ * ((M : ℝ) - 1))) := by
  obtain ⟨δ, hδ, C, -, hK⟩ := exists_abs_referenceKernel_le (ι := ι) q c hm
  obtain ⟨C', h⟩ := exists_abs_torusTotalKernel_sub_le hδ hK
  exact ⟨δ / 2, by positivity, C', fun M _ x μ ν u ↦ h M x μ ν u⟩

end Reference

end Periodise

/-! ### The reference Hessian on the linearised background field -/

section Coarse

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

theorem sum_link_site {M : ℕ} [NeZero M] (f : (ι → ZMod M) → ℝ) :
    ∑ l : LatticeLink (ι → ZMod M) ι, f l.site = Fintype.card ι * ∑ x, f x := by
  rw [← (LatticeLink.equivProd (X := ι → ZMod M) (ι := ι)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp [Finset.sum_const, Finset.card_univ]

variable (L N o) in
/-- **The Hessian of the reference functional on the linearised background field**: the coarse
kernel `∑_{l,l'} h_{c}(l) K^T(l, l') h_{c'}(l')`, `h_c = ψ′(0) δ_c` the abelian background field
of the unit coarse datum at `c` (W94, `IsBackgroundFieldChart.fderiv_eq_abelianBackground`) and
`K^T` the reference kernel on the fine torus `(ℤ/LN)^ι`. -/
noncomputable def coarseReferenceKernel (q c m : ℝ) (c₁ c₂ : LatticeLink (ι → ZMod N) ι) : ℂ :=
  ∑ l, ∑ l', abelianBackground L N o (Pi.single c₁ (1 : ℂ)) l *
    (torusReferenceKernel (L * N) q c m l l' : ℂ) * abelianBackground L N o (Pi.single c₂ 1) l'

theorem abelianBackground_eq_sum_single (B : LatticeLink (ι → ZMod N) ι → ℂ)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    abelianBackground L N o B l =
      ∑ c, B c * abelianBackground L N o (Pi.single c (1 : ℂ)) l := by
  unfold abelianBackground
  split_ifs with h
  · simp
  · refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Finset.sum_eq_single c' (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, smul_zero])
      (fun h ↦ absurd (Finset.mem_univ c') h), Pi.single_eq_same]
    rw [Complex.real_smul, Complex.real_smul, mul_one, mul_comm]

/-- **The quadratic form of the reference Hessian on the linearised background field**:
`∑_{l,l'} h_B(l) K^T(l, l') h_B(l') = ∑_{c,c'} B(c) B(c') K^c(c, c')`. -/
theorem sum_abelianBackground_mul_torusReferenceKernel (q c m : ℝ)
    (B : LatticeLink (ι → ZMod N) ι → ℂ) :
    ∑ l, ∑ l', abelianBackground L N o B l * (torusReferenceKernel (L * N) q c m l l' : ℂ) *
      abelianBackground L N o B l' =
      ∑ c₁, ∑ c₂, B c₁ * B c₂ * coarseReferenceKernel L N o q c m c₁ c₂ := by
  set X : LatticeLink (ι → ZMod (L * N)) ι → LatticeLink (ι → ZMod (L * N)) ι →
      LatticeLink (ι → ZMod N) ι → LatticeLink (ι → ZMod N) ι → ℂ := fun l l' c₁ c₂ ↦
    B c₁ * B c₂ * (abelianBackground L N o (Pi.single c₁ (1 : ℂ)) l *
      (torusReferenceKernel (L * N) q c m l l' : ℂ) *
        abelianBackground L N o (Pi.single c₂ (1 : ℂ)) l')
  have hL : ∀ l l', abelianBackground L N o B l * (torusReferenceKernel (L * N) q c m l l' : ℂ) *
      abelianBackground L N o B l' = ∑ c₁, ∑ c₂, X l l' c₁ c₂ := by
    intro l l'
    rw [abelianBackground_eq_sum_single (L := L) (N := N) (o := o) B l,
      abelianBackground_eq_sum_single (L := L) (N := N) (o := o) B l', Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    simp only [X]
    ring
  have hR : ∀ c₁ c₂, B c₁ * B c₂ * coarseReferenceKernel L N o q c m c₁ c₂ =
      ∑ l, ∑ l', X l l' c₁ c₂ := by
    intro c₁ c₂
    simp only [coarseReferenceKernel, Finset.mul_sum, X]
  simp_rw [hL, hR]
  calc ∑ l, ∑ l', ∑ c₁, ∑ c₂, X l l' c₁ c₂ = ∑ l, ∑ c₁, ∑ l', ∑ c₂, X l l' c₁ c₂ :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = ∑ c₁, ∑ l, ∑ l', ∑ c₂, X l l' c₁ c₂ := Finset.sum_comm
    _ = ∑ c₁, ∑ l, ∑ c₂, ∑ l', X l l' c₁ c₂ :=
        Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = ∑ c₁, ∑ c₂, ∑ l, ∑ l', X l l' c₁ c₂ :=
        Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_comm

omit [NeZero L] in
/-- **The reference Hessian on the linearised background field decays exponentially between the
blocks, uniformly in the volume**: from the volume-uniform decay of the linearised background
field (W94 (T2), `exists_norm_abelianBackground_le`, from Wave 2A (T1)) and of the reference
kernel on the torus. -/
theorem exists_norm_coarseReferenceKernel_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (q c : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (c₁ c₂ : LatticeLink (ι → ZMod N) ι),
      ‖coarseReferenceKernel L N o q c m c₁ c₂‖ ≤
        C * Real.exp (-(δ * torusDist (torusBlockCenter L N c₁.site)
          (torusBlockCenter L N c₂.site))) := by
  obtain ⟨Ch, δh, hCh, hδh, hh⟩ := exists_norm_abelianBackground_le (A := ℂ) L ho ho'
  obtain ⟨δK, hδK, CK, hCK, hK⟩ := exists_abs_torusReferenceKernel_le (ι := ι) q c hm
  set δ₀ := min δh δK
  have hδ₀ : 0 < δ₀ := lt_min hδh hδK
  set T := (2 / (1 - Real.exp (-(δ₀ / 2)))) ^ Fintype.card ι
  have hT : 0 ≤ T := by
    have : Real.exp (-(δ₀ / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 0 < 1 - Real.exp (-(δ₀ / 2)) := by linarith
    positivity
  refine ⟨δ₀ / 2, by positivity, Ch ^ 2 * CK * (Fintype.card ι * T) ^ 2, by positivity,
    fun N _ c₁ c₂ ↦ ?_⟩
  set x₁ := torusBlockCenter L N c₁.site
  set x₂ := torusBlockCenter L N c₂.site
  set D := torusDist x₁ x₂
  have hsingle (c₀ : LatticeLink (ι → ZMod N) ι) (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖abelianBackground L N o (Pi.single c₀ (1 : ℂ)) l‖ ≤
        Ch * Real.exp (-(δh * torusDist l.site (torusBlockCenter L N c₀.site))) := by
    refine (hh N _ l).trans (le_of_eq ?_)
    rw [Finset.sum_eq_single c₀ (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, norm_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ c₀) h), Pi.single_eq_same, norm_one, mul_one]
  have hdn (x y : ι → ZMod (L * N)) : 0 ≤ torusDist x y :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hexp (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (d : ℝ) (hd : 0 ≤ d) :
      Real.exp (-(b * d)) ≤ Real.exp (-(a * d)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hab hd))
  have hterm (l l' : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖abelianBackground L N o (Pi.single c₁ (1 : ℂ)) l *
        (torusReferenceKernel (L * N) q c m l l' : ℂ) *
          abelianBackground L N o (Pi.single c₂ (1 : ℂ)) l'‖ ≤
        Ch ^ 2 * CK * Real.exp (-(δ₀ / 2 * D)) *
          (Real.exp (-(δ₀ / 2 * torusDist l.site x₁)) *
            Real.exp (-(δ₀ / 2 * torusDist l.site l'.site))) := by
    have d1 := hdn l.site x₁
    have d2 := hdn l.site l'.site
    have d3 := hdn l'.site x₂
    have hD : D ≤ torusDist l.site x₁ + torusDist l.site l'.site + torusDist l'.site x₂ := by
      have t1 := torusDist_triangle x₁ l.site x₂
      have t2 := torusDist_triangle l.site l'.site x₂
      rw [torusDist_comm x₁ l.site] at t1
      linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖abelianBackground L N o (Pi.single c₁ (1 : ℂ)) l‖ *
          |torusReferenceKernel (L * N) q c m l l'| *
            ‖abelianBackground L N o (Pi.single c₂ (1 : ℂ)) l'‖
        ≤ (Ch * Real.exp (-(δ₀ * torusDist l.site x₁))) *
            (CK * Real.exp (-(δ₀ * torusDist l.site l'.site))) *
              (Ch * Real.exp (-(δ₀ * torusDist l'.site x₂))) := by
          gcongr
          · exact (hsingle c₁ l).trans (mul_le_mul_of_nonneg_left
              (hexp _ _ hδ₀.le (min_le_left _ _) _ d1) hCh)
          · exact (hK (L * N) l l').trans (mul_le_mul_of_nonneg_left
              (hexp _ _ hδ₀.le (min_le_right _ _) _ d2) hCK)
          · exact (hsingle c₂ l').trans (mul_le_mul_of_nonneg_left
              (hexp _ _ hδ₀.le (min_le_left _ _) _ d3) hCh)
      _ = Ch ^ 2 * CK * Real.exp (-(δ₀ * (torusDist l.site x₁ + torusDist l.site l'.site +
            torusDist l'.site x₂))) := by
          rw [show -(δ₀ * (torusDist l.site x₁ + torusDist l.site l'.site +
            torusDist l'.site x₂)) = -(δ₀ * torusDist l.site x₁) +
              -(δ₀ * torusDist l.site l'.site) + -(δ₀ * torusDist l'.site x₂) by ring,
            Real.exp_add, Real.exp_add]
          ring
      _ ≤ Ch ^ 2 * CK * (Real.exp (-(δ₀ / 2 * D)) *
            (Real.exp (-(δ₀ / 2 * torusDist l.site x₁)) *
              Real.exp (-(δ₀ / 2 * torusDist l.site l'.site)))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hD hδ₀.le]
      _ = _ := by ring
  have hsum1 (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ∑ l' : LatticeLink (ι → ZMod (L * N)) ι, Real.exp (-(δ₀ / 2 * torusDist l.site l'.site)) ≤
        Fintype.card ι * T := by
    rw [sum_link_site (fun y ↦ Real.exp (-(δ₀ / 2 * torusDist l.site y)))]
    exact mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_le l.site (by positivity))
      (Nat.cast_nonneg _)
  have hsum2 : ∑ l : LatticeLink (ι → ZMod (L * N)) ι,
      Real.exp (-(δ₀ / 2 * torusDist l.site x₁)) ≤ Fintype.card ι * T := by
    rw [sum_link_site (fun y ↦ Real.exp (-(δ₀ / 2 * torusDist y x₁)))]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp_rw [torusDist_comm _ x₁]
    exact sum_exp_neg_mul_torusDist_le x₁ (by positivity)
  rw [coarseReferenceKernel]
  calc ‖∑ l, ∑ l', abelianBackground L N o (Pi.single c₁ (1 : ℂ)) l *
        (torusReferenceKernel (L * N) q c m l l' : ℂ) *
          abelianBackground L N o (Pi.single c₂ (1 : ℂ)) l'‖
      ≤ ∑ l : LatticeLink (ι → ZMod (L * N)) ι, ∑ l' : LatticeLink (ι → ZMod (L * N)) ι,
          Ch ^ 2 * CK * Real.exp (-(δ₀ / 2 * D)) *
            (Real.exp (-(δ₀ / 2 * torusDist l.site x₁)) *
              Real.exp (-(δ₀ / 2 * torusDist l.site l'.site))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun l' _ ↦ hterm l l'))
    _ = Ch ^ 2 * CK * Real.exp (-(δ₀ / 2 * D)) *
          ∑ l : LatticeLink (ι → ZMod (L * N)) ι, (Real.exp (-(δ₀ / 2 * torusDist l.site x₁)) *
            ∑ l' : LatticeLink (ι → ZMod (L * N)) ι,
              Real.exp (-(δ₀ / 2 * torusDist l.site l'.site))) := by
        simp only [Finset.mul_sum]
    _ ≤ Ch ^ 2 * CK * Real.exp (-(δ₀ / 2 * D)) *
          ∑ l : LatticeLink (ι → ZMod (L * N)) ι, (Real.exp (-(δ₀ / 2 * torusDist l.site x₁)) *
            (Fintype.card ι * T)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (hsum1 l) (Real.exp_pos _).le) (by positivity)
    _ ≤ Ch ^ 2 * CK * Real.exp (-(δ₀ / 2 * D)) * ((Fintype.card ι * T) * (Fintype.card ι * T)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum2 (by positivity))
          (by positivity)
    _ = Ch ^ 2 * CK * (Fintype.card ι * T) ^ 2 * Real.exp (-(δ₀ / 2 * D)) := by ring

end Coarse

end LatticeGauge
