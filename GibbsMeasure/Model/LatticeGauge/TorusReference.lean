/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ReferenceKernel
public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# The reference Hessian on the torus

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
  exact hS.tsum_subtype_le _ _ fun _ ↦ (Real.exp_pos _).le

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

omit [DecidableEq ι] in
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

end LatticeGauge
