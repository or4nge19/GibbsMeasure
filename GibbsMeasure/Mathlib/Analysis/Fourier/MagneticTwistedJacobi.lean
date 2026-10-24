/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTwistedInverse
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTransgression

/-!
# Magnetic inverses of summable families and the Jacobi integral

The magnetic inverse for small field of `MagneticTwistedInverse` is extended from finitely
supported families to **families of summable kernels with a second-order jet in the field**
(`HasTwistedJet`: `h(s) = J₀ + s J₁ + s² J₂ + R(s)` for `|s| ≤ 1`, kernels `J_i` with exponential
moments, `∑_v e^{ε|v|₁} ‖R(s)(v)‖ ≤ B |s|³`), uniformly along a segment of such families, and the
Jacobi integral `Λ(s) = ∫₀¹ tr (A_t(s)⁻¹ ⋆_s (A₁(s) - A₀(s)))(0) dt` along the segment
`A_t = (1 - t) A₀ + t A₁` is expanded to second order in the field.

## Main results

* `norm_invKernelT_le`, `ExpMoments.exists_norm_invKernelT_le`, `tconv_one_invKernelT`,
  `tconv_invKernelT_one`: **Wiener's lemma for kernels with exponential moments**: if the symbol
  `symbT k` of a kernel with exponential moments of rate `ε > 0` is invertible everywhere, its
  inverse Fourier coefficients `invKernelT k` decay exponentially and invert `k` for the
  zero-field product (finitely supported truncations `truncK`, the contour shift of
  `invKernel`, and `isUnit_and_norm_ringInverse_le`); `exists_norm_inverse_symbT_le`: the inverse
  symbol is bounded (`exists_mem_brillouinZone_symbT_eq`).
* `TJet`, `TJet.mul`, `TJet.inv`, `TJet.mul_inv`, `TJet.symb_mul`, `TJet.symb_inv`: **jets of
  summable kernels**, their truncated product and inverse: `J ⋆ J⁻¹ = δ₀`, the symbol of the
  product is `MagneticSymbol.star` of the symbols and the symbol of the inverse jet is
  `MagneticSymbol.starInv` of the symbol; `TJet.symb_add`, `TJet.symb_sub`, `TJet.symb_smul`,
  `TJet.symb_segment`.
* `TJet.norm_mul_sub_le`: **jets realise the truncated product**: in the weighted twisted algebra
  of phase `s θ`, `J(s) K(s) = (J ⋆ K)(s) + O(|s|³)` with the constant `63 (1 + ‖Θ‖₁)³ N²`, `N` a
  bound on the moment norms (`momentNorm`) of order at most `3` of the kernels.
* `HasTwistedJet.add`, `HasTwistedJet.mul`, `HasTwistedJet.sub`, `HasTwistedJet.segment`: sums,
  differences, segments and twisted products `h(s) ⋆_s g(s)` of families with jets have the
  corresponding jets, of symbols `+` and `MagneticSymbol.star` of the symbols.
* `HasTwistedJet.inverse_of_momentNorm_le`, `HasTwistedJet.exists_inverse`: **the magnetic
  inverse of a family with a jet**: for `|s| ≤ s₀` and a smaller rate, `h(s)` is a unit and
  `h(s)⁻¹ = J⁻¹(s) + O(|s|³)`, with `s₀` and the constant explicit in `N` and `B`.
* `HasTwistedJet.exists_inverse_segment`: **uniformity along a segment**: if the symbols of the
  zero-field kernels of the segment of jets are invertible for every `t ∈ [0, 1]`, one rate, one
  `s₀` and one constant serve all `t` (`exists_norm_inverse_symbT_segment_le`: compactness of
  `[0, 1] × [-π, π]^ι`; `TJet.momentNorm_inv_le`: moment bounds of the inverse jet).
* `HasTwistedJet.exists_jacobi_expansion`: **the second-order expansion of the Jacobi
  integral**: `Λ(s) = ∑_{j ≤ 2} s^j ∫₀¹ Tr_□ (starInv Θ (J_t) ⋆ (J₁ - J₀))_j dt + O(|s|³)`, `J_t`
  the segment of the symbol jets, the coefficient of `s²` being
  `MagneticSymbol.regulatorTransgression Θ 0 (symb J₀) (symb J₁)`
  (`MagneticSymbol.regulatorTransgression_zero`); for the segment from the part of degree zero of
  a jet it is `MagneticSymbol.coarseLogDetTransgression`
  (`MagneticSymbol.regulatorTransgression_degreeZeroPart`). `traceCell_symbT`:
  `Tr_□ (symbT k) = tr k(0)`; `continuousOn_taylorCoeff`: the coefficients are continuous in `t`.
  No antisymmetry of `Θ` is used.
* `IsExpFamily.exists_hasTwistedJet`: exponential families are the finitely supported case.

Searched: Mathlib at the pin (no Wiener lemma, Beurling algebra or weighted `ℓ¹` group algebra;
used `NormedRing.inverse_continuousAt`, `Units.oneSub`, `TendstoUniformlyOn.continuousOn`,
`integral_tsum_of_summable_integral_norm`, `IsCompact.exists_bound_of_continuousOn`); carrier:
`invKernel`, `integral_invKernelIntegrand_shift`, `smul_integral_exp_smul_one`
(`MagneticInverseKernel`), `TwistedL1`, `ExpMoments`, `symbT`, `symbT_tconv_phaseCoeff₁`,
`symbT_tconv_phaseCoeff₂`, `integral_exp_smul_symbT`, `KJet.invK₀` (`MagneticTwistedInverse`),
`MagneticSymbol.starInv`, `MagneticSymbol.regulatorTransgression`,
`MagneticSymbol.coarseLogDetTransgression` (`MagneticTransgression`).
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace MagneticKernel

/-! ### Tilts and truncations -/

section Tilt

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The exponential tilt** `v ↦ e^{s·v} k(v)`: its symbol at `κ` is the symbol of `k` at the
complex momentum `κ + is`. -/
noncomputable def tilt (s : ι → ℝ) (k : (ι → ℤ) → Matrix n n ℂ) (v : ι → ℤ) : Matrix n n ℂ :=
  (Real.exp (dotInt s v) : ℂ) • k v

theorem norm_tilt (s : ι → ℝ) (k : (ι → ℤ) → Matrix n n ℂ) (v : ι → ℤ) :
    ‖tilt s k v‖ = Real.exp (dotInt s v) * ‖k v‖ := by
  rw [tilt, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

omit [Fintype n] [DecidableEq n] in
theorem tilt_zero (k : (ι → ℤ) → Matrix n n ℂ) : tilt 0 k = k := by
  funext v
  simp [tilt, dotInt]

omit [Fintype n] [DecidableEq n] in
theorem dotInt_le (s : ι → ℝ) (v : ι → ℤ) : dotInt s v ≤ ‖s‖ * ∑ a, |(v a : ℝ)| := by
  rw [dotInt, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  calc s a * v a ≤ |s a * v a| := le_abs_self _
    _ = |s a| * |(v a : ℝ)| := abs_mul _ _
    _ ≤ ‖s‖ * |(v a : ℝ)| := mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm s a) (abs_nonneg _)

omit [Fintype n] [DecidableEq n] in
theorem exp_dotInt_le {s : ι → ℝ} {δ : ℝ} (hs : ‖s‖ ≤ δ) (v : ι → ℤ) :
    Real.exp (dotInt s v) ≤ Real.exp (δ * ∑ a, |(v a : ℝ)|) :=
  Real.exp_le_exp.2 ((dotInt_le s v).trans (mul_le_mul_of_nonneg_right hs
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))

theorem norm_tilt_le {s : ι → ℝ} {δ : ℝ} (hs : ‖s‖ ≤ δ) (k : (ι → ℤ) → Matrix n n ℂ)
    (v : ι → ℤ) : ‖tilt s k v‖ ≤ Real.exp (δ * ∑ a, |(v a : ℝ)|) * ‖k v‖ := by
  rw [norm_tilt]
  exact mul_le_mul_of_nonneg_right (exp_dotInt_le hs v) (norm_nonneg _)

theorem norm_le_exp_mul_norm {δ : ℝ} (hδ : 0 ≤ δ) (k : (ι → ℤ) → Matrix n n ℂ) (v : ι → ℤ) :
    ‖k v‖ ≤ Real.exp (δ * ∑ a, |(v a : ℝ)|) * ‖k v‖ :=
  le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hδ
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))

omit [Fintype n] [DecidableEq n] in
/-- The symbol of a finitely supported kernel at the complex momentum `κ + is` is the symbol of
its tilt. -/
theorem complexSymb_complexMomentum (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ s : ι → ℝ) :
    complexSymb k (complexMomentum κ s) = symbT (tilt s ⇑k) κ := by
  rw [complexSymb, symbT, tsum_eq_sum (s := k.support) fun v hv ↦ by
    simp [tilt, Finsupp.notMem_support_iff.1 hv, monoSymbol]]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have e : exp (-cdotInt (complexMomentum κ s) w * I) =
      exp (-(dotInt κ w : ℂ) * I) * (Real.exp (dotInt s w) : ℂ) := by
    rw [cdotInt_complexMomentum, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    linear_combination (-(dotInt s w : ℂ)) * I_sq
  rw [e, monoSymbol, tilt, smul_smul]

theorem invKernelIntegrand_complexMomentum (k : (ι → ℤ) →₀ Matrix n n ℂ) (v : ι → ℤ)
    (κ s : ι → ℝ) : invKernelIntegrand k v (complexMomentum κ s) =
      exp (cdotInt (complexMomentum κ s) v * I) • Ring.inverse (symbT (tilt s ⇑k) κ) := by
  rw [invKernelIntegrand, complexSymb_complexMomentum]

/-- The truncation `∑_{w ∈ F} δ_w k(w)` of a kernel to a finite set. -/
noncomputable def truncK (k : (ι → ℤ) → Matrix n n ℂ) (F : Finset (ι → ℤ)) :
    (ι → ℤ) →₀ Matrix n n ℂ :=
  ∑ w ∈ F, Finsupp.single w (k w)

omit [Fintype n] [DecidableEq n] in
theorem truncK_apply (k : (ι → ℤ) → Matrix n n ℂ) (F : Finset (ι → ℤ)) (v : ι → ℤ) :
    truncK k F v = if v ∈ F then k v else 0 := by
  classical
  simp [truncK, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem norm_symbT_le {k : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖)
    (κ : ι → ℝ) : ‖symbT k κ‖ ≤ ∑' v, ‖k v‖ :=
  (norm_tsum_le_tsum_norm (hk.congr fun v ↦ (norm_monoSymbol v (k v) κ).symm)).trans
    (le_of_eq (tsum_congr fun v ↦ norm_monoSymbol v (k v) κ))

theorem symbT_sub {k l : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖)
    (hl : Summable fun v ↦ ‖l v‖) (κ : ι → ℝ) :
    symbT (k - l) κ = symbT k κ - symbT l κ := by
  rw [sub_eq_add_neg, symbT_add hk (hl.congr fun v ↦ by simp), symbT_neg, sub_eq_add_neg]

/-- The inverse of an invertible symbol of a summable kernel is continuous. -/
theorem continuous_ringInverse_symbT {k : (ι → ℤ) → Matrix n n ℂ}
    (hk : Summable fun v ↦ ‖k v‖) (hu : ∀ κ, IsUnit (symbT k κ)) :
    Continuous fun κ ↦ Ring.inverse (symbT k κ) := by
  refine continuous_iff_continuousAt.2 fun κ ↦ ?_
  have h := NormedRing.inverse_continuousAt (hu κ).unit
  rw [(hu κ).unit_spec] at h
  exact h.comp (continuous_symbT hk).continuousAt

/-- The resolvent identity bound `‖A⁻¹ - B⁻¹‖ ≤ ‖A⁻¹‖ ‖B - A‖ ‖B⁻¹‖`. -/
theorem norm_ringInverse_sub_le {R : Type*} [NormedRing R] {A B : R} (hA : IsUnit A)
    (hB : IsUnit B) :
    ‖Ring.inverse A - Ring.inverse B‖ ≤ ‖Ring.inverse A‖ * ‖B - A‖ * ‖Ring.inverse B‖ := by
  have e : Ring.inverse A - Ring.inverse B = Ring.inverse A * (B - A) * Ring.inverse B := by
    rw [mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel B hB, mul_one,
      Ring.inverse_mul_cancel A hA, one_mul]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- A summable nonnegative family has arbitrarily small tails `∑_{v ∉ F} g(v)`. -/
theorem exists_finset_tsum_ite_le {α : Type*} [DecidableEq α] {g : α → ℝ} (hg : Summable g)
    (hg0 : ∀ v, 0 ≤ g v) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset α, ∑' v, (if v ∈ F then 0 else g v) ≤ η := by
  obtain ⟨F, hF⟩ := hg.vanishing (Metric.ball_mem_nhds (0 : ℝ) hη)
  refine ⟨F, Real.tsum_le_of_sum_le (fun v ↦ by dsimp only; split_ifs <;> simp [hg0])
    fun u ↦ ?_⟩
  have h1 : ∑ x ∈ u, (if x ∈ F then 0 else g x) = ∑ x ∈ u with x ∉ F, g x := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp_all
  have h2 := hF (u.filter fun x ↦ x ∉ F) (Finset.disjoint_left.2 fun x hx hxF ↦
    (Finset.mem_filter.1 hx).2 hxF)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h2
  rw [h1]
  exact (le_abs_self _).trans h2.le

end Tilt

/-! ### The Wiener lemma for summable kernels -/

section Wiener

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Fourier coefficients of the inverse symbol of a summable kernel**:
`k⁻¹(v) = (2π)^{-d} ∫_{[-π, π]^ι} e^{iκ·v} (symbT k κ)⁻¹ dκ`. -/
noncomputable def invKernelT (k : (ι → ℤ) → Matrix n n ℂ) (v : ι → ℤ) : Matrix n n ℂ :=
  ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ •
    ∫ κ in brillouinZone ι, exp ((dotInt κ v : ℂ) * I) • Ring.inverse (symbT k κ)

/-- **The Wiener lemma with exponential weights**: if the symbol of a kernel with
`∑_v e^{δ|v|₁} ‖k(v)‖ < ∞` is invertible with `‖(symbT k κ)⁻¹‖ ≤ M`, and the tilts by
`‖s‖ ≤ δ` move it by at most `1/(4M)`, then the Fourier coefficients of the inverse symbol decay:
`‖k⁻¹(v)‖ ≤ 2M e^{-δ|v|₁}`. The contour is shifted to `Im κ = s` through the finitely supported
truncations (`integral_invKernelIntegrand_shift`), which converge uniformly on the strip. -/
theorem norm_invKernelT_le {k : (ι → ℤ) → Matrix n n ℂ} {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hk : Summable fun v ↦ Real.exp (δ * ∑ a, |(v a : ℝ)|) * ‖k v‖)
    (hu : ∀ κ, IsUnit (symbT k κ)) (hMb : ∀ κ, ‖Ring.inverse (symbT k κ)‖ ≤ M)
    (hpert : ∀ s : ι → ℝ, ‖s‖ ≤ δ → ∑' v, |Real.exp (dotInt s v) - 1| * ‖k v‖ ≤ 1 / (4 * M))
    (v : ι → ℤ) : ‖invKernelT k v‖ ≤ 2 * M * Real.exp (-δ * ∑ a, |(v a : ℝ)|) := by
  set V := ∑ a, |(v a : ℝ)| with hV
  set g : (ι → ℤ) → ℝ := fun w ↦ Real.exp (δ * ∑ a, |(w a : ℝ)|) * ‖k w‖ with hg
  have hg0 (w : ι → ℤ) : 0 ≤ g w := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hite0 (F : Finset (ι → ℤ)) (w : ι → ℤ) : 0 ≤ (if w ∈ F then (0 : ℝ) else g w) := by
    split_ifs
    exacts [le_rfl, hg0 w]
  have hite_le (F : Finset (ι → ℤ)) (w : ι → ℤ) : (if w ∈ F then (0 : ℝ) else g w) ≤ g w := by
    split_ifs
    exacts [hg0 w, le_rfl]
  have hk1 : Summable fun w ↦ ‖k w‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_le_exp_mul_norm hδ.le k) hk
  have htilt (s : ι → ℝ) (hs : ‖s‖ ≤ δ) : Summable fun w ↦ ‖tilt s k w‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_tilt_le hs k) hk
  -- the tilts of `k` are close to `k`
  have hclose (s : ι → ℝ) (hs : ‖s‖ ≤ δ) (κ : ι → ℝ) :
      ‖symbT (tilt s k) κ - symbT k κ‖ ≤ 1 / (4 * M) := by
    rw [← symbT_sub (htilt s hs) hk1]
    have hd : Summable fun w ↦ ‖(tilt s k - k) w‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun w ↦ (norm_sub_le _ _).trans (add_le_add (norm_tilt_le hs k w)
          (norm_le_exp_mul_norm hδ.le k w))) (hk.add hk)
    refine (norm_symbT_le hd κ).trans (le_trans (le_of_eq (tsum_congr fun w ↦ ?_))
      (hpert s hs))
    have e : (Real.exp (dotInt s w) : ℂ) • k w - k w =
        ((Real.exp (dotInt s w) - 1 : ℝ) : ℂ) • k w := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [Pi.sub_apply, tilt, e, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  -- the truncations, their tilts, and the tails
  have htrunc (F : Finset (ι → ℤ)) (s : ι → ℝ) (hs : ‖s‖ ≤ δ) (κ : ι → ℝ) :
      ‖symbT (tilt s ⇑(truncK k F)) κ - symbT (tilt s k) κ‖ ≤
        ∑' w, (if w ∈ F then 0 else g w) := by
    have he : tilt s ⇑(truncK k F) - tilt s k =
        fun w ↦ if w ∈ F then 0 else -tilt s k w := by
      funext w
      simp only [Pi.sub_apply, tilt, truncK_apply]
      split_ifs <;> simp
    have hb (w : ι → ℤ) : ‖(if w ∈ F then (0 : Matrix n n ℂ) else -tilt s k w)‖ ≤
        (if w ∈ F then 0 else g w) := by
      split_ifs
      · simp
      · rw [norm_neg]
        exact norm_tilt_le hs k w
    have hgs : Summable fun w ↦ (if w ∈ F then 0 else g w) :=
      Summable.of_nonneg_of_le (hite0 F) (hite_le F) hk
    have hs1 : Summable fun w ↦ ‖tilt s ⇑(truncK k F) w‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun w ↦ by
        simp only [tilt, truncK_apply]
        split_ifs
        · exact norm_tilt_le hs k w
        · simp only [smul_zero, norm_zero]
          exact hg0 w) hk
    rw [← symbT_sub hs1 (htilt s hs), he]
    exact (norm_symbT_le (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hgs) κ).trans
      (Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hgs) hgs)
  -- invertibility near `k`
  have hinv (B : Matrix n n ℂ) (κ : ι → ℝ) (hB : ‖B - symbT k κ‖ ≤ 1 / (2 * M)) :
      IsUnit B ∧ ‖Ring.inverse B‖ ≤ 2 * M :=
    isUnit_and_norm_ringInverse_le (hu κ) (hMb κ) (by
      calc M * ‖B - symbT k κ‖ ≤ M * (1 / (2 * M)) := by gcongr
        _ = 1 / 2 := by field_simp)
  have hgoodk (s : ι → ℝ) (hs : ‖s‖ ≤ δ) (κ : ι → ℝ) :
      IsUnit (symbT (tilt s k) κ) ∧ ‖Ring.inverse (symbT (tilt s k) κ)‖ ≤ 2 * M :=
    hinv _ κ ((hclose s hs κ).trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith))
  have hgoodF (F : Finset (ι → ℤ)) (hF : ∑' w, (if w ∈ F then 0 else g w) ≤ 1 / (4 * M))
      (s : ι → ℝ) (hs : ‖s‖ ≤ δ) (κ : ι → ℝ) :
      IsUnit (symbT (tilt s ⇑(truncK k F)) κ) ∧
        ‖Ring.inverse (symbT (tilt s ⇑(truncK k F)) κ)‖ ≤ 2 * M := by
    refine hinv _ κ ?_
    calc ‖symbT (tilt s ⇑(truncK k F)) κ - symbT k κ‖
        ≤ ‖symbT (tilt s ⇑(truncK k F)) κ - symbT (tilt s k) κ‖ +
          ‖symbT (tilt s k) κ - symbT k κ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 / (4 * M) + 1 / (4 * M) := add_le_add ((htrunc F s hs κ).trans hF) (hclose s hs κ)
      _ = 1 / (2 * M) := by field_simp; ring
  -- the shift
  set s : ι → ℝ := fun a ↦ if 0 ≤ v a then δ else -δ with hsdef
  have hs : ‖s‖ ≤ δ := by
    refine (pi_norm_le_iff_of_nonneg hδ.le).2 fun a ↦ ?_
    simp only [hsdef]
    split_ifs <;> simp [abs_of_pos hδ]
  have hsv : dotInt s v = δ * V := by
    simp only [dotInt, hsdef, hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]
    · rw [abs_of_neg (by exact_mod_cast not_le.1 h)]
      ring
  have hts (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖t • s‖ ≤ δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg s]
  set Ψ : ((ι → ℤ) → Matrix n n ℂ) → (ι → ℝ) → (ι → ℝ) → Matrix n n ℂ :=
    fun K s' κ ↦ exp (cdotInt (complexMomentum κ s') v * I) • Ring.inverse (symbT (tilt s' K) κ)
    with hΨ
  have hnexp (s' : ι → ℝ) (κ : ι → ℝ) :
      ‖exp (cdotInt (complexMomentum κ s') v * I)‖ = Real.exp (-dotInt s' v) := by
    rw [cdotInt_complexMomentum, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  -- the shift for the truncations
  have hshiftF (F : Finset (ι → ℤ)) (hF : ∑' w, (if w ∈ F then 0 else g w) ≤ 1 / (4 * M)) :
      ∫ κ in brillouinZone ι, Ψ (⇑(truncK k F)) s κ =
        ∫ κ in brillouinZone ι, Ψ (⇑(truncK k F)) 0 κ := by
    have h := integral_invKernelIntegrand_shift (truncK k F) v s fun t ht κ ↦ by
      rw [complexSymb_complexMomentum]
      exact (hgoodF F hF _ (hts t ht) κ).1
    simp only [invKernelIntegrand_complexMomentum] at h
    exact h
  -- the approximation
  have happrox (F : Finset (ι → ℤ)) (hF : ∑' w, (if w ∈ F then 0 else g w) ≤ 1 / (4 * M))
      (s' : ι → ℝ) (hs' : ‖s'‖ ≤ δ) :
      ‖(∫ κ in brillouinZone ι, Ψ (⇑(truncK k F)) s' κ) - ∫ κ in brillouinZone ι, Ψ k s' κ‖ ≤
        (Real.exp (δ * V) * (2 * M * (2 * M) * ∑' w, (if w ∈ F then 0 else g w))) *
          volume.real (brillouinZone ι) := by
    have hFs : Summable fun w ↦ ‖(⇑(truncK k F)) w‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun w ↦ by
        rw [truncK_apply]; split_ifs <;> simp) hk1
    have hu0 (K : (ι → ℤ) → Matrix n n ℂ) (hK : ∀ κ, IsUnit (symbT (tilt 0 K) κ)) (κ : ι → ℝ) :
        IsUnit (symbT K κ) := by
      simpa [tilt_zero] using hK κ
    have huF : ∀ κ, IsUnit (symbT (tilt s' ⇑(truncK k F)) κ) :=
      fun κ ↦ (hgoodF F hF s' hs' κ).1
    have huk : ∀ κ, IsUnit (symbT (tilt s' k) κ) := fun κ ↦ (hgoodk s' hs' κ).1
    have hs1F : Summable fun w ↦ ‖tilt s' ⇑(truncK k F) w‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun w ↦ by
        simp only [tilt, truncK_apply]
        split_ifs
        · exact norm_tilt_le hs' k w
        · simp only [smul_zero, norm_zero]
          exact hg0 w) hk
    have hcF : Continuous (Ψ (⇑(truncK k F)) s') := by
      have he : Continuous fun κ : ι → ℝ ↦ exp (cdotInt (complexMomentum κ s') v * I) := by
        simp only [cdotInt_complexMomentum]
        unfold dotInt
        fun_prop
      exact he.smul (continuous_ringInverse_symbT hs1F huF)
    have hck : Continuous (Ψ k s') := by
      have he : Continuous fun κ : ι → ℝ ↦ exp (cdotInt (complexMomentum κ s') v * I) := by
        simp only [cdotInt_complexMomentum]
        unfold dotInt
        fun_prop
      exact he.smul (continuous_ringInverse_symbT (htilt s' hs') huk)
    have hiF : Integrable (Ψ (⇑(truncK k F)) s') (volume.restrict (brillouinZone ι)) :=
      hcF.continuousOn.integrableOn_compact isCompact_brillouinZone
    have hik : Integrable (Ψ k s') (volume.restrict (brillouinZone ι)) :=
      hck.continuousOn.integrableOn_compact isCompact_brillouinZone
    rw [← integral_sub hiF hik]
    refine norm_setIntegral_le_of_norm_le_const isCompact_brillouinZone.measure_lt_top
      fun κ _ ↦ ?_
    simp only [hΨ, ← smul_sub]
    rw [norm_smul, hnexp]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (norm_nonneg _) (Real.exp_pos _).le
    · have := dotInt_le (-s') v
      simp only [dotInt, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, norm_neg] at this ⊢
      nlinarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ abs_nonneg (v a : ℝ)]
    · refine (norm_ringInverse_sub_le (hgoodF F hF s' hs' κ).1 (hgoodk s' hs' κ).1).trans ?_
      have h1 := (hgoodF F hF s' hs' κ).2
      have h2 := (hgoodk s' hs' κ).2
      have h3 : ‖symbT (tilt s' k) κ - symbT (tilt s' ⇑(truncK k F)) κ‖ ≤
          ∑' w, (if w ∈ F then 0 else g w) := by
        rw [norm_sub_rev]
        exact htrunc F s' hs' κ
      calc ‖Ring.inverse (symbT (tilt s' ⇑(truncK k F)) κ)‖ *
            ‖symbT (tilt s' k) κ - symbT (tilt s' ⇑(truncK k F)) κ‖ *
            ‖Ring.inverse (symbT (tilt s' k) κ)‖
          ≤ (2 * M) * (∑' w, (if w ∈ F then 0 else g w)) * (2 * M) := by gcongr
        _ = 2 * M * (2 * M) * ∑' w, (if w ∈ F then 0 else g w) := by ring
  -- the shift for `k`
  have hshift : ∫ κ in brillouinZone ι, Ψ k s κ = ∫ κ in brillouinZone ι, Ψ k 0 κ := by
    refine eq_of_forall_dist_le fun η hη ↦ ?_
    set W := Real.exp (δ * V) * (2 * M * (2 * M)) * volume.real (brillouinZone ι) with hW
    have hW0 : 0 < W + 1 := by
      have : 0 ≤ W := by positivity
      linarith
    obtain ⟨F, hF⟩ := exists_finset_tsum_ite_le hk hg0
      (lt_min (show 0 < 1 / (4 * M) by positivity) (show 0 < η / (2 * (W + 1)) by positivity))
    have hF1 := hF.trans (min_le_left _ _)
    have hF2 := hF.trans (min_le_right _ _)
    have h0 : ‖(0 : ι → ℝ)‖ ≤ δ := by simpa using hδ.le
    have e1 := happrox F hF1 s hs
    have e2 := happrox F hF1 0 h0
    rw [hshiftF F hF1] at e1
    rw [dist_eq_norm]
    have hT0 : 0 ≤ ∑' w, (if w ∈ F then 0 else g w) := tsum_nonneg (hite0 F)
    calc ‖(∫ κ in brillouinZone ι, Ψ k s κ) - ∫ κ in brillouinZone ι, Ψ k 0 κ‖
        ≤ ‖(∫ κ in brillouinZone ι, Ψ (⇑(truncK k F)) 0 κ) - ∫ κ in brillouinZone ι, Ψ k s κ‖ +
          ‖(∫ κ in brillouinZone ι, Ψ (⇑(truncK k F)) 0 κ) -
            ∫ κ in brillouinZone ι, Ψ k 0 κ‖ := by
          rw [norm_sub_rev (∫ κ in brillouinZone ι, Ψ (⇑(truncK k F)) 0 κ)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ W * ∑' w, (if w ∈ F then 0 else g w) + W * ∑' w, (if w ∈ F then 0 else g w) := by
          refine add_le_add (e1.trans (le_of_eq ?_)) (e2.trans (le_of_eq ?_)) <;> rw [hW] <;> ring
      _ ≤ (W + 1) * (η / (2 * (W + 1))) + (W + 1) * (η / (2 * (W + 1))) := by
          gcongr <;> linarith
      _ = η := by field_simp; ring
  -- the bound
  have hk0 : invKernelT k v = ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ •
      ∫ κ in brillouinZone ι, Ψ k s κ := by
    rw [hshift, invKernelT]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun κ ↦ ?_)
    simp only [hΨ, tilt_zero, cdotInt_complexMomentum]
    simp [dotInt]
  rw [hk0, norm_smul]
  have hb : ∀ κ ∈ brillouinZone ι, ‖Ψ k s κ‖ ≤ 2 * M * Real.exp (-δ * V) := by
    intro κ _
    simp only [hΨ]
    rw [norm_smul, hnexp, hsv, mul_comm, neg_mul]
    exact mul_le_mul_of_nonneg_right (hgoodk s hs κ).2 (Real.exp_pos _).le
  have hvol : ‖((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹‖ * volume.real (brillouinZone ι) = 1 := by
    rw [MagneticSymbol.volume_real_brillouinZone, norm_inv, norm_pow, norm_mul, Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, inv_mul_cancel₀]
    positivity
  calc ‖((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹‖ * ‖∫ κ in brillouinZone ι, Ψ k s κ‖
      ≤ ‖((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹‖ *
        (2 * M * Real.exp (-δ * V) * volume.real (brillouinZone ι)) :=
        mul_le_mul_of_nonneg_left
          (norm_setIntegral_le_of_norm_le_const isCompact_brillouinZone.measure_lt_top hb)
          (norm_nonneg _)
    _ = 2 * M * Real.exp (-δ * V) *
        (‖((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹‖ * volume.real (brillouinZone ι)) := by ring
    _ = _ := by rw [hvol, mul_one]

omit [Fintype n] [DecidableEq n] in
theorem monoSymbol_add_int_mul_two_pi (v : ι → ℤ) (A : Matrix n n ℂ) (κ : ι → ℝ) (m : ι → ℤ) :
    monoSymbol v A (κ + fun a ↦ m a * (2 * Real.pi)) = monoSymbol v A κ := by
  simp only [monoSymbol]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ a, m a * v a, ?_⟩
  have hs : ∑ a, ((m a : ℂ) * (2 * Real.pi) * v a) =
      (∑ a, (m a : ℂ) * v a) * (2 * Real.pi) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp only [dotInt, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast
  rw [hs]
  ring

omit [Fintype n] [DecidableEq n] in
/-- The symbol of a summable kernel is `2π ℤ^ι`-periodic. -/
theorem symbT_add_int_mul_two_pi (k : (ι → ℤ) → Matrix n n ℂ) (κ : ι → ℝ) (m : ι → ℤ) :
    symbT k (κ + fun a ↦ m a * (2 * Real.pi)) = symbT k κ := by
  simp only [symbT, monoSymbol_add_int_mul_two_pi]

omit [Fintype n] [DecidableEq n] in
/-- Every momentum is congruent modulo `2π ℤ^ι` to one in the Brillouin zone, for the symbols of
all summable kernels at once. -/
theorem exists_mem_brillouinZone_symbT_eq (κ : ι → ℝ) :
    ∃ κ' ∈ brillouinZone ι, ∀ k : (ι → ℤ) → Matrix n n ℂ, symbT k κ = symbT k κ' := by
  refine ⟨fun a ↦ toIcoMod Real.two_pi_pos (-Real.pi) (κ a), fun a _ ↦ ?_, fun k ↦ ?_⟩
  · have h := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (κ a)
    exact ⟨h.1, h.2.le.trans (by linarith)⟩
  · have hκ : κ = (fun a ↦ toIcoMod Real.two_pi_pos (-Real.pi) (κ a)) +
        fun a ↦ (toIcoDiv Real.two_pi_pos (-Real.pi) (κ a) : ℝ) * (2 * Real.pi) := by
      funext a
      simp only [Pi.add_apply]
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    conv_lhs => rw [hκ]
    exact symbT_add_int_mul_two_pi k _ _

/-- **The inverse symbol of a summable kernel is bounded** on all of `ℝ^ι`. -/
theorem exists_norm_inverse_symbT_le {k : (ι → ℤ) → Matrix n n ℂ}
    (hk : Summable fun v ↦ ‖k v‖) (hu : ∀ κ, IsUnit (symbT k κ)) :
    ∃ M, 0 < M ∧ ∀ κ, ‖Ring.inverse (symbT k κ)‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_brillouinZone.exists_bound_of_continuousOn
    (continuous_ringInverse_symbT hk hu).continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun κ ↦ ?_⟩
  obtain ⟨κ', hκ', he⟩ := exists_mem_brillouinZone_symbT_eq (n := n) κ
  rw [he k]
  exact (hC κ' hκ').trans (le_max_left _ _)

omit [Fintype n] [DecidableEq n] in
theorem dotInt_sub_cast (κ : ι → ℝ) (u w : ι → ℤ) :
    (dotInt κ (u - w) : ℂ) = dotInt κ u - dotInt κ w := by
  simp only [dotInt, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  push_cast
  ring

/-- **The inverse Fourier coefficients invert the kernel**: `k ⋆₀ k⁻¹ = δ₀`. -/
theorem tconv_one_invKernelT {k : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖)
    (hu : ∀ κ, IsUnit (symbT k κ)) :
    tconv (fun _ _ ↦ 1) k (invKernelT k) = ⇑(Finsupp.single 0 1) := by
  obtain ⟨M, -, hMb⟩ := exists_norm_inverse_symbT_le hk hu
  funext u
  set c : ℂ := ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ with hc
  let R : (ι → ℝ) → Matrix n n ℂ := fun κ ↦ Ring.inverse (symbT k κ)
  have hR : Continuous R := continuous_ringInverse_symbT hk hu
  have he (x : ι → ℤ) : Continuous fun κ : ι → ℝ ↦ exp ((dotInt κ x : ℂ) * I) := by
    unfold dotInt
    fun_prop
  set G : (ι → ℤ) → (ι → ℝ) → Matrix n n ℂ :=
    fun w κ ↦ k w * (exp ((dotInt κ (u - w) : ℂ) * I) • R κ) with hG
  have hGi (w : ι → ℤ) : Integrable (G w) (volume.restrict (brillouinZone ι)) :=
    (continuous_const.mul ((he _).smul hR)).continuousOn.integrableOn_compact
      isCompact_brillouinZone
  have hGn (w : ι → ℤ) (κ : ι → ℝ) : ‖G w κ‖ ≤ ‖k w‖ * M := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_smul, norm_exp_ofReal_mul_I, one_mul]
    exact hMb κ
  have hGs : Summable fun w ↦ ∫ κ in brillouinZone ι, ‖G w κ‖ := by
    refine Summable.of_nonneg_of_le (fun w ↦ integral_nonneg fun κ ↦ norm_nonneg _)
      (fun w ↦ ?_) ((hk.mul_right M).mul_right (volume.real (brillouinZone ι)))
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun κ ↦ ‖G w κ‖)
      isCompact_brillouinZone.measure_lt_top fun κ _ ↦ by rw [norm_norm]; exact hGn w κ
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hpt (κ : ι → ℝ) : ∑' w, G w κ = exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) := by
    have hs : Summable fun w ↦ monoSymbol w (k w) κ := summable_monoSymbol hk κ
    have hmul : symbT k κ * R κ = 1 := Ring.mul_inverse_cancel _ (hu κ)
    calc ∑' w, G w κ = ∑' w, exp ((dotInt κ u : ℂ) * I) • (monoSymbol w (k w) κ * R κ) :=
          tsum_congr fun w ↦ by
            simp only [hG, monoSymbol]
            rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← Complex.exp_add, dotInt_sub_cast]
            congr 2
            ring
      _ = exp ((dotInt κ u : ℂ) * I) • ((∑' w, monoSymbol w (k w) κ) * R κ) := by
          rw [(hs.mul_right _).tsum_const_smul, hs.tsum_mul_right]
      _ = exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) := by rw [← hmul]; rfl
  calc tconv (fun _ _ ↦ 1) k (invKernelT k) u = ∑' w, c • ∫ κ in brillouinZone ι, G w κ :=
        tsum_congr fun w ↦ by
          have hi : Integrable (fun κ ↦ exp ((dotInt κ (u - w) : ℂ) * I) • R κ)
              (volume.restrict (brillouinZone ι)) :=
            ((he _).smul hR).continuousOn.integrableOn_compact isCompact_brillouinZone
          rw [one_smul, invKernelT, mul_smul_comm, ← integral_const_mul_of_integrable hi]
    _ = c • ∑' w, ∫ κ in brillouinZone ι, G w κ := tsum_const_smul'' c
    _ = c • ∫ κ in brillouinZone ι, ∑' w, G w κ := by
        rw [integral_tsum_of_summable_integral_norm hGi hGs]
    _ = c • ∫ κ in brillouinZone ι, exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) := by
        simp_rw [hpt]
    _ = ⇑(Finsupp.single 0 1) u := by
        rw [smul_integral_exp_smul_one u, Finsupp.single_apply]
        simp [eq_comm]

/-- **The inverse Fourier coefficients invert the kernel from the left**: `k⁻¹ ⋆₀ k = δ₀`. -/
theorem tconv_invKernelT_one {k : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖)
    (hu : ∀ κ, IsUnit (symbT k κ)) :
    tconv (fun _ _ ↦ 1) (invKernelT k) k = ⇑(Finsupp.single 0 1) := by
  obtain ⟨M, -, hMb⟩ := exists_norm_inverse_symbT_le hk hu
  funext u
  set c : ℂ := ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ with hc
  let R : (ι → ℝ) → Matrix n n ℂ := fun κ ↦ Ring.inverse (symbT k κ)
  have hR : Continuous R := continuous_ringInverse_symbT hk hu
  have he (x : ι → ℤ) : Continuous fun κ : ι → ℝ ↦ exp ((dotInt κ x : ℂ) * I) := by
    unfold dotInt
    fun_prop
  set G : (ι → ℤ) → (ι → ℝ) → Matrix n n ℂ :=
    fun w κ ↦ (exp ((dotInt κ (u - w) : ℂ) * I) • R κ) * k w with hG
  have hGi (w : ι → ℤ) : Integrable (G w) (volume.restrict (brillouinZone ι)) :=
    (((he _).smul hR).mul continuous_const).continuousOn.integrableOn_compact
      isCompact_brillouinZone
  have hGn (w : ι → ℤ) (κ : ι → ℝ) : ‖G w κ‖ ≤ ‖k w‖ * M := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, norm_exp_ofReal_mul_I, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hMb κ) (norm_nonneg _)
  have hGs : Summable fun w ↦ ∫ κ in brillouinZone ι, ‖G w κ‖ := by
    refine Summable.of_nonneg_of_le (fun w ↦ integral_nonneg fun κ ↦ norm_nonneg _)
      (fun w ↦ ?_) ((hk.mul_right M).mul_right (volume.real (brillouinZone ι)))
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun κ ↦ ‖G w κ‖)
      isCompact_brillouinZone.measure_lt_top fun κ _ ↦ by rw [norm_norm]; exact hGn w κ
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hpt (κ : ι → ℝ) : ∑' w, G w κ = exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) := by
    have hs : Summable fun w ↦ monoSymbol w (k w) κ := summable_monoSymbol hk κ
    have hmul : R κ * symbT k κ = 1 := Ring.inverse_mul_cancel _ (hu κ)
    calc ∑' w, G w κ = ∑' w, exp ((dotInt κ u : ℂ) * I) • (R κ * monoSymbol w (k w) κ) :=
          tsum_congr fun w ↦ by
            simp only [hG, monoSymbol]
            rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← Complex.exp_add, dotInt_sub_cast]
            congr 2
            ring
      _ = exp ((dotInt κ u : ℂ) * I) • (R κ * ∑' w, monoSymbol w (k w) κ) := by
          rw [(hs.mul_left _).tsum_const_smul, hs.tsum_mul_left]
      _ = exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) := by rw [← hmul]; rfl
  have hre : tconv (fun _ _ ↦ 1) (invKernelT k) k u =
      ∑' w, invKernelT k (u - w) * k w := by
    rw [tconv]
    refine ((Equiv.subLeft u).tsum_eq fun v ↦ (fun _ _ ↦ (1 : ℂ)) v (u - v) •
      (invKernelT k v * k (u - v))).symm.trans (tsum_congr fun w ↦ ?_)
    simp only [Equiv.subLeft_apply, sub_sub_cancel, one_smul]
  rw [hre]
  calc ∑' w, invKernelT k (u - w) * k w = ∑' w, c • ∫ κ in brillouinZone ι, G w κ :=
        tsum_congr fun w ↦ by
          have hi : Integrable (fun κ ↦ exp ((dotInt κ (u - w) : ℂ) * I) • R κ)
              (volume.restrict (brillouinZone ι)) :=
            ((he _).smul hR).continuousOn.integrableOn_compact isCompact_brillouinZone
          rw [invKernelT, smul_mul_assoc, ← integral_mul_const_of_integrable hi]
    _ = c • ∑' w, ∫ κ in brillouinZone ι, G w κ := tsum_const_smul'' c
    _ = c • ∫ κ in brillouinZone ι, ∑' w, G w κ := by
        rw [integral_tsum_of_summable_integral_norm hGi hGs]
    _ = c • ∫ κ in brillouinZone ι, exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) := by
        simp_rw [hpt]
    _ = ⇑(Finsupp.single 0 1) u := by
        rw [smul_integral_exp_smul_one u, Finsupp.single_apply]
        simp [eq_comm]

end Wiener


/-! ### Moment norms -/

section MomentNorm

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The moment norm** `∑_v (1 + |v|₁)^m e^{ε|v|₁} ‖k(v)‖` of a kernel. -/
noncomputable def momentNorm (ε : ℝ≥0) (m : ℕ) (k : (ι → ℤ) → Matrix n n ℂ) : ℝ :=
  ∑' v, SubmulWeight.expPoly ε m v * ‖k v‖

variable {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ}

theorem momentNorm_nonneg (ε : ℝ≥0) (m : ℕ) (k : (ι → ℤ) → Matrix n n ℂ) :
    0 ≤ momentNorm ε m k :=
  tsum_nonneg fun v ↦ mul_nonneg ((SubmulWeight.expPoly ε m).nonneg v) (norm_nonneg _)

omit [Fintype n] [DecidableEq n] in
theorem expPoly_le_expPoly {ε' : ℝ≥0} (hε : ε' ≤ ε) {m m' : ℕ} (hm : m' ≤ m) (v : ι → ℤ) :
    SubmulWeight.expPoly ε' m' v ≤ SubmulWeight.expPoly ε m v := by
  rw [SubmulWeight.expPoly_apply, SubmulWeight.expPoly_apply]
  have hx : 0 ≤ ∑ a, |(v a : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right hx) hm)
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hε) hx))
    (Real.exp_pos _).le (pow_nonneg (one_add_sum_abs_nonneg v) _)

theorem WSummable.expPoly_mono {ε' : ℝ≥0} {m m' : ℕ}
    (hk : WSummable (SubmulWeight.expPoly ε m) k) (hε : ε' ≤ ε) (hm : m' ≤ m) :
    WSummable (SubmulWeight.expPoly ε' m') k :=
  Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg ((SubmulWeight.expPoly ε' m').nonneg v) (norm_nonneg _))
    (fun v ↦ mul_le_mul_of_nonneg_right (expPoly_le_expPoly hε hm v) (norm_nonneg _))
    hk.summable

theorem ExpMoments.mono {ε' : ℝ≥0} (hk : ExpMoments ε k) (hε : ε' ≤ ε) : ExpMoments ε' k :=
  fun m ↦ (hk m).expPoly_mono hε le_rfl

theorem momentNorm_mono {ε' : ℝ≥0} {m m' : ℕ} (hk : WSummable (SubmulWeight.expPoly ε m) k)
    (hε : ε' ≤ ε) (hm : m' ≤ m) : momentNorm ε' m' k ≤ momentNorm ε m k :=
  Summable.tsum_le_tsum
    (fun v ↦ mul_le_mul_of_nonneg_right (expPoly_le_expPoly hε hm v) (norm_nonneg _))
    (hk.expPoly_mono hε hm).summable hk.summable

theorem wSummable_expPoly_zero_iff {x : (ι → ℤ) → Matrix n n ℂ} :
    WSummable (SubmulWeight.expPoly ε 0) x ↔ WSummable (SubmulWeight.expL1 ε) x := by
  unfold WSummable
  simp only [SubmulWeight.expPoly_zero_apply]

theorem momentNorm_zero_eq (x : (ι → ℤ) → Matrix n n ℂ) :
    momentNorm ε 0 x = ∑' v, SubmulWeight.expL1 ε v * ‖x v‖ :=
  tsum_congr fun v ↦ by rw [SubmulWeight.expPoly_zero_apply]

theorem momentNorm_add_le {m : ℕ} (hk : WSummable (SubmulWeight.expPoly ε m) k)
    (hl : WSummable (SubmulWeight.expPoly ε m) l) :
    momentNorm ε m (k + l) ≤ momentNorm ε m k + momentNorm ε m l := by
  unfold momentNorm
  rw [← hk.summable.tsum_add hl.summable]
  refine Summable.tsum_le_tsum (fun v ↦ ?_) (hk.add hl).summable (hk.summable.add hl.summable)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) ((SubmulWeight.expPoly ε m).nonneg v)

theorem momentNorm_smul (c : ℂ) (m : ℕ) (k : (ι → ℤ) → Matrix n n ℂ) :
    momentNorm ε m (c • k) = ‖c‖ * momentNorm ε m k := by
  unfold momentNorm
  rw [← tsum_mul_left]
  exact tsum_congr fun v ↦ by rw [Pi.smul_apply, norm_smul]; ring

theorem momentNorm_neg (m : ℕ) (k : (ι → ℤ) → Matrix n n ℂ) :
    momentNorm ε m (-k) = momentNorm ε m k := by
  simp only [momentNorm, Pi.neg_apply, norm_neg]

/-- The moment norms of a twisted convolution with a polynomially bounded phase. -/
theorem momentNorm_tconv_le {g : (ι → ℤ) → (ι → ℤ) → ℂ} {K : ℝ} {c : ℕ} (hK : 0 ≤ K)
    (hg : ∀ v w, ‖g v w‖ ≤ K * ((1 + ∑ a, |(v a : ℝ)|) ^ c * (1 + ∑ a, |(w a : ℝ)|) ^ c))
    (hk : ExpMoments ε k) (hl : ExpMoments ε l) (m : ℕ) :
    momentNorm ε m (tconv g k l) ≤ K * (momentNorm ε (m + c) k * momentNorm ε (m + c) l) :=
  tsum_tconv_le_expPoly hK hg hk hl m

/-- The norm of a kernel in the weighted twisted algebra is its moment norm of order zero. -/
theorem norm_ofKernel_eq {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {x : (ι → ℤ) → Matrix n n ℂ}
    (hx : WSummable (SubmulWeight.expL1 ε) x) :
    ‖(TwistedL1.ofKernel x : TwistedL1 (SubmulWeight.expL1 ε) θ n)‖ = momentNorm ε 0 x := by
  rw [TwistedL1.norm_ofKernel hx, momentNorm_zero_eq]

/-- A kernel bounded by `C e^{-δ|v|₁}` has moment norms of rate `δ/2` bounded by `C` times a
constant depending only on `δ` and the order. -/
theorem momentNorm_le_of_norm_le {δ C : ℝ} (hδ : 0 < δ) {f : (ι → ℤ) → Matrix n n ℂ}
    (hf : ∀ v, ‖f v‖ ≤ C * Real.exp (-δ * ∑ a, |(v a : ℝ)|)) (m : ℕ) :
    momentNorm ⟨δ / 2, (half_pos hδ).le⟩ m f ≤
      C * ∑' v : ι → ℤ, (1 + ∑ a, |(v a : ℝ)|) ^ m * Real.exp (-(δ / 2) * ∑ a, |(v a : ℝ)|) := by
  have hs : Summable fun v : ι → ℤ ↦
      (1 + ∑ a, |(v a : ℝ)|) ^ m * ‖Real.exp (-(δ / 2) * ∑ a, |(v a : ℝ)|)‖ :=
    summable_pow_mul_norm_of_le (C := 1) (half_pos hδ)
      (fun v ↦ by rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]) m
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le] at hs
  set ε₂ : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩ with hε₂
  have hε₂r : (ε₂ : ℝ) = δ / 2 := rfl
  have hpt (v : ι → ℤ) : SubmulWeight.expPoly ε₂ m v * ‖f v‖ ≤
      C * ((1 + ∑ a, |(v a : ℝ)|) ^ m * Real.exp (-(δ / 2) * ∑ a, |(v a : ℝ)|)) := by
    rw [SubmulWeight.expPoly_apply, hε₂r]
    have hp := pow_nonneg (one_add_sum_abs_nonneg v) m
    calc (1 + ∑ a, |(v a : ℝ)|) ^ m * Real.exp (δ / 2 * ∑ a, |(v a : ℝ)|) * ‖f v‖
        ≤ (1 + ∑ a, |(v a : ℝ)|) ^ m * Real.exp (δ / 2 * ∑ a, |(v a : ℝ)|) *
          (C * Real.exp (-δ * ∑ a, |(v a : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (hf v) (mul_nonneg hp (Real.exp_pos _).le)
      _ = C * ((1 + ∑ a, |(v a : ℝ)|) ^ m *
          (Real.exp (δ / 2 * ∑ a, |(v a : ℝ)|) * Real.exp (-δ * ∑ a, |(v a : ℝ)|))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 4; ring
  have hC : 0 ≤ C := by
    have h0 := (norm_nonneg (f 0)).trans (hf 0)
    exact nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)
  unfold momentNorm
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg (SubmulWeight.nonneg _ v) (norm_nonneg _)) hpt (hs.mul_left C))
    (hs.mul_left C)

end MomentNorm

/-! ### The phase jet and the product expansion -/

section PhaseJetT

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]
variable {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ}

/-- The coefficients `1, iθ, -θ²/2` of `s^0, s^1, s^2` in the phase `e^{isθ}`. -/
noncomputable def phaseJet (Θ : ι → ι → ℝ) : Fin 3 → (ι → ℤ) → (ι → ℤ) → ℂ :=
  ![fun _ _ ↦ 1, phaseCoeff₁ (intPhase Θ), phaseCoeff₂ (intPhase Θ)]

theorem norm_phaseJet_le (Θ : ι → ι → ℝ) (c : Fin 3) (v w : ι → ℤ) :
    ‖phaseJet Θ c v w‖ ≤ (∑ a, ∑ b, |Θ a b|) ^ (c : ℕ) *
      ((1 + ∑ a, |(v a : ℝ)|) ^ (c : ℕ) * (1 + ∑ a, |(w a : ℝ)|) ^ (c : ℕ)) := by
  fin_cases c
  · simp [phaseJet]
  · simpa [phaseJet] using norm_phaseCoeff₁_le Θ v w
  · simpa [phaseJet] using norm_phaseCoeff₂_le Θ v w

theorem ExpMoments.tconv_phaseJet (Θ : ι → ι → ℝ) (c : Fin 3) (hk : ExpMoments ε k)
    (hl : ExpMoments ε l) : ExpMoments ε (MagneticKernel.tconv (phaseJet Θ c) k l) :=
  ExpMoments.tconv (pow_nonneg (sum_abs_Θ_nonneg Θ) _) (norm_phaseJet_le Θ c) hk hl

theorem momentNorm_tconv_phaseJet_le (Θ : ι → ι → ℝ) (c : Fin 3) (hk : ExpMoments ε k)
    (hl : ExpMoments ε l) (m : ℕ) :
    momentNorm ε m (tconv (phaseJet Θ c) k l) ≤ (∑ a, ∑ b, |Θ a b|) ^ (c : ℕ) *
      (momentNorm ε (m + c) k * momentNorm ε (m + c) l) :=
  momentNorm_tconv_le (pow_nonneg (sum_abs_Θ_nonneg Θ) _) (norm_phaseJet_le Θ c) hk hl m

theorem phaseJet_zero (Θ : ι → ι → ℝ) : phaseJet Θ 0 = fun _ _ ↦ 1 := rfl

theorem phaseJet_one (Θ : ι → ι → ℝ) : phaseJet Θ 1 = phaseCoeff₁ (intPhase Θ) := rfl

theorem phaseJet_two (Θ : ι → ι → ℝ) : phaseJet Θ 2 = phaseCoeff₂ (intPhase Θ) := rfl

/-- **The product of two kernels with exponential moments, expanded in the field.** -/
theorem ofKernel_mul_ofKernel_eq (Θ : ι → ι → ℝ) (s : ℝ) (hk : ExpMoments ε k)
    (hl : ExpMoments ε l) :
    (TwistedL1.ofKernel k * TwistedL1.ofKernel l :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) =
      ∑ c : Fin 3, (s : ℂ) ^ (c : ℕ) • TwistedL1.ofKernel (tconv (phaseJet Θ c) k l) +
        TwistedL1.ofKernel (tconv (phaseRem (intPhase Θ) s) k l) := by
  refine TwistedL1.ext ?_
  rw [Fin.sum_univ_three]
  simp only [TwistedL1.kernel_mul, TwistedL1.kernel_add, TwistedL1.kernel_smul,
    TwistedL1.kernel_ofKernel hk.wSummable, TwistedL1.kernel_ofKernel hl.wSummable,
    TwistedL1.kernel_ofKernel (hk.tconv_phaseJet Θ 0 hl).wSummable,
    TwistedL1.kernel_ofKernel (hk.tconv_phaseJet Θ 1 hl).wSummable,
    TwistedL1.kernel_ofKernel (hk.tconv_phaseJet Θ 2 hl).wSummable,
    TwistedL1.kernel_ofKernel (hk.tconv_phaseRem Θ s hl).wSummable]
  rw [tconv_phase_smul_eq Θ s hk hl, phaseJet_zero, phaseJet_one, phaseJet_two]
  simp

end PhaseJetT

namespace TwistedL1

variable {G : Type*} [AddCommGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {ω : SubmulWeight G} {θ : G →+ G →+ ℝ} {x y : G → Matrix n n ℂ}

theorem ofKernel_add (hx : WSummable ω x) (hy : WSummable ω y) :
    (ofKernel (x + y) : TwistedL1 ω θ n) = ofKernel x + ofKernel y := by
  refine TwistedL1.ext ?_
  rw [kernel_add, kernel_ofKernel hx, kernel_ofKernel hy, kernel_ofKernel (hx.add hy)]

theorem ofKernel_sub (hx : WSummable ω x) (hy : WSummable ω y) :
    (ofKernel (x - y) : TwistedL1 ω θ n) = ofKernel x - ofKernel y := by
  refine TwistedL1.ext ?_
  rw [kernel_sub, kernel_ofKernel hx, kernel_ofKernel hy, kernel_ofKernel (hx.sub hy)]

theorem ofKernel_smul (c : ℂ) (hx : WSummable ω x) :
    (ofKernel (c • x) : TwistedL1 ω θ n) = c • ofKernel x := by
  refine TwistedL1.ext ?_
  rw [kernel_smul, kernel_ofKernel hx, kernel_ofKernel (hx.smul c)]

theorem ofKernel_neg (hx : WSummable ω x) :
    (ofKernel (-x) : TwistedL1 ω θ n) = -ofKernel x := by
  refine TwistedL1.ext ?_
  rw [kernel_neg, kernel_ofKernel hx, kernel_ofKernel hx.neg]

theorem ofKernel_single_zero_one :
    (ofKernel ⇑(Finsupp.single (0 : G) (1 : Matrix n n ℂ)) : TwistedL1 ω θ n) = 1 := by
  refine TwistedL1.ext ?_
  rw [kernel_one, kernel_ofKernel (wSummable_finsupp _)]

theorem norm_one_le_of_apply_zero (hω : ω 0 = 1) : ‖(1 : TwistedL1 ω θ n)‖ ≤ 1 := by
  rw [norm_one_eq, hω, one_mul, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

end TwistedL1

/-! ### Jets of summable kernels -/

/-- **A jet of summable kernels** `k₀ + s k₁ + s² k₂`: the kernels of the orders `0, 1, 2` in the
field `s`, with no condition on their supports. -/
@[ext]
structure TJet (ι n : Type*) where
  /-- The kernel of order zero. -/
  k₀ : (ι → ℤ) → Matrix n n ℂ
  /-- The kernel of order one. -/
  k₁ : (ι → ℤ) → Matrix n n ℂ
  /-- The kernel of order two. -/
  k₂ : (ι → ℤ) → Matrix n n ℂ

namespace TJet

section Basic

variable {ι n : Type*}

instance : Add (TJet ι n) :=
  ⟨fun J K ↦ ⟨J.k₀ + K.k₀, J.k₁ + K.k₁, J.k₂ + K.k₂⟩⟩

instance : Sub (TJet ι n) :=
  ⟨fun J K ↦ ⟨J.k₀ - K.k₀, J.k₁ - K.k₁, J.k₂ - K.k₂⟩⟩

instance : SMul ℂ (TJet ι n) :=
  ⟨fun c J ↦ ⟨c • J.k₀, c • J.k₁, c • J.k₂⟩⟩

@[simp] theorem add_k₀ (J K : TJet ι n) : (J + K).k₀ = J.k₀ + K.k₀ := rfl
@[simp] theorem add_k₁ (J K : TJet ι n) : (J + K).k₁ = J.k₁ + K.k₁ := rfl
@[simp] theorem add_k₂ (J K : TJet ι n) : (J + K).k₂ = J.k₂ + K.k₂ := rfl
@[simp] theorem sub_k₀ (J K : TJet ι n) : (J - K).k₀ = J.k₀ - K.k₀ := rfl
@[simp] theorem sub_k₁ (J K : TJet ι n) : (J - K).k₁ = J.k₁ - K.k₁ := rfl
@[simp] theorem sub_k₂ (J K : TJet ι n) : (J - K).k₂ = J.k₂ - K.k₂ := rfl
@[simp] theorem smul_k₀ (c : ℂ) (J : TJet ι n) : (c • J).k₀ = c • J.k₀ := rfl
@[simp] theorem smul_k₁ (c : ℂ) (J : TJet ι n) : (c • J).k₁ = c • J.k₁ := rfl
@[simp] theorem smul_k₂ (c : ℂ) (J : TJet ι n) : (c • J).k₂ = c • J.k₂ := rfl

/-- The kernels of the orders `0, 1, 2`. -/
def comp (J : TJet ι n) : Fin 3 → (ι → ℤ) → Matrix n n ℂ :=
  ![J.k₀, J.k₁, J.k₂]

@[simp] theorem comp_zero (J : TJet ι n) : J.comp 0 = J.k₀ := rfl
@[simp] theorem comp_one (J : TJet ι n) : J.comp 1 = J.k₁ := rfl
@[simp] theorem comp_two (J : TJet ι n) : J.comp 2 = J.k₂ := rfl

/-- The jet at the field `s`: `k₀ + s k₁ + s² k₂`. -/
noncomputable def eval (J : TJet ι n) (s : ℝ) : (ι → ℤ) → Matrix n n ℂ :=
  J.k₀ + (s : ℂ) • J.k₁ + (s : ℂ) ^ 2 • J.k₂

/-- The jet `(1 - t) J₀ + t J₁` of the segment from `J₀` to `J₁`. -/
noncomputable def segment (J₀ J₁ : TJet ι n) (t : ℝ) : TJet ι n :=
  ((1 - t : ℝ) : ℂ) • J₀ + ((t : ℝ) : ℂ) • J₁

theorem eval_segment (J₀ J₁ : TJet ι n) (t s : ℝ) :
    (segment J₀ J₁ t).eval s = ((1 - t : ℝ) : ℂ) • J₀.eval s + ((t : ℝ) : ℂ) • J₁.eval s := by
  simp only [segment, eval, add_k₀, add_k₁, add_k₂, smul_k₀, smul_k₁, smul_k₂]
  module

theorem eval_sub (J K : TJet ι n) (s : ℝ) : (J - K).eval s = J.eval s - K.eval s := by
  simp only [eval, sub_k₀, sub_k₁, sub_k₂]
  module

end Basic

section Moments

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ≥0}
  {J K : TJet ι n}

/-- All kernels of the jet have exponential moments of rate `ε`. -/
structure HasExpMoments (ε : ℝ≥0) (J : TJet ι n) : Prop where
  exp₀ : ExpMoments ε J.k₀
  exp₁ : ExpMoments ε J.k₁
  exp₂ : ExpMoments ε J.k₂

theorem HasExpMoments.comp (hJ : J.HasExpMoments ε) (a : Fin 3) : ExpMoments ε (J.comp a) := by
  fin_cases a
  exacts [hJ.exp₀, hJ.exp₁, hJ.exp₂]

theorem HasExpMoments.add (hJ : J.HasExpMoments ε) (hK : K.HasExpMoments ε) :
    (J + K).HasExpMoments ε :=
  ⟨hJ.exp₀.add hK.exp₀, hJ.exp₁.add hK.exp₁, hJ.exp₂.add hK.exp₂⟩

theorem HasExpMoments.sub (hJ : J.HasExpMoments ε) (hK : K.HasExpMoments ε) :
    (J - K).HasExpMoments ε :=
  ⟨hJ.exp₀.sub hK.exp₀, hJ.exp₁.sub hK.exp₁, hJ.exp₂.sub hK.exp₂⟩

theorem HasExpMoments.smul (hJ : J.HasExpMoments ε) (c : ℂ) : (c • J).HasExpMoments ε :=
  ⟨hJ.exp₀.smul c, hJ.exp₁.smul c, hJ.exp₂.smul c⟩

theorem HasExpMoments.segment (hJ : J.HasExpMoments ε) (hK : K.HasExpMoments ε) (t : ℝ) :
    (TJet.segment J K t).HasExpMoments ε :=
  (hJ.smul _).add (hK.smul _)

theorem HasExpMoments.mono {ε' : ℝ≥0} (hJ : J.HasExpMoments ε) (hε : ε' ≤ ε) :
    J.HasExpMoments ε' :=
  ⟨hJ.exp₀.mono hε, hJ.exp₁.mono hε, hJ.exp₂.mono hε⟩

theorem HasExpMoments.eval (hJ : J.HasExpMoments ε) (s : ℝ) : ExpMoments ε (J.eval s) :=
  (hJ.exp₀.add (hJ.exp₁.smul _)).add (hJ.exp₂.smul _)

/-- The jet at the field `s` in the weighted twisted algebra. -/
theorem ofKernel_eval {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (hJ : J.HasExpMoments ε) (s : ℝ) :
    (TwistedL1.ofKernel (J.eval s) : TwistedL1 (SubmulWeight.expL1 ε) θ n) =
      ∑ a : Fin 3, (s : ℂ) ^ (a : ℕ) • TwistedL1.ofKernel (J.comp a) := by
  have h₀ := hJ.exp₀.wSummable
  have h₁ := hJ.exp₁.wSummable
  have h₂ := hJ.exp₂.wSummable
  rw [eval, TwistedL1.ofKernel_add (h₀.add (h₁.smul _)) (h₂.smul _),
    TwistedL1.ofKernel_add h₀ (h₁.smul _), TwistedL1.ofKernel_smul _ h₁,
    TwistedL1.ofKernel_smul _ h₂, Fin.sum_univ_three]
  simp

end Moments

/-! ### The product, the unit and the inverse of jets -/

section Product

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ≥0}
  {J K : TJet ι n}

/-- **The product of jets** induced by the twisted convolution of phase `s θ`, truncated at
`s³`. -/
noncomputable def mul (Θ : ι → ι → ℝ) (J K : TJet ι n) : TJet ι n where
  k₀ := tconv (fun _ _ ↦ 1) J.k₀ K.k₀
  k₁ := tconv (fun _ _ ↦ 1) J.k₀ K.k₁ + tconv (fun _ _ ↦ 1) J.k₁ K.k₀ +
    tconv (phaseCoeff₁ (intPhase Θ)) J.k₀ K.k₀
  k₂ := tconv (fun _ _ ↦ 1) J.k₀ K.k₂ + tconv (fun _ _ ↦ 1) J.k₁ K.k₁ +
    tconv (fun _ _ ↦ 1) J.k₂ K.k₀ + tconv (phaseCoeff₁ (intPhase Θ)) J.k₀ K.k₁ +
    tconv (phaseCoeff₁ (intPhase Θ)) J.k₁ K.k₀ + tconv (phaseCoeff₂ (intPhase Θ)) J.k₀ K.k₀

/-- The unit jet `δ₀`. -/
noncomputable def one : TJet ι n :=
  ⟨⇑(Finsupp.single 0 1), 0, 0⟩

/-- The kernel of order zero of the inverse jet: the inverse Fourier coefficients
`b₀ = k₀⁻¹` (`invKernelT`). -/
noncomputable def invK₀ (J : TJet ι n) : (ι → ℤ) → Matrix n n ℂ :=
  invKernelT J.k₀

/-- The source of order one of the inverse jet: `k₁ ⋆₀ b₀ + k₀ ⋆_{iθ} b₀`. -/
noncomputable def invX₁ (Θ : ι → ι → ℝ) (J : TJet ι n) : (ι → ℤ) → Matrix n n ℂ :=
  tconv (fun _ _ ↦ 1) J.k₁ J.invK₀ + tconv (phaseCoeff₁ (intPhase Θ)) J.k₀ J.invK₀

/-- The kernel of order one of the inverse jet: `b₁ = -b₀ ⋆₀ (k₁ ⋆₀ b₀ + k₀ ⋆_{iθ} b₀)`. -/
noncomputable def invK₁ (Θ : ι → ι → ℝ) (J : TJet ι n) : (ι → ℤ) → Matrix n n ℂ :=
  -tconv (fun _ _ ↦ 1) J.invK₀ (J.invX₁ Θ)

/-- The source of order two of the inverse jet:
`k₁ ⋆₀ b₁ + k₂ ⋆₀ b₀ + k₀ ⋆_{iθ} b₁ + k₁ ⋆_{iθ} b₀ + k₀ ⋆_{-θ²/2} b₀`. -/
noncomputable def invX₂ (Θ : ι → ι → ℝ) (J : TJet ι n) : (ι → ℤ) → Matrix n n ℂ :=
  tconv (fun _ _ ↦ 1) J.k₁ (J.invK₁ Θ) + tconv (fun _ _ ↦ 1) J.k₂ J.invK₀ +
    tconv (phaseCoeff₁ (intPhase Θ)) J.k₀ (J.invK₁ Θ) +
    tconv (phaseCoeff₁ (intPhase Θ)) J.k₁ J.invK₀ + tconv (phaseCoeff₂ (intPhase Θ)) J.k₀ J.invK₀

/-- The kernel of order two of the inverse jet: `b₂ = -b₀ ⋆₀ X₂`. -/
noncomputable def invK₂ (Θ : ι → ι → ℝ) (J : TJet ι n) : (ι → ℤ) → Matrix n n ℂ :=
  -tconv (fun _ _ ↦ 1) J.invK₀ (J.invX₂ Θ)

/-- **The inverse jet** `b₀ + s b₁ + s² b₂`. -/
noncomputable def inv (Θ : ι → ι → ℝ) (J : TJet ι n) : TJet ι n :=
  ⟨J.invK₀, J.invK₁ Θ, J.invK₂ Θ⟩

theorem HasExpMoments.mul (Θ : ι → ι → ℝ) (hJ : J.HasExpMoments ε) (hK : K.HasExpMoments ε) :
    (J.mul Θ K).HasExpMoments ε where
  exp₀ := hJ.exp₀.tconv_one hK.exp₀
  exp₁ := ((hJ.exp₀.tconv_one hK.exp₁).add (hJ.exp₁.tconv_one hK.exp₀)).add
    (hJ.exp₀.tconv_phaseCoeff₁ Θ hK.exp₀)
  exp₂ := ((((((hJ.exp₀.tconv_one hK.exp₂).add (hJ.exp₁.tconv_one hK.exp₁)).add
    (hJ.exp₂.tconv_one hK.exp₀)).add (hJ.exp₀.tconv_phaseCoeff₁ Θ hK.exp₁)).add
    (hJ.exp₁.tconv_phaseCoeff₁ Θ hK.exp₀)).add (hJ.exp₀.tconv_phaseCoeff₂ Θ hK.exp₀))

theorem expMoments_invX₁ (Θ : ι → ι → ℝ) (hJ : J.HasExpMoments ε) (hb : ExpMoments ε J.invK₀) :
    ExpMoments ε (J.invX₁ Θ) :=
  (hJ.exp₁.tconv_one hb).add (hJ.exp₀.tconv_phaseCoeff₁ Θ hb)

theorem expMoments_invK₁ (Θ : ι → ι → ℝ) (hJ : J.HasExpMoments ε) (hb : ExpMoments ε J.invK₀) :
    ExpMoments ε (J.invK₁ Θ) :=
  (hb.tconv_one (expMoments_invX₁ Θ hJ hb)).neg

theorem expMoments_invX₂ (Θ : ι → ι → ℝ) (hJ : J.HasExpMoments ε) (hb : ExpMoments ε J.invK₀) :
    ExpMoments ε (J.invX₂ Θ) := by
  have h₁ := expMoments_invK₁ Θ hJ hb
  exact ((((hJ.exp₁.tconv_one h₁).add (hJ.exp₂.tconv_one hb)).add
    (hJ.exp₀.tconv_phaseCoeff₁ Θ h₁)).add (hJ.exp₁.tconv_phaseCoeff₁ Θ hb)).add
    (hJ.exp₀.tconv_phaseCoeff₂ Θ hb)

theorem expMoments_invK₂ (Θ : ι → ι → ℝ) (hJ : J.HasExpMoments ε) (hb : ExpMoments ε J.invK₀) :
    ExpMoments ε (J.invK₂ Θ) :=
  (hb.tconv_one (expMoments_invX₂ Θ hJ hb)).neg

theorem HasExpMoments.inv (Θ : ι → ι → ℝ) (hJ : J.HasExpMoments ε)
    (hb : ExpMoments ε J.invK₀) : (J.inv Θ).HasExpMoments ε :=
  ⟨hb, expMoments_invK₁ Θ hJ hb, expMoments_invK₂ Θ hJ hb⟩

/-- `k₀ ⋆₀ (b₀ ⋆₀ X) = X`. -/
theorem tconv_k₀_invK₀ (hJ : J.HasExpMoments ε) (hu : ∀ κ, IsUnit (symbT J.k₀ κ))
    (hb : ExpMoments ε J.invK₀) {X : (ι → ℤ) → Matrix n n ℂ} (hX : ExpMoments ε X) :
    tconv (fun _ _ ↦ 1) J.k₀ (tconv (fun _ _ ↦ 1) J.invK₀ X) = X := by
  rw [← tconv_one_assoc hJ.exp₀ hb hX, invK₀, tconv_one_invKernelT hJ.exp₀.summable_norm hu]
  exact tconv_single_left (fun _ ↦ rfl) X

/-- **The inverse jet is a right inverse**: `J ⋆ J⁻¹ = δ₀` for the truncated product. -/
theorem mul_inv (Θ : ι → ι → ℝ) (hJ : J.HasExpMoments ε) (hu : ∀ κ, IsUnit (symbT J.k₀ κ))
    (hb : ExpMoments ε J.invK₀) : J.mul Θ (J.inv Θ) = one := by
  refine TJet.ext ?_ ?_ ?_
  · exact tconv_one_invKernelT hJ.exp₀.summable_norm hu
  · change tconv (fun _ _ ↦ 1) J.k₀ (J.invK₁ Θ) + tconv (fun _ _ ↦ 1) J.k₁ J.invK₀ +
      tconv (phaseCoeff₁ (intPhase Θ)) J.k₀ J.invK₀ = 0
    rw [invK₁, tconv_neg_right, tconv_k₀_invK₀ hJ hu hb (expMoments_invX₁ Θ hJ hb), invX₁]
    abel
  · change tconv (fun _ _ ↦ 1) J.k₀ (J.invK₂ Θ) + tconv (fun _ _ ↦ 1) J.k₁ (J.invK₁ Θ) +
      tconv (fun _ _ ↦ 1) J.k₂ J.invK₀ + tconv (phaseCoeff₁ (intPhase Θ)) J.k₀ (J.invK₁ Θ) +
      tconv (phaseCoeff₁ (intPhase Θ)) J.k₁ J.invK₀ +
      tconv (phaseCoeff₂ (intPhase Θ)) J.k₀ J.invK₀ = 0
    rw [invK₂, tconv_neg_right, tconv_k₀_invK₀ hJ hu hb (expMoments_invX₂ Θ hJ hb), invX₂]
    abel

theorem ofKernel_one_eval {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (s : ℝ) :
    (TwistedL1.ofKernel ((one : TJet ι n).eval s) : TwistedL1 (SubmulWeight.expL1 ε) θ n) = 1 := by
  have e : (one : TJet ι n).eval s = ⇑(Finsupp.single 0 1) := by
    simp [eval, one]
  rw [e, TwistedL1.ofKernel_single_zero_one]

end Product

/-! ### The symbols of jets -/

section Symbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {ε : ℝ≥0} {J K : TJet ι n}

/-- **The symbol of a jet**: the symbols of its kernels. -/
noncomputable def symb (J : TJet ι n) : MagneticSymbol.Jet ι (Matrix n n ℂ) :=
  ⟨symbT J.k₀, symbT J.k₁, symbT J.k₂⟩

omit [DecidableEq ι] in
theorem symb_add (hJ : J.HasExpMoments ε) (hK : K.HasExpMoments ε) :
    (J + K).symb = J.symb + K.symb := by
  refine MagneticSymbol.Jet.ext ?_ ?_ ?_ <;> funext κ
  · exact symbT_add hJ.exp₀.summable_norm hK.exp₀.summable_norm κ
  · exact symbT_add hJ.exp₁.summable_norm hK.exp₁.summable_norm κ
  · exact symbT_add hJ.exp₂.summable_norm hK.exp₂.summable_norm κ

omit [DecidableEq ι] in
theorem symb_sub (hJ : J.HasExpMoments ε) (hK : K.HasExpMoments ε) :
    (J - K).symb = J.symb - K.symb := by
  refine MagneticSymbol.Jet.ext ?_ ?_ ?_ <;> funext κ
  · exact symbT_sub hJ.exp₀.summable_norm hK.exp₀.summable_norm κ
  · exact symbT_sub hJ.exp₁.summable_norm hK.exp₁.summable_norm κ
  · exact symbT_sub hJ.exp₂.summable_norm hK.exp₂.summable_norm κ

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem symb_smul (c : ℂ) (J : TJet ι n) : (c • J).symb = c • J.symb := by
  refine MagneticSymbol.Jet.ext ?_ ?_ ?_ <;> funext κ
  · exact symbT_smul c J.k₀ κ
  · exact symbT_smul c J.k₁ κ
  · exact symbT_smul c J.k₂ κ

omit [DecidableEq ι] in
/-- The symbol of the segment of jets is the segment of their symbols. -/
theorem symb_segment (hJ : J.HasExpMoments ε) (hK : K.HasExpMoments ε) (t : ℝ) :
    (segment J K t).symb = MagneticSymbol.Jet.segment J.symb K.symb t := by
  rw [segment, symb_add (hJ.smul _) (hK.smul _), symb_smul, symb_smul]
  rfl

/-- **The symbol of the product of jets is the truncated star product of the symbols.** -/
theorem symb_mul (Θ : ι → ι → ℝ) (hJ : J.HasExpMoments ε) (hK : K.HasExpMoments ε) :
    (J.mul Θ K).symb = MagneticSymbol.star Θ J.symb K.symb := by
  have e00 := hJ.exp₀.tconv_one hK.exp₀
  have e01 := hJ.exp₀.tconv_one hK.exp₁
  have e10 := hJ.exp₁.tconv_one hK.exp₀
  have e02 := hJ.exp₀.tconv_one hK.exp₂
  have e11 := hJ.exp₁.tconv_one hK.exp₁
  have e20 := hJ.exp₂.tconv_one hK.exp₀
  have f00 := hJ.exp₀.tconv_phaseCoeff₁ Θ hK.exp₀
  have f01 := hJ.exp₀.tconv_phaseCoeff₁ Θ hK.exp₁
  have f10 := hJ.exp₁.tconv_phaseCoeff₁ Θ hK.exp₀
  have g00 := hJ.exp₀.tconv_phaseCoeff₂ Θ hK.exp₀
  refine MagneticSymbol.Jet.ext ?_ ?_ ?_
  · rw [MagneticSymbol.star_c₀_eq]
    funext κ
    exact symbT_tconv_one hJ.exp₀.summable_norm hK.exp₀.summable_norm κ
  · rw [MagneticSymbol.star_c₁_eq]
    funext κ
    change symbT (tconv (fun _ _ ↦ 1) J.k₀ K.k₁ + tconv (fun _ _ ↦ 1) J.k₁ K.k₀ +
      tconv (phaseCoeff₁ (intPhase Θ)) J.k₀ K.k₀) κ = _
    rw [symbT_add (e01.add e10).summable_norm f00.summable_norm,
      symbT_add e01.summable_norm e10.summable_norm,
      symbT_tconv_one hJ.exp₀.summable_norm hK.exp₁.summable_norm,
      symbT_tconv_one hJ.exp₁.summable_norm hK.exp₀.summable_norm,
      symbT_tconv_phaseCoeff₁ Θ hJ.exp₀ hK.exp₀]
    rfl
  · rw [MagneticSymbol.star_c₂_eq]
    funext κ
    change symbT (tconv (fun _ _ ↦ 1) J.k₀ K.k₂ + tconv (fun _ _ ↦ 1) J.k₁ K.k₁ +
      tconv (fun _ _ ↦ 1) J.k₂ K.k₀ + tconv (phaseCoeff₁ (intPhase Θ)) J.k₀ K.k₁ +
      tconv (phaseCoeff₁ (intPhase Θ)) J.k₁ K.k₀ +
      tconv (phaseCoeff₂ (intPhase Θ)) J.k₀ K.k₀) κ = _
    rw [symbT_add ((((e02.add e11).add e20).add f01).add f10).summable_norm g00.summable_norm,
      symbT_add (((e02.add e11).add e20).add f01).summable_norm f10.summable_norm,
      symbT_add ((e02.add e11).add e20).summable_norm f01.summable_norm,
      symbT_add (e02.add e11).summable_norm e20.summable_norm,
      symbT_add e02.summable_norm e11.summable_norm,
      symbT_tconv_one hJ.exp₀.summable_norm hK.exp₂.summable_norm,
      symbT_tconv_one hJ.exp₁.summable_norm hK.exp₁.summable_norm,
      symbT_tconv_one hJ.exp₂.summable_norm hK.exp₀.summable_norm,
      symbT_tconv_phaseCoeff₁ Θ hJ.exp₀ hK.exp₁, symbT_tconv_phaseCoeff₁ Θ hJ.exp₁ hK.exp₀,
      symbT_tconv_phaseCoeff₂ Θ hJ.exp₀ hK.exp₀]
    rfl

omit [DecidableEq ι] in
/-- **The symbol of `b₀` is the inverse symbol**. -/
theorem symbT_invK₀ (hJ : J.HasExpMoments ε) (hu : ∀ κ, IsUnit (symbT J.k₀ κ))
    (hb : ExpMoments ε J.invK₀) : symbT J.invK₀ = MagneticSymbol.invC₀ J.symb := by
  funext κ
  have h := symbT_tconv_one hJ.exp₀.summable_norm hb.summable_norm κ
  rw [invK₀, tconv_one_invKernelT hJ.exp₀.summable_norm hu, symbT_single_zero_one] at h
  change symbT (invKernelT J.k₀) κ = Ring.inverse (symbT J.k₀ κ)
  calc symbT (invKernelT J.k₀) κ = (Ring.inverse (symbT J.k₀ κ) * symbT J.k₀ κ) *
        symbT (invKernelT J.k₀) κ := by rw [Ring.inverse_mul_cancel _ (hu κ), one_mul]
    _ = Ring.inverse (symbT J.k₀ κ) := by rw [mul_assoc, ← h, mul_one]

/-- **The symbol of the inverse jet is the truncated `⋆`-inverse of the symbol.** -/
theorem symb_inv (Θ : ι → ι → ℝ) (hJ : J.HasExpMoments ε) (hu : ∀ κ, IsUnit (symbT J.k₀ κ))
    (hb : ExpMoments ε J.invK₀) : (J.inv Θ).symb = MagneticSymbol.starInv Θ J.symb := by
  have h₀ := symbT_invK₀ hJ hu hb
  have hb₁ := expMoments_invK₁ Θ hJ hb
  have h₁ : symbT (J.invK₁ Θ) = MagneticSymbol.invC₁ Θ J.symb := by
    funext κ
    rw [invK₁, symbT_neg, symbT_tconv_one hb.summable_norm
      (expMoments_invX₁ Θ hJ hb).summable_norm, invX₁,
      symbT_add (hJ.exp₁.tconv_one hb).summable_norm
        (hJ.exp₀.tconv_phaseCoeff₁ Θ hb).summable_norm,
      symbT_tconv_one hJ.exp₁.summable_norm hb.summable_norm,
      symbT_tconv_phaseCoeff₁ Θ hJ.exp₀ hb, h₀]
    rfl
  have e1 := hJ.exp₁.tconv_one hb₁
  have e2 := hJ.exp₂.tconv_one hb
  have e3 := hJ.exp₀.tconv_phaseCoeff₁ Θ hb₁
  have e4 := hJ.exp₁.tconv_phaseCoeff₁ Θ hb
  have e5 := hJ.exp₀.tconv_phaseCoeff₂ Θ hb
  have h₂ : symbT (J.invK₂ Θ) = MagneticSymbol.invC₂ Θ J.symb := by
    funext κ
    rw [invK₂, symbT_neg, symbT_tconv_one hb.summable_norm
      (expMoments_invX₂ Θ hJ hb).summable_norm, invX₂,
      symbT_add (((e1.add e2).add e3).add e4).summable_norm e5.summable_norm,
      symbT_add ((e1.add e2).add e3).summable_norm e4.summable_norm,
      symbT_add (e1.add e2).summable_norm e3.summable_norm,
      symbT_add e1.summable_norm e2.summable_norm,
      symbT_tconv_one hJ.exp₁.summable_norm hb₁.summable_norm,
      symbT_tconv_one hJ.exp₂.summable_norm hb.summable_norm,
      symbT_tconv_phaseCoeff₁ Θ hJ.exp₀ hb₁, symbT_tconv_phaseCoeff₁ Θ hJ.exp₁ hb,
      symbT_tconv_phaseCoeff₂ Θ hJ.exp₀ hb, h₀, h₁]
    rfl
  exact MagneticSymbol.Jet.ext h₀ h₁ h₂

end Symbol

end TJet

/-! ### The remainder of the product of jets -/

section Remainder

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ≥0}
  {k l : (ι → ℤ) → Matrix n n ℂ}

theorem norm_ofKernel_tconv_phaseJet_le (Θ : ι → ι → ℝ) (c : Fin 3)
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (hk : ExpMoments ε k) (hl : ExpMoments ε l) {N : ℝ}
    (hkN : ∀ m, m ≤ 2 → momentNorm ε m k ≤ N) (hlN : ∀ m, m ≤ 2 → momentNorm ε m l ≤ N) :
    ‖(TwistedL1.ofKernel (tconv (phaseJet Θ c) k l) : TwistedL1 (SubmulWeight.expL1 ε) θ n)‖ ≤
      (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 * N ^ 2 := by
  have hc : (c : ℕ) ≤ 2 := by have := c.isLt; omega
  have hM0 := sum_abs_Θ_nonneg Θ
  have h1 := hkN (0 + c) (by omega)
  have h2 := hlN (0 + c) (by omega)
  have hN0 : 0 ≤ N := (momentNorm_nonneg _ _ _).trans h1
  rw [norm_ofKernel_eq (hk.tconv_phaseJet Θ c hl).wSummable]
  refine (momentNorm_tconv_phaseJet_le Θ c hk hl 0).trans ?_
  have hpow : (∑ a, ∑ b, |Θ a b|) ^ (c : ℕ) ≤ (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 :=
    (pow_le_pow_left₀ hM0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hc)
  calc _ ≤ (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 * (N * N) :=
        mul_le_mul hpow (mul_le_mul h1 h2 (momentNorm_nonneg _ _ _) hN0)
          (mul_nonneg (momentNorm_nonneg _ _ _) (momentNorm_nonneg _ _ _)) (by positivity)
    _ = _ := by ring

theorem norm_ofKernel_tconv_phaseRem_le_of_momentNorm (Θ : ι → ι → ℝ) (s : ℝ)
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (hk : ExpMoments ε k) (hl : ExpMoments ε l) {N : ℝ}
    (hkN : momentNorm ε 3 k ≤ N) (hlN : momentNorm ε 3 l ≤ N) :
    ‖(TwistedL1.ofKernel (tconv (phaseRem (intPhase Θ) s) k l) :
        TwistedL1 (SubmulWeight.expL1 ε) θ n)‖ ≤
      |s| ^ 3 * (4 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2) := by
  refine (norm_ofKernel_tconv_phaseRem_le Θ s hk hl).trans ?_
  have hM0 := sum_abs_Θ_nonneg Θ
  have hN0 : 0 ≤ N := (momentNorm_nonneg _ _ _).trans hkN
  have h3 : (∑ a, ∑ b, |Θ a b|) ^ 3 ≤ (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 :=
    pow_le_pow_left₀ hM0 (by linarith) 3
  have hkl : momentNorm ε 3 k * momentNorm ε 3 l ≤ N ^ 2 := by
    rw [sq]
    exact mul_le_mul hkN hlN (momentNorm_nonneg _ _ _) hN0
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg s) 3)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) hkl
    (mul_nonneg (momentNorm_nonneg _ _ _) (momentNorm_nonneg _ _ _)) (by positivity)

/-- **The first-order product estimate**: `‖k ⋆_s l - k ⋆₀ l‖ ≤ 6 (1 + ‖Θ‖)³ N² |s|`. -/
theorem norm_ofKernel_mul_ofKernel_sub_le (Θ : ι → ι → ℝ) {s : ℝ} (hs : |s| ≤ 1)
    (hk : ExpMoments ε k) (hl : ExpMoments ε l) {N : ℝ}
    (hkN : ∀ m, m ≤ 3 → momentNorm ε m k ≤ N) (hlN : ∀ m, m ≤ 3 → momentNorm ε m l ≤ N) :
    ‖(TwistedL1.ofKernel k * TwistedL1.ofKernel l :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) -
      TwistedL1.ofKernel (tconv (fun _ _ ↦ 1) k l)‖ ≤
      |s| * (6 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2) := by
  have hM0 := sum_abs_Θ_nonneg Θ
  have hN0 : 0 ≤ N := (momentNorm_nonneg _ _ _).trans (hkN 0 (by norm_num))
  have hs0 := abs_nonneg s
  rw [ofKernel_mul_ofKernel_eq Θ s hk hl, Fin.sum_univ_three, phaseJet_zero]
  have e : ∀ P₀ P₁ P₂ R : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
      (s : ℂ) ^ ((0 : Fin 3) : ℕ) • P₀ + (s : ℂ) ^ ((1 : Fin 3) : ℕ) • P₁ +
        (s : ℂ) ^ ((2 : Fin 3) : ℕ) • P₂ + R - P₀ = (s : ℂ) • P₁ + (s : ℂ) ^ 2 • P₂ + R := by
    intro P₀ P₁ P₂ R
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul]
    abel
  rw [e]
  have hP (c : Fin 3) := norm_ofKernel_tconv_phaseJet_le Θ c (θ := s • intPhase Θ) hk hl
    (fun m hm ↦ hkN m (by omega)) (fun m hm ↦ hlN m (by omega))
  have hR := norm_ofKernel_tconv_phaseRem_le_of_momentNorm Θ s (θ := s • intPhase Θ) hk hl
    (hkN 3 le_rfl) (hlN 3 le_rfl)
  have h23 : (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 ≤ (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hs2 : |s| ^ 2 ≤ |s| := by nlinarith
  have hs3 : |s| ^ 3 ≤ |s| := by nlinarith [pow_nonneg hs0 2]
  set A := (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 * N ^ 2 with hA
  set A' := (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2 with hA'
  have hAA : A ≤ A' := mul_le_mul_of_nonneg_right h23 (sq_nonneg N)
  have hA0 : 0 ≤ A := by positivity
  calc _ ≤ ‖(s : ℂ) • TwistedL1.ofKernel (tconv (phaseJet Θ 1) k l) +
        (s : ℂ) ^ 2 • TwistedL1.ofKernel (tconv (phaseJet Θ 2) k l)‖ +
        ‖(TwistedL1.ofKernel (tconv (phaseRem (intPhase Θ) s) k l) :
          TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n)‖ := norm_add_le _ _
    _ ≤ (|s| * A + |s| ^ 2 * A) + |s| ^ 3 * (4 * A') := by
        refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hP 1) hs0
        · rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hP 2) (pow_nonneg hs0 2)
        · refine hR.trans (le_of_eq ?_)
          rw [hA']
          ring
    _ ≤ |s| * (6 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2) := by
        have h1 : |s| ^ 2 * A ≤ |s| * A := mul_le_mul_of_nonneg_right hs2 hA0
        have h2 : |s| ^ 3 * (4 * A') ≤ |s| * (4 * A') :=
          mul_le_mul_of_nonneg_right hs3 (by positivity)
        have h3 : |s| * A ≤ |s| * A' := mul_le_mul_of_nonneg_left hAA hs0
        have e6 : |s| * (6 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2) = 6 * (|s| * A') := by
          rw [hA']
          ring
        rw [e6]
        nlinarith

namespace TJet

variable {J K : TJet ι n}

/-- **The remainder of the product of jets**: in the weighted twisted algebra of phase `s θ`,
`J(s) K(s) = (J ⋆ K)(s) + O(|s|³)`, with an explicit constant in terms of a bound `N` on the
moment norms of order at most `3` of the kernels. -/
theorem norm_mul_sub_le (Θ : ι → ι → ℝ) (hJ : J.HasExpMoments ε) (hK : K.HasExpMoments ε)
    {N : ℝ} (hJN : ∀ a m, m ≤ 3 → momentNorm ε m (J.comp a) ≤ N)
    (hKN : ∀ a m, m ≤ 3 → momentNorm ε m (K.comp a) ≤ N) {s : ℝ} (hs : |s| ≤ 1) :
    ‖(TwistedL1.ofKernel (J.eval s) * TwistedL1.ofKernel (K.eval s) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) -
      TwistedL1.ofKernel ((J.mul Θ K).eval s)‖ ≤
      63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2 * |s| ^ 3 := by
  have hM0 := sum_abs_Θ_nonneg Θ
  have hN0 : 0 ≤ N := (momentNorm_nonneg _ _ _).trans (hJN 0 0 (by norm_num))
  have hs0 := abs_nonneg s
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → Fin 3 → Fin 3 →
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
      P = fun c a b ↦ TwistedL1.ofKernel (tconv (phaseJet Θ c) (J.comp a) (K.comp b)) :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin 3 → Fin 3 → TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
      R = fun a b ↦ TwistedL1.ofKernel (tconv (phaseRem (intPhase Θ) s) (J.comp a) (K.comp b)) :=
    ⟨_, rfl⟩
  have hXY (a b : Fin 3) : (TwistedL1.ofKernel (J.comp a) * TwistedL1.ofKernel (K.comp b) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) =
      ∑ c : Fin 3, (s : ℂ) ^ (c : ℕ) • P c a b + R a b := by
    rw [ofKernel_mul_ofKernel_eq Θ s (hJ.comp a) (hK.comp b), hP, hR]
  have hJK : (TwistedL1.ofKernel ((J.mul Θ K).eval s) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) =
      P 0 0 0 + (s : ℂ) • (P 0 0 1 + P 0 1 0 + P 1 0 0) +
        (s : ℂ) ^ 2 • (P 0 0 2 + P 0 1 1 + P 0 2 0 + P 1 0 1 + P 1 1 0 + P 2 0 0) := by
    have hker (c a b : Fin 3) : (TwistedL1.ofKernel (tconv (phaseJet Θ c) (J.comp a) (K.comp b)) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n).kernel =
        tconv (phaseJet Θ c) (J.comp a) (K.comp b) :=
      TwistedL1.kernel_ofKernel ((hJ.comp a).tconv_phaseJet Θ c (hK.comp b)).wSummable
    rw [hP]
    refine TwistedL1.ext ?_
    simp only [TwistedL1.kernel_add, TwistedL1.kernel_smul,
      TwistedL1.kernel_ofKernel ((hJ.mul Θ hK).eval s).wSummable, hker]
    simp only [comp_zero, comp_one, comp_two, phaseJet_zero, phaseJet_one, phaseJet_two]
    rfl
  have hexp : (TwistedL1.ofKernel (J.eval s) * TwistedL1.ofKernel (K.eval s) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) -
      TwistedL1.ofKernel ((J.mul Θ K).eval s) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (if (a : ℕ) + b + c ≤ 2 then 0 else (s : ℂ) ^ ((a : ℕ) + b + c)) • P c a b +
      ∑ a : Fin 3, ∑ b : Fin 3, (s : ℂ) ^ ((a : ℕ) + b) • R a b := by
    rw [ofKernel_eval hJ s, ofKernel_eval hK s, hJK, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, hXY]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, one_smul, zero_add, add_zero, Nat.reduceAdd, Nat.reduceLeDiff,
      ite_true, ite_false, zero_smul]
    module
  rw [hexp]
  have hPn (c a b : Fin 3) : ‖P c a b‖ ≤ (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 * N ^ 2 := by
    rw [hP]
    exact norm_ofKernel_tconv_phaseJet_le Θ c (hJ.comp a) (hK.comp b)
      (fun m hm ↦ hJN a m (by omega)) (fun m hm ↦ hKN b m (by omega))
  have hRn (a b : Fin 3) : ‖R a b‖ ≤ |s| ^ 3 * (4 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2) := by
    rw [hR]
    exact norm_ofKernel_tconv_phaseRem_le_of_momentNorm Θ s (hJ.comp a) (hK.comp b)
      (hJN a 3 le_rfl) (hKN b 3 le_rfl)
  have hite (d : ℕ) : ‖(if d ≤ 2 then (0 : ℂ) else (s : ℂ) ^ d)‖ ≤ |s| ^ 3 := by
    split_ifs with h
    · simp only [norm_zero]
      positivity
    · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_of_le_one hs0 hs (by omega)
  have h23 : (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 ≤ (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  calc _ ≤ ‖∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (if (a : ℕ) + b + c ≤ 2 then 0 else (s : ℂ) ^ ((a : ℕ) + b + c)) • P c a b‖ +
        ‖∑ a : Fin 3, ∑ b : Fin 3, (s : ℂ) ^ ((a : ℕ) + b) • R a b‖ := norm_add_le _ _
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, ∑ _c : Fin 3,
          |s| ^ 3 * ((1 + ∑ a, ∑ b, |Θ a b|) ^ 2 * N ^ 2) +
        ∑ _a : Fin 3, ∑ _b : Fin 3, |s| ^ 3 * (4 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2) := by
      refine add_le_add ?_ ?_
      · refine norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦
          norm_sum_le_of_le _ fun c _ ↦ ?_
        rw [norm_smul]
        exact mul_le_mul (hite _) (hPn c a b) (norm_nonneg _) (by positivity)
      · refine norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦ ?_
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hRn a b)
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_one₀ hs0 hs
    _ = 27 * (|s| ^ 3 * ((1 + ∑ a, ∑ b, |Θ a b|) ^ 2 * N ^ 2)) +
        9 * (|s| ^ 3 * (4 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2 * |s| ^ 3 := by
      have h := mul_le_mul_of_nonneg_left h23 (mul_nonneg (pow_nonneg hs0 3) (sq_nonneg N))
      nlinarith

end TJet

end Remainder

/-! ### Families with a jet and their inverses -/

section Inverse

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ≥0}

/-- **A family of kernels with a second-order jet in the field**: `h(s) = J₀ + s J₁ + s² J₂ +
R(s)` for `|s| ≤ 1`, with kernels `J_i` of exponential moments of rate `ε` and a remainder
`∑_v e^{ε|v|₁} ‖R(s)(v)‖ ≤ B |s|³`. -/
structure HasTwistedJet (ε : ℝ≥0) (h : ℝ → (ι → ℤ) → Matrix n n ℂ) (J : TJet ι n) (B : ℝ) :
    Prop where
  hasExpMoments : J.HasExpMoments ε
  wSummable : ∀ s, |s| ≤ 1 → WSummable (SubmulWeight.expL1 ε) (h s)
  norm_sub_le : ∀ s, |s| ≤ 1 → momentNorm ε 0 (h s - J.eval s) ≤ B * |s| ^ 3

variable {h : ℝ → (ι → ℤ) → Matrix n n ℂ} {J : TJet ι n} {B : ℝ}

theorem HasTwistedJet.nonneg (hh : HasTwistedJet ε h J B) : 0 ≤ B := by
  have h1 := (momentNorm_nonneg _ _ _).trans (hh.norm_sub_le 1 (by simp))
  simpa using h1

theorem HasTwistedJet.norm_ofKernel_sub_le {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    (hh : HasTwistedJet ε h J B) {s : ℝ} (hs : |s| ≤ 1) :
    ‖(TwistedL1.ofKernel (h s) : TwistedL1 (SubmulWeight.expL1 ε) θ n) -
      TwistedL1.ofKernel (J.eval s)‖ ≤ B * |s| ^ 3 := by
  have h1 := hh.wSummable s hs
  have h2 := (hh.hasExpMoments.eval s).wSummable
  rw [← TwistedL1.ofKernel_sub h1 h2, norm_ofKernel_eq (h1.sub h2)]
  exact hh.norm_sub_le s hs

theorem HasTwistedJet.mono {ε' : ℝ≥0} (hh : HasTwistedJet ε h J B) (hε : ε' ≤ ε) :
    HasTwistedJet ε' h J B where
  hasExpMoments := hh.hasExpMoments.mono hε
  wSummable s hs := wSummable_expPoly_zero_iff.1
    ((wSummable_expPoly_zero_iff.2 (hh.wSummable s hs)).expPoly_mono hε le_rfl)
  norm_sub_le s hs := (momentNorm_mono (wSummable_expPoly_zero_iff.2 ((hh.wSummable s hs).sub
    (hh.hasExpMoments.eval s).wSummable)) hε le_rfl).trans (hh.norm_sub_le s hs)

/-- **Jets of families are convex**: the segment `(1 - t) h₀ + t h₁` has the segment of the jets
as jet, with remainder constant `B₀ + B₁`, for `0 ≤ t ≤ 1`. -/
theorem HasTwistedJet.segment {h₀ h₁ : ℝ → (ι → ℤ) → Matrix n n ℂ} {J₀ J₁ : TJet ι n}
    {B₀ B₁ : ℝ} (hh₀ : HasTwistedJet ε h₀ J₀ B₀) (hh₁ : HasTwistedJet ε h₁ J₁ B₁) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasTwistedJet ε (fun s ↦ ((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s)
      (TJet.segment J₀ J₁ t) (B₀ + B₁) where
  hasExpMoments := hh₀.hasExpMoments.segment hh₁.hasExpMoments t
  wSummable s hs := ((hh₀.wSummable s hs).smul _).add ((hh₁.wSummable s hs).smul _)
  norm_sub_le s hs := by
    have e : ((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s - (TJet.segment J₀ J₁ t).eval s =
        ((1 - t : ℝ) : ℂ) • (h₀ s - J₀.eval s) + ((t : ℝ) : ℂ) • (h₁ s - J₁.eval s) := by
      rw [TJet.eval_segment]
      module
    have w₀ := wSummable_expPoly_zero_iff.2
      ((hh₀.wSummable s hs).sub (hh₀.hasExpMoments.eval s).wSummable)
    have w₁ := wSummable_expPoly_zero_iff.2
      ((hh₁.wSummable s hs).sub (hh₁.hasExpMoments.eval s).wSummable)
    change momentNorm ε 0 (((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s -
      (TJet.segment J₀ J₁ t).eval s) ≤ _
    rw [e]
    refine (momentNorm_add_le (w₀.smul _) (w₁.smul _)).trans ?_
    rw [momentNorm_smul, momentNorm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    have h0 := hh₀.norm_sub_le s hs
    have h1 := hh₁.norm_sub_le s hs
    have hB₀ := hh₀.nonneg
    have hB₁ := hh₁.nonneg
    have hs3 := pow_nonneg (abs_nonneg s) 3
    have a1 := mul_le_mul_of_nonneg_left h0 (by linarith : (0 : ℝ) ≤ 1 - t)
    have a2 := mul_le_mul_of_nonneg_left h1 ht0
    have a3 := mul_nonneg ht0 (mul_nonneg hB₀ hs3)
    have a4 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (mul_nonneg hB₁ hs3)
    nlinarith

/-- **The magnetic inverse of a family with a jet, quantitatively**: if the zero-field kernel
`J₀` has invertible symbol and its inverse Fourier coefficients `b₀` have exponential moments,
and `N` bounds the moment norms of order at most `3` of the kernels of `J` and of the inverse
jet `J⁻¹ = (b₀, b₁, b₂)`, then for `|s| ≤ 1 / (2L + 2)`, `L = (B + 2N) N + 63 (1 + ‖Θ‖)³ N²`,
`h(s)` is a unit of the weighted twisted algebra of phase `s θ`, `‖h(s)⁻¹‖ ≤ 2N` and
`‖h(s)⁻¹ - J⁻¹(s)‖ ≤ 2N (3NB + 63 (1 + ‖Θ‖)³ N²) |s|³`. -/
theorem HasTwistedJet.inverse_of_momentNorm_le (Θ : ι → ι → ℝ) {N : ℝ}
    (hh : HasTwistedJet ε h J B) (hu : ∀ κ, IsUnit (symbT J.k₀ κ))
    (hb : ExpMoments ε J.invK₀) (hJN : ∀ a m, m ≤ 3 → momentNorm ε m (J.comp a) ≤ N)
    (hbN : ∀ a m, m ≤ 3 → momentNorm ε m ((J.inv Θ).comp a) ≤ N) {s : ℝ}
    (hs : |s| ≤ 1 / (2 * ((B + 2 * N) * N + 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2) + 2)) :
    IsUnit (TwistedL1.ofKernel (h s) : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) ∧
    ‖Ring.inverse (TwistedL1.ofKernel (h s) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n)‖ ≤ 2 * N ∧
    ‖Ring.inverse (TwistedL1.ofKernel (h s) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) -
      TwistedL1.ofKernel ((J.inv Θ).eval s)‖ ≤
      2 * N * (3 * N * B + 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2) * |s| ^ 3 := by
  set Q := 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 with hQ
  set L := (B + 2 * N) * N + Q * N ^ 2 with hL
  have hJ := hh.hasExpMoments
  have hbJ : (J.inv Θ).HasExpMoments ε := hJ.inv Θ hb
  have hB0 : 0 ≤ B := hh.nonneg
  have hN0 : 0 ≤ N := (momentNorm_nonneg ε 0 _).trans (hJN 0 0 (by norm_num))
  have hM0 := sum_abs_Θ_nonneg Θ
  have hQ0 : 0 ≤ Q := by positivity
  have hL0 : 0 ≤ L := by positivity
  have hs0 := abs_nonneg s
  have h2L : 0 < 2 * L + 2 := by linarith
  have hsL : |s| * L ≤ 1 / 2 := by
    calc |s| * L ≤ 1 / (2 * L + 2) * L := mul_le_mul_of_nonneg_right hs hL0
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ h2L two_pos]
          linarith
  have hs1 : |s| ≤ 1 := hs.trans (by rw [div_le_one h2L]; linarith)
  obtain ⟨x, hx⟩ : ∃ x : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
      x = TwistedL1.ofKernel (h s) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
      X = TwistedL1.ofKernel (J.eval s) := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
      X₀ = TwistedL1.ofKernel J.k₀ := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
      B₀ = TwistedL1.ofKernel J.invK₀ := ⟨_, rfl⟩
  obtain ⟨Jb, hJb⟩ : ∃ Jb : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
      Jb = TwistedL1.ofKernel ((J.inv Θ).eval s) := ⟨_, rfl⟩
  rw [← hx, ← hJb]
  have hcomp (a : Fin 3) : ‖(TwistedL1.ofKernel (J.comp a) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n)‖ ≤ N := by
    rw [norm_ofKernel_eq (hJ.comp a).wSummable]
    exact hJN a 0 (by norm_num)
  have hbcomp (a : Fin 3) : ‖(TwistedL1.ofKernel ((J.inv Θ).comp a) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n)‖ ≤ N := by
    rw [norm_ofKernel_eq (hbJ.comp a).wSummable]
    exact hbN a 0 (by norm_num)
  have hxX : ‖x - X‖ ≤ B * |s| ^ 3 := by
    rw [hx, hX]
    exact hh.norm_ofKernel_sub_le hs1
  have hs3 : |s| ^ 3 ≤ |s| := by nlinarith [pow_nonneg hs0 2]
  have hs2 : |s| ^ 2 ≤ |s| := by nlinarith
  have hXX₀ : ‖X - X₀‖ ≤ 2 * N * |s| := by
    have e : X - X₀ = (s : ℂ) • TwistedL1.ofKernel (J.comp 1) +
        (s : ℂ) ^ 2 • TwistedL1.ofKernel (J.comp 2) := by
      rw [hX, hX₀, TJet.ofKernel_eval hJ s, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
        TJet.comp_zero]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (hcomp 1) hs0
    have h2 := mul_le_mul_of_nonneg_left (hcomp 2) (pow_nonneg hs0 2)
    nlinarith [mul_le_mul_of_nonneg_right hs2 hN0]
  have hxX₀ : ‖x - X₀‖ ≤ |s| * (B + 2 * N) := by
    calc ‖x - X₀‖ = ‖(x - X) + (X - X₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ B * |s| ^ 3 + 2 * N * |s| := (norm_add_le _ _).trans (add_le_add hxX hXX₀)
      _ ≤ |s| * (B + 2 * N) := by nlinarith [mul_le_mul_of_nonneg_left hs3 hB0]
  have hB₀n : ‖B₀‖ ≤ N := by
    rw [hB₀]
    exact hbcomp 0
  have hQ6 : 6 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2 ≤ Q * N ^ 2 := by
    rw [hQ]
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + ∑ a, ∑ b, |Θ a b|) 3
    nlinarith [sq_nonneg N]
  have hX₀B₀ : ‖X₀ * B₀ - 1‖ ≤ |s| * (Q * N ^ 2) := by
    have h := norm_ofKernel_mul_ofKernel_sub_le Θ hs1 hJ.exp₀ hb (hJN 0) (hbN 0)
    rw [TJet.invK₀, tconv_one_invKernelT hJ.exp₀.summable_norm hu,
      TwistedL1.ofKernel_single_zero_one] at h
    rw [hX₀, hB₀]
    exact h.trans (mul_le_mul_of_nonneg_left hQ6 hs0)
  have hB₀X₀ : ‖B₀ * X₀ - 1‖ ≤ |s| * (Q * N ^ 2) := by
    have h := norm_ofKernel_mul_ofKernel_sub_le Θ hs1 hb hJ.exp₀ (hbN 0) (hJN 0)
    rw [TJet.invK₀, tconv_invKernelT_one hJ.exp₀.summable_norm hu,
      TwistedL1.ofKernel_single_zero_one] at h
    rw [hX₀, hB₀]
    exact h.trans (mul_le_mul_of_nonneg_left hQ6 hs0)
  have hxB : ‖x * B₀ - 1‖ ≤ |s| * L := by
    have e : x * B₀ - 1 = (x - X₀) * B₀ + (X₀ * B₀ - 1) := by noncomm_ring
    rw [e]
    calc ‖(x - X₀) * B₀ + (X₀ * B₀ - 1)‖ ≤ ‖x - X₀‖ * ‖B₀‖ + |s| * (Q * N ^ 2) :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) hX₀B₀)
      _ ≤ |s| * (B + 2 * N) * N + |s| * (Q * N ^ 2) :=
          add_le_add (mul_le_mul hxX₀ hB₀n (norm_nonneg _) (by positivity)) le_rfl
      _ = |s| * L := by rw [hL]; ring
  have hBx : ‖B₀ * x - 1‖ ≤ |s| * L := by
    have e : B₀ * x - 1 = B₀ * (x - X₀) + (B₀ * X₀ - 1) := by noncomm_ring
    rw [e]
    calc ‖B₀ * (x - X₀) + (B₀ * X₀ - 1)‖ ≤ ‖B₀‖ * ‖x - X₀‖ + |s| * (Q * N ^ 2) :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) hB₀X₀)
      _ ≤ N * (|s| * (B + 2 * N)) + |s| * (Q * N ^ 2) :=
          add_le_add (mul_le_mul hB₀n hxX₀ (norm_nonneg _) hN0) le_rfl
      _ = |s| * L := by rw [hL]; ring
  have h1 : ‖Ring.inverse (1 : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n)‖ ≤ 1 := by
    rw [Ring.inverse_one]
    exact TwistedL1.norm_one_le_of_apply_zero (by simp [SubmulWeight.expL1_apply])
  obtain ⟨hu₁, hn₁⟩ := isUnit_and_norm_ringInverse_le isUnit_one h1
    (by rw [one_mul]; exact hxB.trans hsL)
  obtain ⟨hu₂, -⟩ := isUnit_and_norm_ringInverse_le isUnit_one h1
    (by rw [one_mul]; exact hBx.trans hsL)
  have hux : IsUnit x := isUnit_of_isUnit_mul_of_isUnit_mul hu₁ hu₂
  have hinv : ‖Ring.inverse x‖ ≤ 2 * N := by
    rw [ringInverse_eq_mul_ringInverse_mul hux hu₁]
    calc ‖B₀ * Ring.inverse (x * B₀)‖ ≤ ‖B₀‖ * ‖Ring.inverse (x * B₀)‖ := norm_mul_le _ _
      _ ≤ N * (2 * 1) := mul_le_mul hB₀n hn₁ (norm_nonneg _) hN0
      _ = 2 * N := by ring
  refine ⟨hux, hinv, ?_⟩
  have hJbn : ‖Jb‖ ≤ 3 * N := by
    have hterm (a : Fin 3) : ‖(s : ℂ) ^ (a : ℕ) • (TwistedL1.ofKernel ((J.inv Θ).comp a) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n)‖ ≤ N := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs0 hs1)).trans (hbcomp _)
    rw [hJb, TJet.ofKernel_eval hbJ s, Fin.sum_univ_three]
    have h01 := norm_add_le ((s : ℂ) ^ ((0 : Fin 3) : ℕ) • (TwistedL1.ofKernel ((J.inv Θ).comp 0) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n))
      ((s : ℂ) ^ ((1 : Fin 3) : ℕ) • TwistedL1.ofKernel ((J.inv Θ).comp 1))
    refine (norm_add_le _ _).trans ?_
    linarith [hterm 0, hterm 1, hterm 2]
  have hXJb : ‖X * Jb - 1‖ ≤ Q * N ^ 2 * |s| ^ 3 := by
    have h := TJet.norm_mul_sub_le Θ hJ hbJ hJN hbN hs1
    rw [TJet.mul_inv Θ hJ hu hb, TJet.ofKernel_one_eval] at h
    rw [hX, hJb]
    exact h
  have hxJb : ‖x * Jb - 1‖ ≤ (3 * N * B + Q * N ^ 2) * |s| ^ 3 := by
    have e : x * Jb - 1 = (x - X) * Jb + (X * Jb - 1) := by noncomm_ring
    rw [e]
    calc ‖(x - X) * Jb + (X * Jb - 1)‖ ≤ ‖x - X‖ * ‖Jb‖ + Q * N ^ 2 * |s| ^ 3 :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) hXJb)
      _ ≤ B * |s| ^ 3 * (3 * N) + Q * N ^ 2 * |s| ^ 3 :=
          add_le_add (mul_le_mul hxX hJbn (norm_nonneg _) (by positivity)) le_rfl
      _ = (3 * N * B + Q * N ^ 2) * |s| ^ 3 := by ring
  have e : Ring.inverse x - Jb = Ring.inverse x * (1 - x * Jb) := by
    rw [mul_sub, mul_one, ← mul_assoc, Ring.inverse_mul_cancel x hux, one_mul]
  rw [e]
  calc ‖Ring.inverse x * (1 - x * Jb)‖ ≤ ‖Ring.inverse x‖ * ‖1 - x * Jb‖ := norm_mul_le _ _
    _ ≤ 2 * N * ((3 * N * B + Q * N ^ 2) * |s| ^ 3) := by
        rw [norm_sub_rev]
        exact mul_le_mul hinv hxJb (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Inverse

/-! ### Wiener's lemma for kernels with exponential moments -/

section ZeroField

/-- `|e^x - 1| ≤ |x| e^{|x|}`. -/
theorem abs_exp_sub_one_le_mul_exp (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have hp := Real.exp_pos |x|
  have h1 : Real.exp |x| - 1 ≤ |x| * Real.exp |x| := by
    have h := Real.add_one_le_exp (-|x|)
    have he : Real.exp (-|x|) * Real.exp |x| = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  refine le_trans ?_ h1
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
  · have h2 := Real.add_one_le_exp x
    have h3 := Real.add_one_le_exp (-x)
    rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hx])]
    linarith

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ≥0}
  {k : (ι → ℤ) → Matrix n n ℂ}

theorem abs_dotInt_le (s : ι → ℝ) (v : ι → ℤ) : |dotInt s v| ≤ ‖s‖ * ∑ a, |(v a : ℝ)| := by
  have h1 := dotInt_le s v
  have h2 := dotInt_le (-s) v
  have e : dotInt (-s) v = -dotInt s v := by simp [dotInt]
  rw [e, norm_neg] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **The tilt estimate**: `∑_v |e^{s·v} - 1| ‖l(v)‖ ≤ δ ∑_v (1 + |v|₁) e^{ε|v|₁} g(v)` for
`‖s‖ ≤ δ ≤ ε` and `‖l‖ ≤ g`. -/
theorem tsum_abs_exp_dotInt_sub_one_mul_le {l : (ι → ℤ) → Matrix n n ℂ} {g : (ι → ℤ) → ℝ}
    (hg : Summable fun v ↦ SubmulWeight.expPoly ε 1 v * g v) (hl : ∀ v, ‖l v‖ ≤ g v)
    {δ : ℝ} (hδ : δ ≤ ε) {s : ι → ℝ} (hs : ‖s‖ ≤ δ) :
    ∑' v, |Real.exp (dotInt s v) - 1| * ‖l v‖ ≤
      δ * ∑' v, SubmulWeight.expPoly ε 1 v * g v := by
  have hδ0 : 0 ≤ δ := (norm_nonneg s).trans hs
  have hpt (v : ι → ℤ) : |Real.exp (dotInt s v) - 1| * ‖l v‖ ≤
      δ * (SubmulWeight.expPoly ε 1 v * g v) := by
    have hy0 : 0 ≤ ∑ a, |(v a : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hx : |dotInt s v| ≤ δ * ∑ a, |(v a : ℝ)| :=
      (abs_dotInt_le s v).trans (mul_le_mul_of_nonneg_right hs hy0)
    have hg0 : 0 ≤ g v := (norm_nonneg _).trans (hl v)
    have hxy : 0 ≤ δ * ∑ a, |(v a : ℝ)| := mul_nonneg hδ0 hy0
    have h1 : |Real.exp (dotInt s v) - 1| ≤
        δ * (∑ a, |(v a : ℝ)|) * Real.exp (δ * ∑ a, |(v a : ℝ)|) :=
      (abs_exp_sub_one_le_mul_exp _).trans
        (mul_le_mul hx (Real.exp_le_exp.2 hx) (Real.exp_pos _).le hxy)
    have h2 : δ * (∑ a, |(v a : ℝ)|) * Real.exp (δ * ∑ a, |(v a : ℝ)|) ≤
        δ * SubmulWeight.expPoly ε 1 v := by
      rw [SubmulWeight.expPoly_apply, pow_one, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hδ hy0)) (Real.exp_pos _).le
        (by linarith)) hδ0
    calc |Real.exp (dotInt s v) - 1| * ‖l v‖ ≤ (δ * SubmulWeight.expPoly ε 1 v) * g v :=
          mul_le_mul (h1.trans h2) (hl v) (norm_nonneg _)
            (mul_nonneg hδ0 ((SubmulWeight.expPoly ε 1).nonneg v))
      _ = _ := by ring
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) hpt (hg.mul_left δ)) (hg.mul_left δ)

theorem ExpMoments.summable_exp_mul (hk : ExpMoments ε k) {δ : ℝ} (hδ : δ ≤ ε) :
    Summable fun v ↦ Real.exp (δ * ∑ a, |(v a : ℝ)|) * ‖k v‖ :=
  Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun v ↦ mul_le_mul_of_nonneg_right (by
      rw [SubmulWeight.expPoly_zero_apply, SubmulWeight.expL1_apply]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hδ
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) (norm_nonneg _))
    (hk 0).summable

/-- Small tilts of a kernel with exponential moments are small perturbations. -/
theorem ExpMoments.exists_tilt_le (hk : ExpMoments ε k) (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ s : ι → ℝ, ‖s‖ ≤ δ →
      ∑' v, |Real.exp (dotInt s v) - 1| * ‖k v‖ ≤ η := by
  have hK := momentNorm_nonneg ε 1 k
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  refine ⟨min (ε : ℝ) (η / (momentNorm ε 1 k + 1)), lt_min hε' (by positivity), min_le_left _ _,
    fun s hs ↦ ?_⟩
  refine (tsum_abs_exp_dotInt_sub_one_mul_le (hk 1).summable (fun v ↦ le_rfl) (min_le_left _ _)
    hs).trans ?_
  change min (ε : ℝ) (η / (momentNorm ε 1 k + 1)) * momentNorm ε 1 k ≤ η
  calc min (ε : ℝ) (η / (momentNorm ε 1 k + 1)) * momentNorm ε 1 k
      ≤ η / (momentNorm ε 1 k + 1) * momentNorm ε 1 k :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hK
    _ ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

/-- **Wiener's lemma for kernels with exponential moments**: if the symbol of a kernel with
exponential moments of rate `ε > 0` is invertible everywhere, its inverse Fourier coefficients
decay exponentially. -/
theorem ExpMoments.exists_norm_invKernelT_le (hk : ExpMoments ε k) (hε : 0 < ε)
    (hu : ∀ κ, IsUnit (symbT k κ)) :
    ∃ C δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ v, ‖invKernelT k v‖ ≤ C * Real.exp (-δ * ∑ a, |(v a : ℝ)|) := by
  obtain ⟨M, hM, hMb⟩ := exists_norm_inverse_symbT_le hk.summable_norm hu
  obtain ⟨δ, hδ, hδε, hpert⟩ := hk.exists_tilt_le hε (η := 1 / (4 * M)) (by positivity)
  exact ⟨2 * M, δ, hδ, hδε, norm_invKernelT_le hM hδ (hk.summable_exp_mul hδε) hu hMb hpert⟩

end ZeroField

/-! ### The magnetic inverse of a family with a jet -/

section InverseJet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {ε : ℝ≥0} {h : ℝ → (ι → ℤ) → Matrix n n ℂ} {J : TJet ι n} {B : ℝ}

/-- **The magnetic inverse of a family with a second-order jet**: if `h(s) = J₀ + s J₁ +
s² J₂ + O(|s|³)` with kernels of exponential moments of rate `ε > 0` and the symbol of `J₀` is
invertible everywhere, then for some smaller rate `ε'` and `|s| ≤ s₀`, `h(s)` is a unit of the
weighted twisted algebra of phase `s θ`, `θ = intPhase Θ`, and its inverse is the inverse jet
`J⁻¹ = (b₀, b₁, b₂)` up to `O(|s|³)`; the symbol of `J⁻¹` is the truncated `⋆`-inverse
`MagneticSymbol.starInv Θ` of the symbol of `J`. -/
theorem HasTwistedJet.exists_inverse (Θ : ι → ι → ℝ) (hε : 0 < ε) (hh : HasTwistedJet ε h J B)
    (hu : ∀ κ, IsUnit (symbT J.k₀ κ)) :
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ε' ≤ ε ∧ (J.inv Θ).HasExpMoments ε' ∧
      (J.inv Θ).symb = MagneticSymbol.starInv Θ J.symb ∧ ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
        IsUnit (TwistedL1.ofKernel (h s) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) ∧
        ‖Ring.inverse (TwistedL1.ofKernel (h s) :
            TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) -
          TwistedL1.ofKernel ((J.inv Θ).eval s)‖ ≤ C * |s| ^ 3 := by
  have hJ := hh.hasExpMoments
  obtain ⟨C₀, δ, hδ, -, hdec⟩ := hJ.exp₀.exists_norm_invKernelT_le hε hu
  set ε₂ : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩ with hε₂
  set ε' : ℝ≥0 := min ε ε₂ with hε'
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' ≤ ε₂ := min_le_right _ _
  have hε'0 : 0 < ε' := lt_min hε (NNReal.coe_pos.1 (half_pos hδ))
  have hb : ExpMoments ε' J.invK₀ :=
    (expMoments_of_norm_le hδ hdec : ExpMoments ε₂ J.invK₀).mono hε'2
  have hh' := hh.mono hε'ε
  have hJ' := hJ.mono hε'ε
  have hbJ := hJ'.inv Θ hb
  set N := ∑ a : Fin 3, ∑ m ∈ Finset.range 4,
    (momentNorm ε' m (J.comp a) + momentNorm ε' m ((J.inv Θ).comp a)) with hN
  have hf (a : Fin 3) (m : ℕ) :
      0 ≤ momentNorm ε' m (J.comp a) + momentNorm ε' m ((J.inv Θ).comp a) :=
    add_nonneg (momentNorm_nonneg _ _ _) (momentNorm_nonneg _ _ _)
  have hterm (a : Fin 3) (m : ℕ) (hm : m ≤ 3) :
      momentNorm ε' m (J.comp a) + momentNorm ε' m ((J.inv Θ).comp a) ≤ N := by
    calc _ ≤ ∑ m' ∈ Finset.range 4,
          (momentNorm ε' m' (J.comp a) + momentNorm ε' m' ((J.inv Θ).comp a)) :=
          Finset.single_le_sum (f := fun m' ↦
            momentNorm ε' m' (J.comp a) + momentNorm ε' m' ((J.inv Θ).comp a))
            (fun m' _ ↦ hf a m') (Finset.mem_range.2 (by omega))
      _ ≤ N := Finset.single_le_sum (f := fun a' ↦ ∑ m' ∈ Finset.range 4,
          (momentNorm ε' m' (J.comp a') + momentNorm ε' m' ((J.inv Θ).comp a')))
          (fun a' _ ↦ Finset.sum_nonneg fun m' _ ↦ hf a' m') (Finset.mem_univ a)
  have hJN : ∀ a m, m ≤ 3 → momentNorm ε' m (J.comp a) ≤ N := fun a m hm ↦
    (le_add_of_nonneg_right (momentNorm_nonneg _ _ _)).trans (hterm a m hm)
  have hbN : ∀ a m, m ≤ 3 → momentNorm ε' m ((J.inv Θ).comp a) ≤ N := fun a m hm ↦
    (le_add_of_nonneg_left (momentNorm_nonneg _ _ _)).trans (hterm a m hm)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun m _ ↦ hf a m
  have hB0 := hh.nonneg
  have hL0 : 0 ≤ (B + 2 * N) * N + 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2 :=
    add_nonneg (mul_nonneg (by linarith) hN0) (by positivity)
  refine ⟨ε', hε'0, hε'ε, hbJ, TJet.symb_inv Θ hJ' hu hb,
    1 / (2 * ((B + 2 * N) * N + 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2) + 2),
    by positivity, 2 * N * (3 * N * B + 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2),
    fun s hs ↦ ?_⟩
  obtain ⟨h1, -, h3⟩ := hh'.inverse_of_momentNorm_le Θ hu hb hJN hbN hs
  exact ⟨h1, h3⟩

end InverseJet

/-! ### Uniformity along a segment -/

section Segment

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ≥0}
  {k l : (ι → ℤ) → Matrix n n ℂ}

omit [Fintype ι] [Fintype n] [DecidableEq n] in
theorem TJet.segment_comp (J₀ J₁ : TJet ι n) (t : ℝ) (a : Fin 3) :
    (TJet.segment J₀ J₁ t).comp a = ((1 - t : ℝ) : ℂ) • J₀.comp a + ((t : ℝ) : ℂ) • J₁.comp a := by
  fin_cases a <;> rfl

theorem momentNorm_segment_le {m : ℕ} (hk : WSummable (SubmulWeight.expPoly ε m) k)
    (hl : WSummable (SubmulWeight.expPoly ε m) l) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    momentNorm ε m (((1 - t : ℝ) : ℂ) • k + ((t : ℝ) : ℂ) • l) ≤
      momentNorm ε m k + momentNorm ε m l := by
  refine (momentNorm_add_le (hk.smul _) (hl.smul _)).trans ?_
  rw [momentNorm_smul, momentNorm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
  have h1 := momentNorm_nonneg ε m k
  have h2 := momentNorm_nonneg ε m l
  nlinarith

omit [Fintype ι] in
theorem summable_norm_smul (c : ℂ) (hk : Summable fun v ↦ ‖k v‖) :
    Summable fun v ↦ ‖(c • k) v‖ :=
  (hk.mul_left ‖c‖).congr fun v ↦ by rw [Pi.smul_apply, norm_smul]

/-- **The inverse symbol is bounded uniformly along a segment** of summable kernels with
invertible symbols: compactness of `[0, 1] × [-π, π]^ι` and periodicity. -/
theorem exists_norm_inverse_symbT_segment_le (hk : Summable fun v ↦ ‖k v‖)
    (hl : Summable fun v ↦ ‖l v‖)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ,
      IsUnit (symbT (((1 - t : ℝ) : ℂ) • k + ((t : ℝ) : ℂ) • l) κ)) :
    ∃ M, 0 < M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ,
      ‖Ring.inverse (symbT (((1 - t : ℝ) : ℂ) • k + ((t : ℝ) : ℂ) • l) κ)‖ ≤ M := by
  have hsymb (t : ℝ) (κ : ι → ℝ) : symbT (((1 - t : ℝ) : ℂ) • k + ((t : ℝ) : ℂ) • l) κ =
      ((1 - t : ℝ) : ℂ) • symbT k κ + ((t : ℝ) : ℂ) • symbT l κ := by
    rw [symbT_add (summable_norm_smul _ hk) (summable_norm_smul _ hl), symbT_smul, symbT_smul]
  set f : ℝ × (ι → ℝ) → Matrix n n ℂ :=
    fun p ↦ ((1 - p.1 : ℝ) : ℂ) • symbT k p.2 + ((p.1 : ℝ) : ℂ) • symbT l p.2 with hf
  have hfc : Continuous f := by
    have h0 := continuous_symbT hk
    have h1 := continuous_symbT hl
    rw [hf]
    fun_prop
  have hF : ContinuousOn (fun p ↦ Ring.inverse (f p)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    intro p hp
    obtain ⟨w, hw⟩ : IsUnit (f p) := by
      rw [hf]
      simp only
      rw [← hsymb]
      exact hu p.1 hp.1 p.2
    have hg : ContinuousAt Ring.inverse (f p) := by
      rw [← hw]
      exact NormedRing.inverse_continuousAt w
    exact (hg.comp hfc.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_brillouinZone).exists_bound_of_continuousOn
    (hF.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun t ht κ ↦ ?_⟩
  obtain ⟨κ', hκ', he⟩ := exists_mem_brillouinZone_symbT_eq (n := n) κ
  rw [he, hsymb]
  exact (hC (t, κ') ⟨ht, hκ'⟩).trans (le_max_left _ _)

theorem momentNorm_tconv_phaseJet_le_of_le (Θ : ι → ι → ℝ) (c : Fin 3) (hk : ExpMoments ε k)
    (hl : ExpMoments ε l) {m : ℕ} {N₁ N₂ : ℝ} (h1 : momentNorm ε (m + c) k ≤ N₁)
    (h2 : momentNorm ε (m + c) l ≤ N₂) :
    momentNorm ε m (tconv (phaseJet Θ c) k l) ≤ (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 * (N₁ * N₂) := by
  have hc : (c : ℕ) ≤ 2 := by have := c.isLt; omega
  have hM0 := sum_abs_Θ_nonneg Θ
  have hpow : (∑ a, ∑ b, |Θ a b|) ^ (c : ℕ) ≤ (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 :=
    (pow_le_pow_left₀ hM0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hc)
  have hN1 : 0 ≤ N₁ := (momentNorm_nonneg _ _ _).trans h1
  refine (momentNorm_tconv_phaseJet_le Θ c hk hl m).trans ?_
  exact mul_le_mul hpow (mul_le_mul h1 h2 (momentNorm_nonneg _ _ _) hN1)
    (mul_nonneg (momentNorm_nonneg _ _ _) (momentNorm_nonneg _ _ _)) (by positivity)

/-- **The moment norms of the inverse jet** are bounded by those of order at most `5` of the
kernels of the jet and of `b₀`. -/
theorem TJet.momentNorm_inv_le (Θ : ι → ι → ℝ) {J : TJet ι n} (hJ : J.HasExpMoments ε)
    (hb : ExpMoments ε J.invK₀) {N : ℝ} (hJN : ∀ a m, m ≤ 5 → momentNorm ε m (J.comp a) ≤ N)
    (hbN : ∀ m, m ≤ 5 → momentNorm ε m J.invK₀ ≤ N) (a : Fin 3) {m : ℕ} (hm : m ≤ 3) :
    momentNorm ε m ((J.inv Θ).comp a) ≤ N + 5 * ((1 + ∑ a, ∑ b, |Θ a b|) ^ 2) ^ 2 * N ^ 3 +
      4 * ((1 + ∑ a, ∑ b, |Θ a b|) ^ 2) ^ 4 * N ^ 5 := by
  set P := (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 with hP
  have hP0 : 0 ≤ P := by positivity
  have hN0 : 0 ≤ N := (momentNorm_nonneg _ _ _).trans (hbN 0 (by norm_num))
  have hb₁ := TJet.expMoments_invK₁ Θ hJ hb
  have hX₁ := TJet.expMoments_invX₁ Θ hJ hb
  have hX₂ := TJet.expMoments_invX₂ Θ hJ hb
  have hX₁N : ∀ j, j ≤ 4 → momentNorm ε j (J.invX₁ Θ) ≤ 2 * P * N ^ 2 := by
    intro j hj
    have e1 := momentNorm_tconv_phaseJet_le_of_le Θ 0 hJ.exp₁ hb (m := j)
      (hJN 1 _ (by simp only [Fin.val_zero]; omega)) (hbN _ (by simp only [Fin.val_zero]; omega))
    have e2 := momentNorm_tconv_phaseJet_le_of_le Θ 1 hJ.exp₀ hb (m := j)
      (hJN 0 _ (by simp only [Fin.val_one]; omega)) (hbN _ (by simp only [Fin.val_one]; omega))
    rw [phaseJet_zero] at e1
    rw [phaseJet_one] at e2
    rw [TJet.invX₁]
    refine (momentNorm_add_le ((hJ.exp₁.tconv_one hb) j)
      ((hJ.exp₀.tconv_phaseCoeff₁ Θ hb) j)).trans ?_
    linarith
  have hb₁N : ∀ j, j ≤ 4 → momentNorm ε j (J.invK₁ Θ) ≤ 2 * P ^ 2 * N ^ 3 := by
    intro j hj
    have e := momentNorm_tconv_phaseJet_le_of_le Θ 0 hb hX₁ (m := j)
      (hbN _ (by simp only [Fin.val_zero]; omega)) (hX₁N _ (by simp only [Fin.val_zero]; omega))
    rw [phaseJet_zero] at e
    rw [TJet.invK₁, momentNorm_neg]
    refine e.trans (le_of_eq ?_)
    ring
  have hX₂N : ∀ j, j ≤ 3 → momentNorm ε j (J.invX₂ Θ) ≤ 4 * P ^ 3 * N ^ 4 + 3 * P * N ^ 2 := by
    intro j hj
    have E1 := hJ.exp₁.tconv_one hb₁
    have E2 := hJ.exp₂.tconv_one hb
    have E3 := hJ.exp₀.tconv_phaseCoeff₁ Θ hb₁
    have E4 := hJ.exp₁.tconv_phaseCoeff₁ Θ hb
    have E5 := hJ.exp₀.tconv_phaseCoeff₂ Θ hb
    have f1 := momentNorm_tconv_phaseJet_le_of_le Θ 0 hJ.exp₁ hb₁ (m := j)
      (hJN 1 _ (by simp only [Fin.val_zero]; omega)) (hb₁N _ (by simp only [Fin.val_zero]; omega))
    have f2 := momentNorm_tconv_phaseJet_le_of_le Θ 0 hJ.exp₂ hb (m := j)
      (hJN 2 _ (by simp only [Fin.val_zero]; omega)) (hbN _ (by simp only [Fin.val_zero]; omega))
    have f3 := momentNorm_tconv_phaseJet_le_of_le Θ 1 hJ.exp₀ hb₁ (m := j)
      (hJN 0 _ (by simp only [Fin.val_one]; omega)) (hb₁N _ (by simp only [Fin.val_one]; omega))
    have f4 := momentNorm_tconv_phaseJet_le_of_le Θ 1 hJ.exp₁ hb (m := j)
      (hJN 1 _ (by simp only [Fin.val_one]; omega)) (hbN _ (by simp only [Fin.val_one]; omega))
    have f5 := momentNorm_tconv_phaseJet_le_of_le Θ 2 hJ.exp₀ hb (m := j)
      (hJN 0 _ (by simp only [Fin.val_two]; omega)) (hbN _ (by simp only [Fin.val_two]; omega))
    rw [phaseJet_zero] at f1 f2
    rw [phaseJet_one] at f3 f4
    rw [phaseJet_two] at f5
    rw [TJet.invX₂]
    have a1 := momentNorm_add_le ((((E1.add E2).add E3).add E4) j) (E5 j)
    have a2 := momentNorm_add_le (((E1.add E2).add E3) j) (E4 j)
    have a3 := momentNorm_add_le ((E1.add E2) j) (E3 j)
    have a4 := momentNorm_add_le (E1 j) (E2 j)
    linarith
  have hb₂N : momentNorm ε m (J.invK₂ Θ) ≤ 4 * P ^ 4 * N ^ 5 + 3 * P ^ 2 * N ^ 3 := by
    have e := momentNorm_tconv_phaseJet_le_of_le Θ 0 hb hX₂ (m := m)
      (hbN _ (by simp only [Fin.val_zero]; omega)) (hX₂N _ (by simp only [Fin.val_zero]; omega))
    rw [phaseJet_zero] at e
    rw [TJet.invK₂, momentNorm_neg]
    refine e.trans (le_of_eq ?_)
    ring
  have h3 : 0 ≤ P ^ 2 * N ^ 3 := mul_nonneg (pow_nonneg hP0 2) (pow_nonneg hN0 3)
  have h5 : 0 ≤ P ^ 4 * N ^ 5 := mul_nonneg (pow_nonneg hP0 4) (pow_nonneg hN0 5)
  fin_cases a
  · change momentNorm ε m J.invK₀ ≤ _
    linarith [hbN m (by omega)]
  · change momentNorm ε m (J.invK₁ Θ) ≤ _
    linarith [hb₁N m (by omega)]
  · change momentNorm ε m (J.invK₂ Θ) ≤ _
    linarith

variable [DecidableEq ι]

/-- **The magnetic inverse along a segment, uniformly**: for two families with jets of
exponential moments of rate `ε > 0` and the symbols of the zero-field kernels of the segment
`(1 - t) J₀ + t J₁` invertible for every `t ∈ [0, 1]`, there are `ε' > 0`, `s₀ > 0`, `N` and `C`,
independent of `t`, such that for `t ∈ [0, 1]`: the segment family `A_t = (1 - t) h₀ + t h₁` has
the jet `J_t` with remainder `B₀ + B₁`; the inverse jet `J_t⁻¹` has exponential moments, symbol
`starInv Θ (Jet.segment ...)` and moment norms at most `N`; and for `|s| ≤ s₀`, `A_t(s)` is a
unit of the weighted twisted algebra with `‖A_t(s)⁻¹‖ ≤ C` and
`‖A_t(s)⁻¹ - J_t⁻¹(s)‖ ≤ C |s|³`. -/
theorem HasTwistedJet.exists_inverse_segment (Θ : ι → ι → ℝ) (hε : 0 < ε)
    {h₀ h₁ : ℝ → (ι → ℤ) → Matrix n n ℂ} {J₀ J₁ : TJet ι n} {B₀ B₁ : ℝ}
    (hh₀ : HasTwistedJet ε h₀ J₀ B₀) (hh₁ : HasTwistedJet ε h₁ J₁ B₁)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ, IsUnit (symbT (TJet.segment J₀ J₁ t).k₀ κ)) :
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ε' ≤ ε ∧ ∃ s₀ > 0, ∃ N C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasTwistedJet ε' (fun s ↦ ((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s)
        (TJet.segment J₀ J₁ t) (B₀ + B₁) ∧
      ((TJet.segment J₀ J₁ t).inv Θ).HasExpMoments ε' ∧
      ((TJet.segment J₀ J₁ t).inv Θ).symb =
        MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t) ∧
      (∀ a m, m ≤ 3 → momentNorm ε' m ((TJet.segment J₀ J₁ t).comp a) ≤ N ∧
        momentNorm ε' m (((TJet.segment J₀ J₁ t).inv Θ).comp a) ≤ N) ∧
      ∀ s, |s| ≤ s₀ →
        IsUnit (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) ∧
        ‖Ring.inverse (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n)‖ ≤ C ∧
        ‖Ring.inverse (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s) :
            TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) -
          TwistedL1.ofKernel (((TJet.segment J₀ J₁ t).inv Θ).eval s)‖ ≤ C * |s| ^ 3 := by
  have hJ₀ := hh₀.hasExpMoments
  have hJ₁ := hh₁.hasExpMoments
  have hJt (t : ℝ) := hJ₀.segment hJ₁ t
  obtain ⟨M, hM, hMb⟩ :=
    exists_norm_inverse_symbT_segment_le hJ₀.exp₀.summable_norm hJ₁.exp₀.summable_norm hu
  -- a uniform tilt
  set K := momentNorm ε 1 J₀.k₀ + momentNorm ε 1 J₁.k₀ with hK
  have hK0 : 0 ≤ K := add_nonneg (momentNorm_nonneg _ _ _) (momentNorm_nonneg _ _ _)
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  set δ : ℝ := min (ε : ℝ) (1 / (4 * M) / (K + 1)) with hδdef
  have hδ : 0 < δ := lt_min hε' (by positivity)
  have hδε : δ ≤ ε := min_le_left _ _
  have hdom (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : ι → ℤ) :
      ‖(TJet.segment J₀ J₁ t).k₀ v‖ ≤ ‖J₀.k₀ v‖ + ‖J₁.k₀ v‖ := by
    change ‖((1 - t : ℝ) : ℂ) • J₀.k₀ v + ((t : ℝ) : ℂ) • J₁.k₀ v‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] <;>
      exact mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)
  have hg : Summable fun v ↦ SubmulWeight.expPoly ε 1 v * (‖J₀.k₀ v‖ + ‖J₁.k₀ v‖) :=
    ((hJ₀.exp₀ 1).summable.add (hJ₁.exp₀ 1).summable).congr fun v ↦ by ring
  have hgK : ∑' v, SubmulWeight.expPoly ε 1 v * (‖J₀.k₀ v‖ + ‖J₁.k₀ v‖) = K := by
    rw [hK, momentNorm, momentNorm, ← (hJ₀.exp₀ 1).summable.tsum_add (hJ₁.exp₀ 1).summable]
    exact tsum_congr fun v ↦ by ring
  have hpert (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∀ s : ι → ℝ, ‖s‖ ≤ δ →
      ∑' v, |Real.exp (dotInt s v) - 1| * ‖(TJet.segment J₀ J₁ t).k₀ v‖ ≤ 1 / (4 * M) := by
    intro s hs
    refine (tsum_abs_exp_dotInt_sub_one_mul_le hg (hdom t ht) hδε hs).trans ?_
    rw [hgK]
    have hη : 0 < 1 / (4 * M) := by positivity
    calc δ * K ≤ 1 / (4 * M) / (K + 1) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK0
      _ ≤ 1 / (4 * M) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
  have hdec (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : ι → ℤ) :
      ‖invKernelT (TJet.segment J₀ J₁ t).k₀ v‖ ≤ 2 * M * Real.exp (-δ * ∑ a, |(v a : ℝ)|) :=
    norm_invKernelT_le hM hδ ((hJt t).exp₀.summable_exp_mul hδε) (hu t ht) (hMb t ht)
      (hpert t ht) v
  -- the rate
  set ε₂ : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩ with hε₂
  set ε' : ℝ≥0 := min ε ε₂ with hε'def
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' ≤ ε₂ := min_le_right _ _
  have hε'0 : 0 < ε' := lt_min hε (NNReal.coe_pos.1 (half_pos hδ))
  have hb₂ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ExpMoments ε₂ (TJet.segment J₀ J₁ t).invK₀ :=
    expMoments_of_norm_le hδ (hdec t ht)
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ExpMoments ε' (TJet.segment J₀ J₁ t).invK₀ :=
    (hb₂ t ht).mono hε'2
  -- uniform moment bounds
  set S : ℕ → ℝ := fun m ↦ ∑' v : ι → ℤ,
    (1 + ∑ a, |(v a : ℝ)|) ^ m * Real.exp (-(δ / 2) * ∑ a, |(v a : ℝ)|) with hS
  have hS0 (m : ℕ) : 0 ≤ S m := tsum_nonneg fun v ↦
    mul_nonneg (pow_nonneg (one_add_sum_abs_nonneg v) _) (Real.exp_pos _).le
  have hJm (m : ℕ) : 0 ≤ ∑ a : Fin 3, (momentNorm ε m (J₀.comp a) + momentNorm ε m (J₁.comp a)) :=
    Finset.sum_nonneg fun a _ ↦ add_nonneg (momentNorm_nonneg _ _ _) (momentNorm_nonneg _ _ _)
  set N₅ := ∑ m ∈ Finset.range 6, (2 * M * S m +
    ∑ a : Fin 3, (momentNorm ε m (J₀.comp a) + momentNorm ε m (J₁.comp a))) with hN₅
  have hf (m : ℕ) : 0 ≤ 2 * M * S m +
      ∑ a : Fin 3, (momentNorm ε m (J₀.comp a) + momentNorm ε m (J₁.comp a)) :=
    add_nonneg (mul_nonneg (by positivity) (hS0 m)) (hJm m)
  have hle (m : ℕ) (hm : m ≤ 5) : 2 * M * S m +
      ∑ a : Fin 3, (momentNorm ε m (J₀.comp a) + momentNorm ε m (J₁.comp a)) ≤ N₅ :=
    Finset.single_le_sum (f := fun m ↦ 2 * M * S m +
      ∑ a : Fin 3, (momentNorm ε m (J₀.comp a) + momentNorm ε m (J₁.comp a)))
      (fun m _ ↦ hf m) (Finset.mem_range.2 (by omega))
  have hbN₅ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) (hm : m ≤ 5) :
      momentNorm ε' m (TJet.segment J₀ J₁ t).invK₀ ≤ N₅ := by
    refine (momentNorm_mono (hb₂ t ht m) hε'2 le_rfl).trans ?_
    refine (momentNorm_le_of_norm_le hδ (hdec t ht) m).trans ?_
    exact (le_add_of_nonneg_right (hJm m)).trans (hle m hm)
  have hJN₅ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : Fin 3) (m : ℕ) (hm : m ≤ 5) :
      momentNorm ε' m ((TJet.segment J₀ J₁ t).comp a) ≤ N₅ := by
    rw [TJet.segment_comp]
    refine (momentNorm_mono ((((hJ₀.comp a).smul _).add ((hJ₁.comp a).smul _)) m) hε'ε
      le_rfl).trans ?_
    refine (momentNorm_segment_le (hJ₀.comp a m) (hJ₁.comp a m) ht.1 ht.2).trans ?_
    refine le_trans ?_ (hle m hm)
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (hS0 m)))
    exact Finset.single_le_sum (f := fun a ↦ momentNorm ε m (J₀.comp a) +
      momentNorm ε m (J₁.comp a))
      (fun a _ ↦ add_nonneg (momentNorm_nonneg _ _ _) (momentNorm_nonneg _ _ _))
      (Finset.mem_univ a)
  set P := (1 + ∑ a, ∑ b, |Θ a b|) ^ 2 with hP
  set N' := N₅ + 5 * P ^ 2 * N₅ ^ 3 + 4 * P ^ 4 * N₅ ^ 5 with hN'
  have hN₅0 : 0 ≤ N₅ := Finset.sum_nonneg fun m _ ↦ hf m
  have hN₅N' : N₅ ≤ N' := by
    have h3 : 0 ≤ P ^ 2 * N₅ ^ 3 := mul_nonneg (by positivity) (pow_nonneg hN₅0 3)
    have h5 : 0 ≤ P ^ 4 * N₅ ^ 5 := mul_nonneg (by positivity) (pow_nonneg hN₅0 5)
    linarith
  have hN'0 : 0 ≤ N' := hN₅0.trans hN₅N'
  have hJN' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∀ a m, m ≤ 3 → momentNorm ε' m ((TJet.segment J₀ J₁ t).comp a) ≤ N' :=
    fun a m hm ↦ (hJN₅ t ht a m (by omega)).trans hN₅N'
  have hbN' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∀ a m, m ≤ 3 → momentNorm ε' m (((TJet.segment J₀ J₁ t).inv Θ).comp a) ≤ N' :=
    fun a m hm ↦ TJet.momentNorm_inv_le Θ ((hJt t).mono hε'ε) (hb t ht) (hJN₅ t ht)
      (hbN₅ t ht) a hm
  have hB0 : 0 ≤ B₀ + B₁ := add_nonneg hh₀.nonneg hh₁.nonneg
  have hL0 : 0 ≤ (B₀ + B₁ + 2 * N') * N' + 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N' ^ 2 :=
    add_nonneg (mul_nonneg (by linarith) hN'0) (by positivity)
  have hC2 : 0 ≤ 2 * N' * (3 * N' * (B₀ + B₁) + 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N' ^ 2) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) hB0) (by positivity))
  refine ⟨ε', hε'0, hε'ε,
    1 / (2 * ((B₀ + B₁ + 2 * N') * N' + 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N' ^ 2) + 2),
    div_pos one_pos (by linarith), N',
    2 * N' + 2 * N' * (3 * N' * (B₀ + B₁) + 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N' ^ 2),
    fun t ht ↦ ?_⟩
  have hht := (hh₀.segment hh₁ ht.1 ht.2).mono hε'ε
  have hJt' := (hJt t).mono hε'ε
  refine ⟨hht, hJt'.inv Θ (hb t ht), ?_, fun a m hm ↦ ⟨hJN' t ht a m hm, hbN' t ht a m hm⟩,
    fun s hs ↦ ?_⟩
  · rw [TJet.symb_inv Θ hJt' (hu t ht) (hb t ht), TJet.symb_segment hJ₀ hJ₁ t]
  · obtain ⟨h1, h2, h3⟩ := hht.inverse_of_momentNorm_le Θ (hu t ht) (hb t ht) (hJN' t ht)
      (hbN' t ht) hs
    refine ⟨h1, h2.trans (le_add_of_nonneg_right hC2), h3.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith))
      (pow_nonneg (abs_nonneg s) 3)

end Segment

/-! ### Continuity of Taylor coefficients -/

section Taylor

/-- **The Taylor coefficients of a family continuous in a parameter are continuous**: if
`f(t, σ) = c₀(t) + σ c₁(t) + σ² c₂(t) + O(|σ|³)` uniformly in `t ∈ S` and every `f(·, σ)`,
`|σ| ≤ σ₀`, is continuous on `S`, then so are `c₀`, `c₁` and `c₂` (uniform limits of the
difference quotients). -/
theorem continuousOn_taylorCoeff {α : Type*} [TopologicalSpace α] {S : Set α}
    {f : α → ℝ → ℂ} {c₀ c₁ c₂ : α → ℂ} {σ₀ K : ℝ} (hσ₀ : 0 < σ₀)
    (hf : ∀ σ, |σ| ≤ σ₀ → ContinuousOn (fun t ↦ f t σ) S)
    (hc : ∀ t ∈ S, ∀ σ, |σ| ≤ σ₀ →
      ‖f t σ - (c₀ t + (σ : ℂ) * c₁ t + (σ : ℂ) ^ 2 * c₂ t)‖ ≤ K * |σ| ^ 3) :
    ContinuousOn c₀ S ∧ ContinuousOn c₁ S ∧ ContinuousOn c₂ S := by
  have h0 (t : α) (ht : t ∈ S) : f t 0 = c₀ t := by
    have h := hc t ht 0 (by simp [hσ₀.le])
    simpa [sub_eq_zero] using h
  have hpm (t : α) (ht : t ∈ S) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ σ₀) :
      ‖f t σ - (c₀ t + (σ : ℂ) * c₁ t + (σ : ℂ) ^ 2 * c₂ t)‖ ≤ K * σ ^ 3 ∧
      ‖f t (-σ) - (c₀ t - (σ : ℂ) * c₁ t + (σ : ℂ) ^ 2 * c₂ t)‖ ≤ K * σ ^ 3 := by
    have h1 := hc t ht σ (by rw [abs_of_pos hσ]; exact hσ')
    have h2 := hc t ht (-σ) (by rw [abs_neg, abs_of_pos hσ]; exact hσ')
    rw [abs_of_pos hσ] at h1
    rw [abs_neg, abs_of_pos hσ] at h2
    refine ⟨h1, le_of_eq_of_le ?_ h2⟩
    congr 2
    push_cast
    ring
  have hev (P : ℝ → Prop) (hP : ∃ δ > 0, ∀ σ, 0 < σ → σ < δ → P σ) :
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), P σ := by
    obtain ⟨δ, hδ, h⟩ := hP
    filter_upwards [Ioo_mem_nhdsGT hδ] with σ hσ using h σ hσ.1 hσ.2
  have hcont (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ σ₀) :
      ContinuousOn (fun t ↦ f t σ) S ∧ ContinuousOn (fun t ↦ f t (-σ)) S ∧
        ContinuousOn (fun t ↦ f t 0) S :=
    ⟨hf σ (by rw [abs_of_pos hσ]; exact hσ'), hf (-σ) (by rw [abs_neg, abs_of_pos hσ]; exact hσ'),
      hf 0 (by simp [hσ₀.le])⟩
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ σ, 0 < σ → σ < δ →
      σ ≤ σ₀ ∧ K * σ ^ 2 < ε ∧ K * σ < ε := by
    refine ⟨min (min σ₀ 1) (ε / (|K| + 1)), by positivity, fun σ hσ hσδ ↦ ?_⟩
    have hσ₀' : σ ≤ σ₀ := hσδ.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hσ1 : σ ≤ 1 := hσδ.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hσε : σ * (|K| + 1) < ε := by
      have := hσδ.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    have hK := le_abs_self K
    have hK0 := abs_nonneg K
    have h1 : K * σ ≤ |K| * σ := mul_le_mul_of_nonneg_right hK hσ.le
    have h2 : |K| * σ ^ 2 ≤ |K| * σ := mul_le_mul_of_nonneg_left (by nlinarith) hK0
    have h3 : K * σ ^ 2 ≤ |K| * σ ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg σ)
    exact ⟨hσ₀', by nlinarith, by nlinarith⟩
  refine ⟨(hf 0 (by simp [hσ₀.le])).congr fun t ht ↦ (h0 t ht).symm, ?_, ?_⟩
  · have hu : TendstoUniformlyOn (fun σ t ↦ (f t σ - f t (-σ)) / (2 * σ)) c₁ (𝓝[>] 0) S := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδP⟩ := hsmall ε hε
      refine hev _ ⟨δ, hδ, fun σ hσ hσδ t ht ↦ ?_⟩
      obtain ⟨hσ₀', hK2, -⟩ := hδP σ hσ hσδ
      obtain ⟨h1, h2⟩ := hpm t ht σ hσ hσ₀'
      have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      have e : c₁ t - (f t σ - f t (-σ)) / (2 * σ) =
          -((f t σ - (c₀ t + (σ : ℂ) * c₁ t + (σ : ℂ) ^ 2 * c₂ t)) -
            (f t (-σ) - (c₀ t - (σ : ℂ) * c₁ t + (σ : ℂ) ^ 2 * c₂ t))) / (2 * σ) := by
        field_simp
        ring
      have h2σ : ‖(2 * (σ : ℂ))‖ = 2 * σ := by
        rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg hσ.le]
      rw [dist_eq_norm, e, norm_div, norm_neg, h2σ, div_lt_iff₀ (by positivity)]
      calc _ ≤ K * σ ^ 3 + K * σ ^ 3 := (norm_sub_le _ _).trans (add_le_add h1 h2)
        _ < ε * (2 * σ) := by nlinarith [mul_lt_mul_of_pos_left hK2 (by linarith : 0 < 2 * σ)]
    exact hu.continuousOn (hev _ ⟨σ₀, hσ₀, fun σ hσ hσ' ↦
      ((hcont σ hσ hσ'.le).1.sub (hcont σ hσ hσ'.le).2.1).div_const _⟩).frequently
  · have hu : TendstoUniformlyOn (fun σ t ↦ (f t σ + f t (-σ) - 2 * f t 0) / (2 * σ ^ 2)) c₂
        (𝓝[>] 0) S := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδP⟩ := hsmall ε hε
      refine hev _ ⟨δ, hδ, fun σ hσ hσδ t ht ↦ ?_⟩
      obtain ⟨hσ₀', -, hK1⟩ := hδP σ hσ hσδ
      obtain ⟨h1, h2⟩ := hpm t ht σ hσ hσ₀'
      have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      have e : c₂ t - (f t σ + f t (-σ) - 2 * f t 0) / (2 * σ ^ 2) =
          -((f t σ - (c₀ t + (σ : ℂ) * c₁ t + (σ : ℂ) ^ 2 * c₂ t)) +
            (f t (-σ) - (c₀ t - (σ : ℂ) * c₁ t + (σ : ℂ) ^ 2 * c₂ t))) / (2 * σ ^ 2) := by
        rw [h0 t ht]
        field_simp
        ring
      have h2σ : ‖(2 * (σ : ℂ) ^ 2)‖ = 2 * σ ^ 2 := by
        rw [norm_mul, Complex.norm_two, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ.le]
      rw [dist_eq_norm, e, norm_div, norm_neg, h2σ, div_lt_iff₀ (by positivity)]
      calc _ ≤ K * σ ^ 3 + K * σ ^ 3 := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ < ε * (2 * σ ^ 2) := by
            nlinarith [mul_lt_mul_of_pos_left hK1 (by positivity : 0 < 2 * σ ^ 2)]
    exact hu.continuousOn (hev _ ⟨σ₀, hσ₀, fun σ hσ hσ' ↦
      (((hcont σ hσ hσ'.le).1.add (hcont σ hσ hσ'.le).2.1).sub
        ((hcont σ hσ hσ'.le).2.2.const_smul (2 : ℂ))).div_const _⟩).frequently

end Taylor

/-! ### The Jacobi integral -/

section Jacobi

namespace TwistedL1

variable {G : Type*} [AddCommGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {ω : SubmulWeight G} {θ : G →+ G →+ ℝ}

theorem continuous_kernel_apply (v : G) : Continuous fun x : TwistedL1 ω θ n ↦ x.kernel v :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← Pi.sub_apply, ← kernel_sub]
    exact (x - y).norm_kernel_le v).continuous

theorem norm_trace_kernel_le (x : TwistedL1 ω θ n) (v : G) :
    ‖(x.kernel v).trace‖ ≤ Fintype.card n * ‖x‖ :=
  (norm_trace_le _).trans (mul_le_mul_of_nonneg_left (x.norm_kernel_le v) (Nat.cast_nonneg _))

end TwistedL1

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ≥0}

/-- **The trace per cell of the symbol of a summable kernel is the trace at the origin**:
`Tr_□ (symbT k) = tr k(0)`. -/
theorem traceCell_symbT {k : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖) :
    MagneticSymbol.traceCell (symbT k) = (k 0).trace := by
  have h := integral_exp_smul_symbT hk 0
  have e (κ : ι → ℝ) : exp (-(dotInt κ 0 : ℂ) * I) • symbT k κ = symbT k κ := by
    simp [dotInt]
  simp only [e, neg_zero] at h
  unfold MagneticSymbol.traceCell
  rw [MagneticSymbol.integral_trace ((continuous_symbT hk).continuousOn.integrableOn_compact
    (μ := volume) isCompact_brillouinZone), h, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ two_pi_pow_ne_zero, one_mul]

theorem TJet.norm_ofKernel_eval_le {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {J : TJet ι n}
    (hJ : J.HasExpMoments ε) {N : ℝ} (hN : ∀ a, momentNorm ε 0 (J.comp a) ≤ N) {s : ℝ}
    (hs : |s| ≤ 1) :
    ‖(TwistedL1.ofKernel (J.eval s) : TwistedL1 (SubmulWeight.expL1 ε) θ n)‖ ≤ 3 * N := by
  have hterm (a : Fin 3) : ‖(s : ℂ) ^ (a : ℕ) • (TwistedL1.ofKernel (J.comp a) :
      TwistedL1 (SubmulWeight.expL1 ε) θ n)‖ ≤ N := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_ofKernel_eq (hJ.comp a).wSummable]
    exact (mul_le_of_le_one_left (momentNorm_nonneg _ _ _)
      (pow_le_one₀ (abs_nonneg s) hs)).trans (hN a)
  rw [TJet.ofKernel_eval hJ s, Fin.sum_univ_three]
  have h01 := norm_add_le ((s : ℂ) ^ ((0 : Fin 3) : ℕ) • (TwistedL1.ofKernel (J.comp 0) :
      TwistedL1 (SubmulWeight.expL1 ε) θ n))
    ((s : ℂ) ^ ((1 : Fin 3) : ℕ) • TwistedL1.ofKernel (J.comp 1))
  refine (norm_add_le _ _).trans ?_
  linarith [hterm 0, hterm 1, hterm 2]

/-- The difference of two families with jets has the difference of the jets as jet. -/
theorem HasTwistedJet.sub {h₀ h₁ : ℝ → (ι → ℤ) → Matrix n n ℂ} {J₀ J₁ : TJet ι n}
    {B₀ B₁ : ℝ} (hh₀ : HasTwistedJet ε h₀ J₀ B₀) (hh₁ : HasTwistedJet ε h₁ J₁ B₁) :
    HasTwistedJet ε (fun s ↦ h₁ s - h₀ s) (J₁ - J₀) (B₀ + B₁) where
  hasExpMoments := hh₁.hasExpMoments.sub hh₀.hasExpMoments
  wSummable s hs := (hh₁.wSummable s hs).sub (hh₀.wSummable s hs)
  norm_sub_le s hs := by
    have e : h₁ s - h₀ s - (J₁ - J₀).eval s = (h₁ s - J₁.eval s) + -(h₀ s - J₀.eval s) := by
      rw [TJet.eval_sub]
      abel
    have w₀ := wSummable_expPoly_zero_iff.2
      ((hh₀.wSummable s hs).sub (hh₀.hasExpMoments.eval s).wSummable)
    have w₁ := wSummable_expPoly_zero_iff.2
      ((hh₁.wSummable s hs).sub (hh₁.hasExpMoments.eval s).wSummable)
    change momentNorm ε 0 (h₁ s - h₀ s - (J₁ - J₀).eval s) ≤ _
    rw [e]
    refine (momentNorm_add_le w₁ w₀.neg).trans ?_
    rw [momentNorm_neg]
    linarith [hh₀.norm_sub_le s hs, hh₁.norm_sub_le s hs]

variable [DecidableEq ι]

/-- With `H = 0`, the regulator transgression is the integral along the segment itself. -/
theorem _root_.MagneticSymbol.regulatorTransgression_zero (θ : ι → ι → ℝ)
    (W₀ W₁ : MagneticSymbol.Jet ι (Matrix n n ℂ)) :
    MagneticSymbol.regulatorTransgression θ 0 W₀ W₁ = ∫ t in (0 : ℝ)..1,
      MagneticSymbol.traceCell (MagneticSymbol.star θ
        (MagneticSymbol.starInv θ (MagneticSymbol.Jet.segment W₀ W₁ t)) (W₁ - W₀)).c₂ := by
  have e (t : ℝ) : (0 : MagneticSymbol.Jet ι (Matrix n n ℂ)) + MagneticSymbol.Jet.segment W₀ W₁ t =
      MagneticSymbol.Jet.segment W₀ W₁ t :=
    MagneticSymbol.Jet.ext (funext fun κ ↦ by simp) (funext fun κ ↦ by simp)
      (funext fun κ ↦ by simp)
  simp only [MagneticSymbol.regulatorTransgression, e]

/-- **The coarse determinant transgression is the regulator transgression** from the part of
degree zero of a jet to the jet. -/
theorem _root_.MagneticSymbol.regulatorTransgression_degreeZeroPart (θ : ι → ι → ℝ)
    (B : MagneticSymbol.Jet ι (Matrix n n ℂ)) :
    MagneticSymbol.regulatorTransgression θ 0 B.degreeZeroPart B =
      MagneticSymbol.coarseLogDetTransgression θ B := by
  have e1 (t : ℝ) : (0 : MagneticSymbol.Jet ι (Matrix n n ℂ)) +
      MagneticSymbol.Jet.segment B.degreeZeroPart B t =
      B.degreeZeroPart + ((t : ℝ) : ℂ) • B.positiveDegreePart := by
    refine MagneticSymbol.Jet.ext (funext fun κ ↦ ?_) (funext fun κ ↦ ?_) (funext fun κ ↦ ?_) <;>
      simp only [MagneticSymbol.Jet.segment, MagneticSymbol.Jet.degreeZeroPart,
        MagneticSymbol.Jet.positiveDegreePart, MagneticSymbol.Jet.add_c₀,
        MagneticSymbol.Jet.add_c₁, MagneticSymbol.Jet.add_c₂, MagneticSymbol.Jet.smul_c₀,
        MagneticSymbol.Jet.smul_c₁, MagneticSymbol.Jet.smul_c₂, smul_zero, zero_add, add_zero]
    rw [← add_smul]
    simp
  have e2 : B - B.degreeZeroPart = B.positiveDegreePart :=
    MagneticSymbol.Jet.ext (funext fun κ ↦ by simp [MagneticSymbol.Jet.degreeZeroPart,
      MagneticSymbol.Jet.positiveDegreePart]) (funext fun κ ↦ by
      simp [MagneticSymbol.Jet.degreeZeroPart, MagneticSymbol.Jet.positiveDegreePart])
      (funext fun κ ↦ by
      simp [MagneticSymbol.Jet.degreeZeroPart, MagneticSymbol.Jet.positiveDegreePart])
  simp only [MagneticSymbol.regulatorTransgression, MagneticSymbol.coarseLogDetTransgression, e1,
    e2]

end Jacobi

/-! ### The second-order expansion of the Jacobi integral -/

section JacobiExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {ε : ℝ≥0}

/-- **The second-order expansion of the Jacobi integral**: for two families with jets of
exponential moments of rate `ε > 0`, `A_t = (1 - t) h₀ + t h₁` with the symbols of the
zero-field kernels of the segment of jets invertible for `t ∈ [0, 1]`, the Jacobi integral
`Λ(s) = ∫₀¹ tr (A_t(s)⁻¹ ⋆_s (h₁(s) - h₀(s)))(0) dt` in the weighted twisted algebra of phase
`s θ`, `θ = intPhase Θ`, satisfies
`Λ(s) = ∑_{j ≤ 2} s^j ∫₀¹ Tr_□ (starInv Θ (J_t) ⋆ (J₁ - J₀))_j dt + O(|s|³)`, `J_t` the segment
of the symbol jets; the coefficient of `s²` is the regulator transgression
`MagneticSymbol.regulatorTransgression Θ 0 (symb J₀) (symb J₁)`. -/
theorem HasTwistedJet.exists_jacobi_expansion (Θ : ι → ι → ℝ) (hε : 0 < ε)
    {h₀ h₁ : ℝ → (ι → ℤ) → Matrix n n ℂ} {J₀ J₁ : TJet ι n} {B₀ B₁ : ℝ}
    (hh₀ : HasTwistedJet ε h₀ J₀ B₀) (hh₁ : HasTwistedJet ε h₁ J₁ B₁)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ, IsUnit (symbT (TJet.segment J₀ J₁ t).k₀ κ)) :
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ε' ≤ ε ∧ ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n)) ∧
      ‖(∫ t in (0 : ℝ)..1, ((Ring.inverse
          (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s) :
            TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) *
          TwistedL1.ofKernel (h₁ s - h₀ s)).kernel 0).trace) -
        ((∫ t in (0 : ℝ)..1, MagneticSymbol.traceCell (MagneticSymbol.star Θ
            (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
            (J₁.symb - J₀.symb)).c₀) +
          (s : ℂ) * (∫ t in (0 : ℝ)..1, MagneticSymbol.traceCell (MagneticSymbol.star Θ
            (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
            (J₁.symb - J₀.symb)).c₁) +
          (s : ℂ) ^ 2 * MagneticSymbol.regulatorTransgression Θ 0 J₀.symb J₁.symb)‖ ≤
        C * |s| ^ 3 := by
  obtain ⟨ε', hε'0, hε'ε, s₀, hs₀, N, C, H⟩ :=
    HasTwistedJet.exists_inverse_segment Θ hε hh₀ hh₁ hu
  have hD := (hh₀.sub hh₁).mono hε'ε
  have hDJ := hD.hasExpMoments
  set ND := ∑ a : Fin 3, ∑ m ∈ Finset.range 4, momentNorm ε' m ((J₁ - J₀).comp a) with hND
  have hDN : ∀ a m, m ≤ 3 → momentNorm ε' m ((J₁ - J₀).comp a) ≤ ND := fun a m hm ↦
    (Finset.single_le_sum (f := fun m ↦ momentNorm ε' m ((J₁ - J₀).comp a))
      (fun m _ ↦ momentNorm_nonneg _ _ _) (Finset.mem_range.2 (by omega))).trans
      (Finset.single_le_sum
        (f := fun a ↦ ∑ m ∈ Finset.range 4, momentNorm ε' m ((J₁ - J₀).comp a))
        (fun a _ ↦ Finset.sum_nonneg fun m _ ↦ momentNorm_nonneg _ _ _) (Finset.mem_univ a))
  have hND0 : 0 ≤ ND :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun m _ ↦ momentNorm_nonneg _ _ _
  have hN0 : 0 ≤ N := (momentNorm_nonneg _ _ _).trans
    ((H 0 ⟨le_rfl, zero_le_one⟩).2.2.2.1 0 0 (Nat.zero_le _)).1
  set N' := N + ND with hN'
  have hN'0 : 0 ≤ N' := add_nonneg hN0 hND0
  have hB0 : 0 ≤ B₀ + B₁ := hD.nonneg
  set Mc := 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 with hMc
  set K₁ := C * (B₀ + B₁ + 3 * N') + 3 * N' * (B₀ + B₁) + Mc * N' ^ 2 with hK₁
  set σ₁ := min s₀ 1 with hσ₁
  have hσ₁0 : 0 < σ₁ := lt_min hs₀ one_pos
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℂ, ∀ t σ, f t σ = ((Ring.inverse
      (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ σ + ((t : ℝ) : ℂ) • h₁ σ) :
        TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n) *
      TwistedL1.ofKernel (h₁ σ - h₀ σ)).kernel 0).trace := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ → ℂ, ∀ t, c t = MagneticSymbol.traceCell (MagneticSymbol.star Θ
      (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
      (J₁.symb - J₀.symb)).c₀ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ → ℂ, ∀ t, c t = MagneticSymbol.traceCell (MagneticSymbol.star Θ
      (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
      (J₁.symb - J₀.symb)).c₁ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ → ℂ, ∀ t, c t = MagneticSymbol.traceCell (MagneticSymbol.star Θ
      (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
      (J₁.symb - J₀.symb)).c₂ := ⟨_, fun _ ↦ rfl⟩
  -- the pointwise expansion, uniform in `t`
  have hest : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ σ, |σ| ≤ σ₁ →
      ‖f t σ - (c₀ t + (σ : ℂ) * c₁ t + (σ : ℂ) ^ 2 * c₂ t)‖ ≤
        (Fintype.card n * K₁) * |σ| ^ 3 := by
    intro t ht σ hσ
    have hσs : |σ| ≤ s₀ := hσ.trans (min_le_left _ _)
    have hσ1 : |σ| ≤ 1 := hσ.trans (min_le_right _ _)
    obtain ⟨-, hJi, hsymb, hNb, Hs⟩ := H t ht
    obtain ⟨-, -, hdiff⟩ := Hs σ hσs
    set Y := ((TJet.segment J₀ J₁ t).inv Θ).mul Θ (J₁ - J₀) with hYdef
    have hY : Y.HasExpMoments ε' := hJi.mul Θ hDJ
    have hYs : Y.symb = MagneticSymbol.star Θ (MagneticSymbol.starInv Θ
        (MagneticSymbol.Jet.segment J₀.symb J₁.symb t)) (J₁.symb - J₀.symb) := by
      rw [hYdef, TJet.symb_mul Θ hJi hDJ, hsymb,
        TJet.symb_sub hh₁.hasExpMoments hh₀.hasExpMoments]
    have hc : c₀ t + (σ : ℂ) * c₁ t + (σ : ℂ) ^ 2 * c₂ t =
        ((TwistedL1.ofKernel (Y.eval σ) :
          TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n).kernel 0).trace := by
      rw [TwistedL1.kernel_ofKernel (hY.eval σ).wSummable, hc₀, hc₁, hc₂, ← hYs]
      simp only [TJet.eval, Pi.add_apply, Pi.smul_apply, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul]
      rw [← traceCell_symbT hY.exp₀.summable_norm, ← traceCell_symbT hY.exp₁.summable_norm,
        ← traceCell_symbT hY.exp₂.summable_norm]
      rfl
    obtain ⟨b, hb⟩ : ∃ b : TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n,
        b = Ring.inverse (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ σ + ((t : ℝ) : ℂ) • h₁ σ)) :=
      ⟨_, rfl⟩
    obtain ⟨Jb, hJb⟩ : ∃ Jb : TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n,
        Jb = TwistedL1.ofKernel (((TJet.segment J₀ J₁ t).inv Θ).eval σ) := ⟨_, rfl⟩
    obtain ⟨Dσ, hDσ⟩ : ∃ Dσ : TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n,
        Dσ = TwistedL1.ofKernel (h₁ σ - h₀ σ) := ⟨_, rfl⟩
    obtain ⟨DJ, hDJσ⟩ : ∃ DJ : TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n,
        DJ = TwistedL1.ofKernel ((J₁ - J₀).eval σ) := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n,
        P = TwistedL1.ofKernel (Y.eval σ) := ⟨_, rfl⟩
    have hJbn : ‖Jb‖ ≤ 3 * N' := by
      rw [hJb]
      exact TJet.norm_ofKernel_eval_le hJi
        (fun a ↦ (hNb a 0 (Nat.zero_le _)).2.trans (le_add_of_nonneg_right hND0)) hσ1
    have hDJn : ‖DJ‖ ≤ 3 * N' := by
      rw [hDJσ]
      exact TJet.norm_ofKernel_eval_le hDJ
        (fun a ↦ (hDN a 0 (Nat.zero_le _)).trans (le_add_of_nonneg_left hN0)) hσ1
    have hDD : ‖Dσ - DJ‖ ≤ (B₀ + B₁) * |σ| ^ 3 := by
      rw [hDσ, hDJσ]
      exact hD.norm_ofKernel_sub_le hσ1
    have hs3 := pow_nonneg (abs_nonneg σ) 3
    have hs31 : |σ| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg σ) hσ1
    have hDn : ‖Dσ‖ ≤ B₀ + B₁ + 3 * N' := by
      calc ‖Dσ‖ = ‖(Dσ - DJ) + DJ‖ := by rw [sub_add_cancel]
        _ ≤ (B₀ + B₁) * |σ| ^ 3 + 3 * N' := (norm_add_le _ _).trans (add_le_add hDD hDJn)
        _ ≤ B₀ + B₁ + 3 * N' := by nlinarith
    have hprod : ‖Jb * DJ - P‖ ≤ Mc * N' ^ 2 * |σ| ^ 3 := by
      rw [hJb, hDJσ, hP]
      exact TJet.norm_mul_sub_le Θ hJi hDJ
        (fun a m hm ↦ (hNb a m hm).2.trans (le_add_of_nonneg_right hND0))
        (fun a m hm ↦ (hDN a m hm).trans (le_add_of_nonneg_left hN0)) hσ1
    have hbJ : ‖b - Jb‖ ≤ C * |σ| ^ 3 := by
      rw [hb, hJb]
      exact hdiff
    have hmain : ‖b * Dσ - P‖ ≤ K₁ * |σ| ^ 3 := by
      have e : b * Dσ - P = (b - Jb) * Dσ + Jb * (Dσ - DJ) + (Jb * DJ - P) := by noncomm_ring
      rw [e]
      calc _ ≤ ‖(b - Jb) * Dσ‖ + ‖Jb * (Dσ - DJ)‖ + ‖Jb * DJ - P‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖b - Jb‖ * ‖Dσ‖ + ‖Jb‖ * ‖Dσ - DJ‖ + Mc * N' ^ 2 * |σ| ^ 3 :=
            add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) hprod
        _ ≤ C * |σ| ^ 3 * (B₀ + B₁ + 3 * N') + 3 * N' * ((B₀ + B₁) * |σ| ^ 3) +
            Mc * N' ^ 2 * |σ| ^ 3 := by
            refine add_le_add (add_le_add ?_ ?_) le_rfl
            · exact mul_le_mul hbJ hDn (norm_nonneg _) ((norm_nonneg _).trans hbJ)
            · exact mul_le_mul hJbn hDD (norm_nonneg _) (by linarith)
        _ = K₁ * |σ| ^ 3 := by rw [hK₁]; ring
    rw [hf t σ, hc, ← hb, ← hDσ, ← hP, ← Matrix.trace_sub, ← Pi.sub_apply,
      ← TwistedL1.kernel_sub]
    calc _ ≤ Fintype.card n * ‖b * Dσ - P‖ := TwistedL1.norm_trace_kernel_le _ 0
      _ ≤ Fintype.card n * (K₁ * |σ| ^ 3) := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)
      _ = _ := by ring
  -- continuity in `t`
  have hcont : ∀ σ, |σ| ≤ σ₁ → ContinuousOn (fun t ↦ f t σ) (Set.Icc 0 1) := by
    intro σ hσ
    have hσs : |σ| ≤ s₀ := hσ.trans (min_le_left _ _)
    have hσ1 : |σ| ≤ 1 := hσ.trans (min_le_right _ _)
    have hw₀ := (hh₀.mono hε'ε).wSummable σ hσ1
    have hw₁ := (hh₁.mono hε'ε).wSummable σ hσ1
    obtain ⟨x₀, hx₀⟩ : ∃ x : TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n,
        x = TwistedL1.ofKernel (h₀ σ) := ⟨_, rfl⟩
    obtain ⟨x₁, hx₁⟩ : ∃ x : TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n,
        x = TwistedL1.ofKernel (h₁ σ) := ⟨_, rfl⟩
    obtain ⟨Dσ, hDσ⟩ : ∃ Dσ : TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n,
        Dσ = TwistedL1.ofKernel (h₁ σ - h₀ σ) := ⟨_, rfl⟩
    have hx (t : ℝ) : (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ σ + ((t : ℝ) : ℂ) • h₁ σ) :
        TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n) =
        ((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁ := by
      rw [TwistedL1.ofKernel_add (hw₀.smul _) (hw₁.smul _), TwistedL1.ofKernel_smul _ hw₀,
        TwistedL1.ofKernel_smul _ hw₁, hx₀, hx₁]
    have e : (fun t ↦ f t σ) = fun t ↦
        ((Ring.inverse (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁) * Dσ).kernel 0).trace := by
      funext t
      rw [hf t σ, hx t, hDσ]
    rw [e]
    intro t ht
    obtain ⟨w, hw⟩ := ((H t ht).2.2.2.2 σ hσs).1
    have hg : ContinuousAt Ring.inverse (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁) := by
      rw [← hx t, ← hw]
      exact NormedRing.inverse_continuousAt w
    have hlin : Continuous fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁ := by
      fun_prop
    have hk : Continuous fun y : TwistedL1 (SubmulWeight.expL1 ε') (σ • intPhase Θ) n ↦
        ((y * Dσ).kernel 0).trace :=
      ((TwistedL1.continuous_kernel_apply 0).comp (continuous_mul_const Dσ)).matrix_trace
    exact (hk.continuousAt.comp (hg.comp_of_eq hlin.continuousAt rfl)).continuousWithinAt
  obtain ⟨hc₀c, hc₁c, hc₂c⟩ := continuousOn_taylorCoeff hσ₁0 hcont hest
  refine ⟨ε', hε'0, hε'ε, σ₁, hσ₁0, Fintype.card n * K₁, fun s hs ↦
    ⟨fun t ht ↦ ((H t ht).2.2.2.2 s (hs.trans (min_le_left _ _))).1, ?_⟩⟩
  rw [MagneticSymbol.regulatorTransgression_zero]
  simp only [← hc₀, ← hc₁, ← hc₂, ← hf]
  have hU : Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := (Set.uIcc_of_le zero_le_one).subset
  have hfi : IntervalIntegrable (fun t ↦ f t s) volume 0 1 :=
    ((hcont s hs).mono hU).intervalIntegrable
  have h0i : IntervalIntegrable c₀ volume 0 1 := (hc₀c.mono hU).intervalIntegrable
  have h1i : IntervalIntegrable c₁ volume 0 1 := (hc₁c.mono hU).intervalIntegrable
  have h2i : IntervalIntegrable c₂ volume 0 1 := (hc₂c.mono hU).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h0i (h1i.const_mul _),
    ← intervalIntegral.integral_add (h0i.add (h1i.const_mul _)) (h2i.const_mul _),
    ← intervalIntegral.integral_sub hfi ((h0i.add (h1i.const_mul _)).add (h2i.const_mul _))]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖f t s - (c₀ t + (s : ℂ) * c₁ t + (s : ℂ) ^ 2 * c₂ t)‖ ≤
        (Fintype.card n * K₁) * |s| ^ 3 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hest t ⟨ht.1.le, ht.2⟩ s hs
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans (le_of_eq ?_)
  simp

end JacobiExpansion

/-! ### Exponential families -/

section ExpFamily

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ≥0}

/-- The jet of summable kernels of a kernel jet with finite supports. -/
def TJet.ofKJet (J : KJet ι n) : TJet ι n :=
  ⟨⇑J.k₀, ⇑J.k₁, ⇑J.k₂⟩

omit [Fintype ι] [Fintype n] [DecidableEq n] in
theorem TJet.eval_ofKJet (J : KJet ι n) (s : ℝ) : (TJet.ofKJet J).eval s = ⇑(J.eval s) := by
  rw [KJet.eval_eq]
  simp [TJet.eval, TJet.ofKJet]

theorem TJet.hasExpMoments_ofKJet (J : KJet ι n) : (TJet.ofKJet J).HasExpMoments ε :=
  ⟨expMoments_finsupp _, expMoments_finsupp _, expMoments_finsupp _⟩

omit [Fintype n] [DecidableEq n] in
theorem TJet.symb_ofKJet (J : KJet ι n) : (TJet.ofKJet J).symb = KJet.symb J :=
  MagneticSymbol.Jet.ext (symbT_finsupp J.k₀) (symbT_finsupp J.k₁) (symbT_finsupp J.k₂)

theorem momentNorm_finsupp_le {f : (ι → ℤ) →₀ Matrix n n ℂ} {r : ℕ}
    (hf : ∀ v ∈ f.support, rad v ≤ r) : momentNorm ε 0 ⇑f ≤ Real.exp (ε * r) * l1 f := by
  have h := norm_ofFinsupp_le_of_rad (θ := 0) ε hf
  rwa [TwistedL1.norm_def, TwistedL1.kernel_ofFinsupp, ← momentNorm_zero_eq] at h

/-- **Exponential families have jets of summable kernels**, of every rate: the finitely
supported setting of `IsExpFamily.exists_twistedInverse` is the case `HasTwistedJet` of a kernel
jet with finite supports. -/
theorem IsExpFamily.exists_hasTwistedJet {h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ}
    (hh : IsExpFamily h) (ε : ℝ≥0) :
    ∃ (J : KJet ι n) (B : ℝ), HasTwistedJet ε (fun s ↦ ⇑(h s)) (TJet.ofKJet J) B ∧
      ∀ κ, symb J.k₀ κ = symb (h 0) κ := by
  obtain ⟨J, r, -, B, -, hJr, hhr, -, hJ, h0, -⟩ := hh.exists_jet
  refine ⟨J, Real.exp (ε * r) * B,
    ⟨TJet.hasExpMoments_ofKJet J, fun s _ ↦ wSummable_finsupp _, fun s hs ↦ ?_⟩, h0⟩
  have e : ⇑(h s) - (TJet.ofKJet J).eval s = ⇑(h s - J.eval s) := by
    rw [TJet.eval_ofKJet, Finsupp.coe_sub]
  change momentNorm ε 0 (⇑(h s) - (TJet.ofKJet J).eval s) ≤ _
  rw [e, mul_assoc]
  exact (momentNorm_finsupp_le (rad_le_of_mem_support_sub_eval hJr (hhr s) s)).trans
    (mul_le_mul_of_nonneg_left (hJ s hs) (Real.exp_pos _).le)

end ExpFamily

/-! ### Sums and products of families with jets -/

section SumProduct

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ≥0}
  {h g : ℝ → (ι → ℤ) → Matrix n n ℂ} {J K : TJet ι n} {Bh Bg : ℝ}

/-- The sum of two families with jets has the sum of the jets as jet. -/
theorem HasTwistedJet.add (hh : HasTwistedJet ε h J Bh) (hg : HasTwistedJet ε g K Bg) :
    HasTwistedJet ε (fun s ↦ h s + g s) (J + K) (Bh + Bg) where
  hasExpMoments := hh.hasExpMoments.add hg.hasExpMoments
  wSummable s hs := (hh.wSummable s hs).add (hg.wSummable s hs)
  norm_sub_le s hs := by
    have e : h s + g s - (J + K).eval s = (h s - J.eval s) + (g s - K.eval s) := by
      simp only [TJet.eval, TJet.add_k₀, TJet.add_k₁, TJet.add_k₂]
      module
    have w₀ := wSummable_expPoly_zero_iff.2
      ((hh.wSummable s hs).sub (hh.hasExpMoments.eval s).wSummable)
    have w₁ := wSummable_expPoly_zero_iff.2
      ((hg.wSummable s hs).sub (hg.hasExpMoments.eval s).wSummable)
    change momentNorm ε 0 (h s + g s - (J + K).eval s) ≤ _
    rw [e]
    refine (momentNorm_add_le w₀ w₁).trans ?_
    linarith [hh.norm_sub_le s hs, hg.norm_sub_le s hs]

/-- **The product of two families with jets has the product of the jets as jet**: the twisted
convolution `h(s) ⋆_s g(s)` of phase `s θ`, `θ = intPhase Θ`, has the jet `J ⋆ K`, whose symbol
is `MagneticSymbol.star Θ` of the symbols (`TJet.symb_mul`). -/
theorem HasTwistedJet.mul (Θ : ι → ι → ℝ) (hh : HasTwistedJet ε h J Bh)
    (hg : HasTwistedJet ε g K Bg) :
    ∃ B, HasTwistedJet ε (fun s ↦ tconv (phase (s • intPhase Θ)) (h s) (g s)) (J.mul Θ K) B := by
  have hJ := hh.hasExpMoments
  have hK := hg.hasExpMoments
  set N := ∑ a : Fin 3, ∑ m ∈ Finset.range 4,
    (momentNorm ε m (J.comp a) + momentNorm ε m (K.comp a)) with hN
  have hf (a : Fin 3) (m : ℕ) : 0 ≤ momentNorm ε m (J.comp a) + momentNorm ε m (K.comp a) :=
    add_nonneg (momentNorm_nonneg _ _ _) (momentNorm_nonneg _ _ _)
  have hterm (a : Fin 3) (m : ℕ) (hm : m ≤ 3) :
      momentNorm ε m (J.comp a) + momentNorm ε m (K.comp a) ≤ N :=
    (Finset.single_le_sum (f := fun m ↦ momentNorm ε m (J.comp a) + momentNorm ε m (K.comp a))
      (fun m _ ↦ hf a m) (Finset.mem_range.2 (by omega))).trans
      (Finset.single_le_sum (f := fun a ↦ ∑ m ∈ Finset.range 4,
        (momentNorm ε m (J.comp a) + momentNorm ε m (K.comp a)))
        (fun a _ ↦ Finset.sum_nonneg fun m _ ↦ hf a m) (Finset.mem_univ a))
  have hJN : ∀ a m, m ≤ 3 → momentNorm ε m (J.comp a) ≤ N := fun a m hm ↦
    (le_add_of_nonneg_right (momentNorm_nonneg _ _ _)).trans (hterm a m hm)
  have hKN : ∀ a m, m ≤ 3 → momentNorm ε m (K.comp a) ≤ N := fun a m hm ↦
    (le_add_of_nonneg_left (momentNorm_nonneg _ _ _)).trans (hterm a m hm)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun m _ ↦ hf a m
  have hBh := hh.nonneg
  have hBg := hg.nonneg
  have hprod (s : ℝ) (hs : |s| ≤ 1) :
      (TwistedL1.ofKernel (tconv (phase (s • intPhase Θ)) (h s) (g s)) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) =
      TwistedL1.ofKernel (h s) * TwistedL1.ofKernel (g s) := by
    have hw := (TwistedL1.ofKernel (h s) * TwistedL1.ofKernel (g s) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n).wSummable
    rw [TwistedL1.kernel_mul, TwistedL1.kernel_ofKernel (hh.wSummable s hs),
      TwistedL1.kernel_ofKernel (hg.wSummable s hs)] at hw
    refine TwistedL1.ext ?_
    rw [TwistedL1.kernel_ofKernel hw, TwistedL1.kernel_mul,
      TwistedL1.kernel_ofKernel (hh.wSummable s hs), TwistedL1.kernel_ofKernel (hg.wSummable s hs)]
  refine ⟨Bh * (Bg + 3 * N) + 3 * N * Bg + 63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2,
    hJ.mul Θ hK, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hw := (TwistedL1.ofKernel (h s) * TwistedL1.ofKernel (g s) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n).wSummable
    rwa [TwistedL1.kernel_mul, TwistedL1.kernel_ofKernel (hh.wSummable s hs),
      TwistedL1.kernel_ofKernel (hg.wSummable s hs)] at hw
  · have hw := (TwistedL1.ofKernel (h s) * TwistedL1.ofKernel (g s) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n).wSummable
    rw [TwistedL1.kernel_mul, TwistedL1.kernel_ofKernel (hh.wSummable s hs),
      TwistedL1.kernel_ofKernel (hg.wSummable s hs)] at hw
    have hE := ((hJ.mul Θ hK).eval s).wSummable
    change momentNorm ε 0 (tconv (phase (s • intPhase Θ)) (h s) (g s) - (J.mul Θ K).eval s) ≤ _
    rw [← norm_ofKernel_eq (θ := s • intPhase Θ) (hw.sub hE), TwistedL1.ofKernel_sub hw hE,
      hprod s hs]
    obtain ⟨x, hx⟩ : ∃ x : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
        x = TwistedL1.ofKernel (h s) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
        y = TwistedL1.ofKernel (g s) := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
        X = TwistedL1.ofKernel (J.eval s) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
        Y = TwistedL1.ofKernel (K.eval s) := ⟨_, rfl⟩
    rw [← hx, ← hy]
    have hxX : ‖x - X‖ ≤ Bh * |s| ^ 3 := by
      rw [hx, hX]
      exact hh.norm_ofKernel_sub_le hs
    have hyY : ‖y - Y‖ ≤ Bg * |s| ^ 3 := by
      rw [hy, hY]
      exact hg.norm_ofKernel_sub_le hs
    have hXn : ‖X‖ ≤ 3 * N := by
      rw [hX]
      exact TJet.norm_ofKernel_eval_le hJ (fun a ↦ hJN a 0 (Nat.zero_le _)) hs
    have hYn : ‖Y‖ ≤ 3 * N := by
      rw [hY]
      exact TJet.norm_ofKernel_eval_le hK (fun a ↦ hKN a 0 (Nat.zero_le _)) hs
    have hs3 := pow_nonneg (abs_nonneg s) 3
    have hs31 : |s| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
    have hyn : ‖y‖ ≤ Bg + 3 * N := by
      calc ‖y‖ = ‖(y - Y) + Y‖ := by rw [sub_add_cancel]
        _ ≤ Bg * |s| ^ 3 + 3 * N := (norm_add_le _ _).trans (add_le_add hyY hYn)
        _ ≤ Bg + 3 * N := by nlinarith
    have hXY := TJet.norm_mul_sub_le Θ hJ hK hJN hKN hs
    rw [← hX, ← hY] at hXY
    have e : x * y - TwistedL1.ofKernel ((J.mul Θ K).eval s) =
        (x - X) * y + X * (y - Y) + (X * Y - TwistedL1.ofKernel ((J.mul Θ K).eval s)) := by
      noncomm_ring
    rw [e]
    calc _ ≤ ‖(x - X) * y‖ + ‖X * (y - Y)‖ +
          ‖X * Y - TwistedL1.ofKernel ((J.mul Θ K).eval s)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖x - X‖ * ‖y‖ + ‖X‖ * ‖y - Y‖ +
          63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2 * |s| ^ 3 :=
          add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) hXY
      _ ≤ Bh * |s| ^ 3 * (Bg + 3 * N) + 3 * N * (Bg * |s| ^ 3) +
          63 * (1 + ∑ a, ∑ b, |Θ a b|) ^ 3 * N ^ 2 * |s| ^ 3 := by
          refine add_le_add (add_le_add ?_ ?_) le_rfl
          · exact mul_le_mul hxX hyn (norm_nonneg _) (mul_nonneg hBh hs3)
          · exact mul_le_mul hXn hyY (norm_nonneg _) (by linarith)
      _ = _ := by ring

end SumProduct

end MagneticKernel
