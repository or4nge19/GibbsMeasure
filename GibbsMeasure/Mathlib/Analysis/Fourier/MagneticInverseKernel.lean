/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticMajorant
public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeExp

/-!
# The inverse of a reduced kernel with invertible symbol

A finitely supported reduced kernel `k : ℤ^ι →₀ Matrix n n ℂ` has the symbol
`symb k κ = ∑_v e^{-iκ·v} k(v)` on the Brillouin zone `[-π, π]^ι`. If the symbol is invertible at
every momentum, the Fourier coefficients of the inverse symbol

  `k⁻¹(v) = (2π)^{-d} ∫_{[-π, π]^ι} e^{iκ·v} (symb k κ)⁻¹ dκ`   (`invKernel`)

form the two-sided convolution inverse of `k`, and decay exponentially. This file owns that
kernel and its decay.

## Main results

* `sum_mul_invKernel`, `sum_invKernel_mul`: **`k⁻¹` is the convolution inverse of `k`**,
  `∑_w k(w) k⁻¹(u - w) = δ_{u,0} = ∑_w k⁻¹(u - w) k(w)`.
* `exists_norm_inverse_symb_le`: the inverse symbol is bounded on all of `ℝ^ι`
  (`exists_mem_brillouinZone_symb_eq`: every momentum is congruent to one in the zone).
* `isUnit_and_norm_ringInverse_le`: a perturbation `B` of an invertible `A` in a complete normed
  ring with `M ‖B - A‖ ≤ 1/2`, `‖A⁻¹‖ ≤ M`, is invertible with `‖B⁻¹‖ ≤ 2M`.
* `complexSymb`, `exists_isUnit_complexSymb`: the symbol at the complex momentum `κ + is`
  (`complexMomentum`) is invertible, with a uniform bound, for `‖s‖ < δ`.
* `integral_invKernelIntegrand_shift`: **the contour shift** `∫ e^{iz·v} (symb k z)⁻¹ dκ` over
  `z = κ + is`, `κ ∈ [-π, π]^ι`, does not depend on `s` while the symbol stays invertible on the
  segment `z = κ + its`, `t ∈ [0, 1]`: the `t`-derivative of the integrand is
  `∑_a i s_a ∂_{κ_a}` of a periodic function (holomorphy), whose integral over the zone vanishes
  (`MagneticSymbol.integral_brillouinZone_pderiv`).
* `exists_norm_invKernel_le`: **exponential decay** `‖k⁻¹(v)‖ ≤ C e^{-ε |v|₁}`.
* `summable_exp_mul_norm_of_le`, `summable_pow_mul_norm_of_le`: an exponentially decaying
  function on `ℤ^ι` has summable exponential moments of every smaller rate and summable
  polynomial moments; `exists_summable_exp_mul_norm_invKernel`,
  `summable_pow_mul_norm_invKernel` for `k⁻¹`.

Searched: Mathlib at the pin (`Mathlib/Analysis/Fourier/AddCircleMulti.lean`: coefficients on the
unit torus, no decay of coefficients of analytic functions; `Mathlib/Analysis/Complex/
CauchyIntegral.lean`: rectangle Cauchy theorem in one variable; `Analysis/Complex/ContourShift`:
entire functions on `ℝⁿ`; no Wiener lemma for `ℤ^d`), and the carrier
(`AddCircleMulti/PolystripDecay`: the scalar `ℓ¹` rate on the unit cube for `Fin (n + 1)`, one
coordinate at a time by Cauchy rectangles; `AddCircleMulti/StripShift`). On the Brillouin zone
with matrix values and any finite `ι`, the one-parameter shift through
`integral_brillouinZone_pderiv` avoids the transport to the unit torus.
-/

@[expose] public section

open Complex Finset MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ContDiff

namespace MagneticKernel

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The inverse kernel and the convolution identities -/

section Inverse

/-- **The Fourier coefficients of the inverse symbol**:
`k⁻¹(v) = (2π)^{-d} ∫_{[-π, π]^ι} e^{iκ·v} (symb k κ)⁻¹ dκ`. -/
noncomputable def invKernel (k : (ι → ℤ) →₀ Matrix n n ℂ) (v : ι → ℤ) : Matrix n n ℂ :=
  ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ •
    ∫ κ in brillouinZone ι, exp ((dotInt κ v : ℂ) * I) • (symb k κ)⁻¹

omit [Fintype n] [DecidableEq n] in
theorem symb_eq_sum_exp (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) :
    symb k κ = ∑ w ∈ k.support, exp (-(dotInt κ w : ℂ) * I) • k w :=
  rfl

/-- The inverse of an invertible symbol is continuous. -/
theorem continuous_ringInverse_symb {k : (ι → ℤ) →₀ Matrix n n ℂ}
    (hk : ∀ κ, IsUnit (symb k κ).det) : Continuous fun κ ↦ Ring.inverse (symb k κ) := by
  refine continuous_iff_continuousAt.2 fun κ ↦ ?_
  have hu := (Matrix.isUnit_iff_isUnit_det _).2 (hk κ)
  have h := NormedRing.inverse_continuousAt hu.unit
  rw [hu.unit_spec] at h
  exact h.comp (continuous_symb k).continuousAt

theorem integrable_exp_smul_inv_symb {k : (ι → ℤ) →₀ Matrix n n ℂ}
    (hk : ∀ κ, IsUnit (symb k κ).det) (v : ι → ℤ) :
    Integrable (fun κ ↦ exp ((dotInt κ v : ℂ) * I) • (symb k κ)⁻¹)
      (volume.restrict (brillouinZone ι)) := by
  have hc : Continuous fun κ : ι → ℝ ↦ exp ((dotInt κ v : ℂ) * I) := by
    unfold dotInt
    fun_prop
  have hR := continuous_ringInverse_symb hk
  simp_rw [← Matrix.nonsing_inv_eq_ringInverse] at hR
  exact (hc.smul hR).continuousOn.integrableOn_compact isCompact_brillouinZone

theorem two_pi_pow_ne_zero : (2 * Real.pi : ℂ) ^ Fintype.card ι ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))

/-- The Brillouin-zone integral of `e^{iκ·u} 1` is `(2π)^d δ_{u,0}`. -/
theorem smul_integral_exp_smul_one (u : ι → ℤ) :
    ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ •
        ∫ κ in brillouinZone ι, exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) =
      if u = 0 then 1 else 0 := by
  rw [integral_smul_const]
  have h := integral_brillouinZone_exp_neg_dotInt (-u)
  have hneg (κ : ι → ℝ) : -(dotInt κ (-u) : ℂ) * I = (dotInt κ u : ℂ) * I := by
    simp only [dotInt, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
    push_cast
    ring
  simp_rw [hneg, neg_eq_zero] at h
  rw [h]
  split_ifs
  · rw [smul_smul, inv_mul_cancel₀ two_pi_pow_ne_zero, one_smul]
  · rw [zero_smul, smul_zero]

/-- **`k⁻¹` is a right convolution inverse of `k`**: `∑_w k(w) k⁻¹(u - w) = δ_{u,0}`. -/
theorem sum_mul_invKernel {k : (ι → ℤ) →₀ Matrix n n ℂ} (hk : ∀ κ, IsUnit (symb k κ).det)
    (u : ι → ℤ) : ∑ w ∈ k.support, k w * invKernel k (u - w) = if u = 0 then 1 else 0 := by
  have hpt (κ : ι → ℝ) :
      ∑ w ∈ k.support, k w * (exp ((dotInt κ (u - w) : ℂ) * I) • (symb k κ)⁻¹) =
        exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) := by
    have h1 := Matrix.mul_nonsing_inv _ (hk κ)
    set R := (symb k κ)⁻¹
    rw [← h1, symb_eq_sum_exp, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hd : (dotInt κ (u - w) : ℂ) = dotInt κ u - dotInt κ w := by
      simp only [dotInt, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      push_cast
      ring
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← Complex.exp_add, hd]
    congr 2
    ring
  have hint (w : ι → ℤ) := integrable_exp_smul_inv_symb hk (u - w)
  calc ∑ w ∈ k.support, k w * invKernel k (u - w)
      = ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ • ∫ κ in brillouinZone ι,
          ∑ w ∈ k.support, k w * (exp ((dotInt κ (u - w) : ℂ) * I) • (symb k κ)⁻¹) := by
        rw [integral_finsetSum _ fun w _ ↦ (hint w).const_mul (k w), Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [invKernel, mul_smul_comm, integral_const_mul_of_integrable (hint w)]
    _ = ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ • ∫ κ in brillouinZone ι,
          exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) := by
        simp_rw [hpt]
    _ = if u = 0 then 1 else 0 := smul_integral_exp_smul_one u

/-- **`k⁻¹` is a left convolution inverse of `k`**: `∑_w k⁻¹(u - w) k(w) = δ_{u,0}`. -/
theorem sum_invKernel_mul {k : (ι → ℤ) →₀ Matrix n n ℂ} (hk : ∀ κ, IsUnit (symb k κ).det)
    (u : ι → ℤ) : ∑ w ∈ k.support, invKernel k (u - w) * k w = if u = 0 then 1 else 0 := by
  have hpt (κ : ι → ℝ) :
      ∑ w ∈ k.support, (exp ((dotInt κ (u - w) : ℂ) * I) • (symb k κ)⁻¹) * k w =
        exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) := by
    have h1 := Matrix.nonsing_inv_mul _ (hk κ)
    set R := (symb k κ)⁻¹
    rw [← h1, symb_eq_sum_exp, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hd : (dotInt κ (u - w) : ℂ) = dotInt κ u - dotInt κ w := by
      simp only [dotInt, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      push_cast
      ring
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← Complex.exp_add, hd]
    congr 2
    ring
  have hint (w : ι → ℤ) := integrable_exp_smul_inv_symb hk (u - w)
  calc ∑ w ∈ k.support, invKernel k (u - w) * k w
      = ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ • ∫ κ in brillouinZone ι,
          ∑ w ∈ k.support, (exp ((dotInt κ (u - w) : ℂ) * I) • (symb k κ)⁻¹) * k w := by
        rw [integral_finsetSum _ fun w _ ↦ (hint w).mul_const (k w), Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [invKernel, smul_mul_assoc, integral_mul_const_of_integrable (hint w)]
    _ = ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ • ∫ κ in brillouinZone ι,
          exp ((dotInt κ u : ℂ) * I) • (1 : Matrix n n ℂ) := by
        simp_rw [hpt]
    _ = if u = 0 then 1 else 0 := smul_integral_exp_smul_one u

end Inverse

/-! ### The bound of the inverse symbol -/

section Bound

omit [Fintype n] [DecidableEq n] in
/-- The symbol is `2π ℤ^ι`-periodic. -/
theorem symb_add_int_mul_two_pi (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) (m : ι → ℤ) :
    symb k (κ + fun a ↦ m a * (2 * Real.pi)) = symb k κ := by
  simp only [symb_eq_sum_exp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ a, m a * w a, ?_⟩
  have hs : ∑ a, ((m a : ℂ) * (2 * Real.pi) * w a) = (∑ a, (m a : ℂ) * w a) * (2 * Real.pi) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp only [dotInt, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast
  rw [hs]
  ring

omit [Fintype n] [DecidableEq n] in
/-- Every momentum is congruent modulo `2π ℤ^ι` to one in the Brillouin zone. -/
theorem exists_mem_brillouinZone_symb_eq (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) :
    ∃ κ' ∈ brillouinZone ι, symb k κ = symb k κ' := by
  refine ⟨fun a ↦ toIcoMod Real.two_pi_pos (-Real.pi) (κ a), fun a _ ↦ ?_, ?_⟩
  · have h := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (κ a)
    exact ⟨h.1, h.2.le.trans (by linarith)⟩
  · have hκ : κ = (fun a ↦ toIcoMod Real.two_pi_pos (-Real.pi) (κ a)) +
        fun a ↦ (toIcoDiv Real.two_pi_pos (-Real.pi) (κ a) : ℝ) * (2 * Real.pi) := by
      funext a
      simp only [Pi.add_apply]
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    conv_lhs => rw [hκ]
    exact symb_add_int_mul_two_pi k _ _

/-- **The inverse symbol is bounded** on all of `ℝ^ι`. -/
theorem exists_norm_inverse_symb_le {k : (ι → ℤ) →₀ Matrix n n ℂ}
    (hk : ∀ κ, IsUnit (symb k κ).det) : ∃ M, 0 < M ∧ ∀ κ, ‖Ring.inverse (symb k κ)‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_brillouinZone.exists_bound_of_continuousOn
    (continuous_ringInverse_symb hk).continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun κ ↦ ?_⟩
  obtain ⟨κ', hκ', he⟩ := exists_mem_brillouinZone_symb_eq k κ
  rw [he]
  exact (hC κ' hκ').trans (le_max_left _ _)

omit [Fintype n] [DecidableEq n] in
/-- **The inverse of a perturbation**: in a complete normed ring, if `A` is invertible with
`‖A⁻¹‖ ≤ M` and `M ‖B - A‖ ≤ 1/2`, then `B` is invertible with `‖B⁻¹‖ ≤ 2M`. -/
theorem isUnit_and_norm_ringInverse_le {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    {A B : R} (hA : IsUnit A) {M : ℝ} (hM : ‖Ring.inverse A‖ ≤ M) (hBA : M * ‖B - A‖ ≤ 1 / 2) :
    IsUnit B ∧ ‖Ring.inverse B‖ ≤ 2 * M := by
  set X := Ring.inverse A * (B - A) with hXdef
  have hX : ‖X‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hM (norm_nonneg _)).trans hBA)
  have hB : B = A * (1 - -X) := by
    rw [sub_neg_eq_add, mul_add, mul_one, hXdef, ← mul_assoc, Ring.mul_inverse_cancel A hA,
      one_mul, add_sub_cancel]
  have h1 : IsUnit (1 - -X) := by
    have := (Units.oneSub (-X) (by rw [norm_neg]; linarith)).isUnit
    rwa [Units.val_oneSub] at this
  have hBu : IsUnit B := hB ▸ hA.mul h1
  refine ⟨hBu, ?_⟩
  have hid : Ring.inverse B = Ring.inverse A - X * Ring.inverse B := by
    rw [hXdef, mul_sub, sub_mul, mul_assoc (Ring.inverse A) B (Ring.inverse B),
      Ring.mul_inverse_cancel B hBu, Ring.inverse_mul_cancel A hA, mul_one, one_mul,
      sub_sub_cancel]
  have h2 : ‖Ring.inverse B‖ ≤ M + 1 / 2 * ‖Ring.inverse B‖ := by
    calc ‖Ring.inverse B‖ = ‖Ring.inverse A - X * Ring.inverse B‖ := by rw [← hid]
      _ ≤ ‖Ring.inverse A‖ + ‖X * Ring.inverse B‖ := norm_sub_le _ _
      _ ≤ M + ‖X‖ * ‖Ring.inverse B‖ := add_le_add hM (norm_mul_le _ _)
      _ ≤ M + 1 / 2 * ‖Ring.inverse B‖ := by gcongr
  linarith

end Bound

/-! ### The symbol at complex momenta -/

section Complex

/-- The pairing `z·v = ∑_a z_a v_a` of a complex momentum with a lattice vector. -/
def cdotInt (z : ι → ℂ) (v : ι → ℤ) : ℂ :=
  ∑ a, z a * v a

/-- The complex momentum `κ + i s`. -/
def complexMomentum (κ s : ι → ℝ) : ι → ℂ :=
  fun a ↦ (κ a : ℂ) + (s a : ℂ) * I

/-- **The symbol at a complex momentum** `z`: `∑_v e^{-i z·v} k(v)`. -/
noncomputable def complexSymb (k : (ι → ℤ) →₀ Matrix n n ℂ) (z : ι → ℂ) : Matrix n n ℂ :=
  ∑ w ∈ k.support, exp (-cdotInt z w * I) • k w

/-- The integrand `e^{i z·v} (symb k z)⁻¹` of the inverse kernel, at a complex momentum `z`. -/
noncomputable def invKernelIntegrand (k : (ι → ℤ) →₀ Matrix n n ℂ) (v : ι → ℤ) (z : ι → ℂ) :
    Matrix n n ℂ :=
  exp (cdotInt z v * I) • Ring.inverse (complexSymb k z)

theorem cdotInt_complexMomentum (κ s : ι → ℝ) (v : ι → ℤ) :
    cdotInt (complexMomentum κ s) v = dotInt κ v + dotInt s v * I := by
  simp only [cdotInt, complexMomentum, dotInt, add_mul, Finset.sum_add_distrib]
  push_cast
  rw [Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by ring

omit [Fintype ι] in
theorem complexMomentum_zero (κ : ι → ℝ) : complexMomentum κ 0 = fun a ↦ (κ a : ℂ) := by
  funext a
  simp [complexMomentum]

omit [Fintype n] [DecidableEq n] in
theorem complexSymb_complexMomentum_zero (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) :
    complexSymb k (complexMomentum κ 0) = symb k κ := by
  simp only [complexSymb, cdotInt_complexMomentum, symb_eq_sum_exp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [dotInt]

theorem invKernelIntegrand_complexMomentum_zero (k : (ι → ℤ) →₀ Matrix n n ℂ) (v : ι → ℤ)
    (κ : ι → ℝ) : invKernelIntegrand k v (complexMomentum κ 0) =
      exp ((dotInt κ v : ℂ) * I) • (symb k κ)⁻¹ := by
  rw [invKernelIntegrand, complexSymb_complexMomentum_zero, cdotInt_complexMomentum,
    Matrix.nonsing_inv_eq_ringInverse]
  simp [dotInt]

/-- The symbol at `κ + is` is within `∑_w |e^{s·w} - 1| ‖k(w)‖` of the symbol at `κ`. -/
theorem norm_complexSymb_sub_symb_le (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ s : ι → ℝ) :
    ‖complexSymb k (complexMomentum κ s) - symb k κ‖ ≤
      ∑ w ∈ k.support, |Real.exp (dotInt s w) - 1| * ‖k w‖ := by
  rw [complexSymb, symb_eq_sum_exp, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [← sub_smul, norm_smul, cdotInt_complexMomentum]
  have he : exp (-((dotInt κ w : ℂ) + (dotInt s w : ℂ) * I) * I) - exp (-(dotInt κ w : ℂ) * I) =
      exp (-(dotInt κ w : ℂ) * I) * ((Real.exp (dotInt s w) : ℂ) - 1) := by
    rw [Complex.ofReal_exp, mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    linear_combination (-(dotInt s w : ℂ)) * I_sq
  rw [he, norm_mul, ← Complex.ofReal_neg, norm_exp_ofReal_mul_I, one_mul, ← ofReal_one,
    ← ofReal_sub, norm_real, Real.norm_eq_abs]

/-- **The symbol stays invertible at complex momenta near the real ones**, with a uniform bound
of the inverse. -/
theorem exists_isUnit_complexSymb {k : (ι → ℤ) →₀ Matrix n n ℂ}
    (hk : ∀ κ, IsUnit (symb k κ).det) :
    ∃ δ > 0, ∃ M, 0 < M ∧ ∀ s : ι → ℝ, ‖s‖ < δ → ∀ κ : ι → ℝ,
      IsUnit (complexSymb k (complexMomentum κ s)) ∧
        ‖Ring.inverse (complexSymb k (complexMomentum κ s))‖ ≤ M := by
  obtain ⟨M, hM, hMb⟩ := exists_norm_inverse_symb_le hk
  set f : (ι → ℝ) → ℝ := fun s ↦ ∑ w ∈ k.support, |Real.exp (dotInt s w) - 1| * ‖k w‖
  have hf : Continuous f := by
    simp only [f, dotInt]
    fun_prop
  have hf0 : f 0 = 0 := by simp [f, dotInt]
  have hev : ∀ᶠ s in 𝓝 (0 : ι → ℝ), f s < 1 / (2 * M) := by
    refine (hf.tendsto 0).eventually_lt_const ?_
    rw [hf0]
    positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, 2 * M, by positivity, fun s hs κ ↦ ?_⟩
  have hu : IsUnit (symb k κ) := (Matrix.isUnit_iff_isUnit_det _).2 (hk κ)
  refine isUnit_and_norm_ringInverse_le hu (hMb κ) ?_
  have h := (norm_complexSymb_sub_symb_le k κ s).trans
    (hδf (show dist s 0 < δ by rwa [dist_zero_right])).le
  calc M * ‖complexSymb k (complexMomentum κ s) - symb k κ‖ ≤ M * (1 / (2 * M)) := by gcongr
    _ = 1 / 2 := by field_simp

end Complex

/-! ### Holomorphy and periodicity of the integrand -/

section Holomorphy

theorem contDiff_complexSymb (k : (ι → ℤ) →₀ Matrix n n ℂ) : ContDiff ℂ ∞ (complexSymb k) := by
  unfold complexSymb cdotInt
  fun_prop

theorem contDiffAt_invKernelIntegrand (k : (ι → ℤ) →₀ Matrix n n ℂ) (v : ι → ℤ) {z : ι → ℂ}
    (hz : IsUnit (complexSymb k z)) : ContDiffAt ℂ ∞ (invKernelIntegrand k v) z := by
  have h := contDiffAt_ringInverse ℂ (n := ∞) hz.unit
  rw [hz.unit_spec] at h
  have h2 : ContDiffAt ℂ ∞ (fun z ↦ Ring.inverse (complexSymb k z)) z :=
    h.comp z (contDiff_complexSymb k).contDiffAt
  have h3 : ContDiffAt ℂ ∞ (fun z : ι → ℂ ↦ exp (cdotInt z v * I)) z := by
    unfold cdotInt
    fun_prop
  exact h3.smul h2

omit [Fintype ι] in
theorem complexMomentum_add_single [DecidableEq ι] (κ s : ι → ℝ) (a : ι) (c : ℝ) :
    complexMomentum (κ + Pi.single a c) s = complexMomentum κ s + Pi.single a (c : ℂ) := by
  funext b
  by_cases h : b = a
  · subst h
    simp only [complexMomentum, Pi.add_apply, Pi.single_eq_same, ofReal_add]
    ring
  · simp [complexMomentum, h]

theorem cdotInt_add_single [DecidableEq ι] (z : ι → ℂ) (a : ι) (c : ℂ) (w : ι → ℤ) :
    cdotInt (z + Pi.single a c) w = cdotInt z w + c * w a := by
  simp only [cdotInt, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The integrand is `2π`-periodic in each coordinate of the complex momentum. -/
theorem invKernelIntegrand_add_single [DecidableEq ι] (k : (ι → ℤ) →₀ Matrix n n ℂ)
    (v : ι → ℤ) (z : ι → ℂ) (a : ι) :
    invKernelIntegrand k v (z + Pi.single a ((2 * Real.pi : ℝ) : ℂ)) =
      invKernelIntegrand k v z := by
  simp only [invKernelIntegrand, complexSymb, cdotInt_add_single]
  congr 1
  · rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨v a, by push_cast; ring⟩
  · congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-w a, by push_cast; ring⟩

omit [Fintype ι] in
theorem hasDerivAt_complexMomentum_smul (κ s : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ complexMomentum κ (t • s)) (fun a ↦ (s a : ℂ) * I) t := by
  refine hasDerivAt_pi.2 fun a ↦ ?_
  have h : (fun r : ℝ ↦ complexMomentum κ (r • s) a) =
      fun r : ℝ ↦ (κ a : ℂ) + (r : ℂ) * ((s a : ℂ) * I) := by
    funext r
    simp only [complexMomentum, Pi.smul_apply, smul_eq_mul, ofReal_mul]
    ring
  rw [h]
  simpa using ((hasDerivAt_id t).ofReal_comp.mul_const ((s a : ℂ) * I)).const_add (κ a : ℂ)

omit [Fintype ι] in
theorem hasDerivAt_complexMomentum_add_smul (κ s e : ι → ℝ) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ complexMomentum (κ + r • e) s) (fun a ↦ (e a : ℂ)) r := by
  refine hasDerivAt_pi.2 fun a ↦ ?_
  have h : (fun r : ℝ ↦ complexMomentum (κ + r • e) s a) =
      fun r : ℝ ↦ (r : ℂ) * (e a : ℂ) + ((κ a : ℂ) + (s a : ℂ) * I) := by
    funext r
    simp only [complexMomentum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add,
      ofReal_mul]
    ring
  rw [h]
  simpa using ((hasDerivAt_id r).ofReal_comp.mul_const (e a : ℂ)).add_const
    ((κ a : ℂ) + (s a : ℂ) * I)

omit [Fintype ι] in
theorem continuous_complexMomentum_smul (s : ι → ℝ) :
    Continuous fun p : (ι → ℝ) × ℝ ↦ complexMomentum p.1 (p.2 • s) := by
  have h : (fun p : (ι → ℝ) × ℝ ↦ complexMomentum p.1 (p.2 • s)) =
      fun p a ↦ (p.1 a : ℂ) + ((p.2 * s a : ℝ) : ℂ) * I :=
    rfl
  rw [h]
  fun_prop

theorem contDiff_complexMomentum (s : ι → ℝ) :
    ContDiff ℝ ∞ fun κ : ι → ℝ ↦ complexMomentum κ s := by
  refine contDiff_pi.2 fun a ↦ ?_
  exact (ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ a)).add contDiff_const

theorem norm_invKernelIntegrand_complexMomentum (k : (ι → ℤ) →₀ Matrix n n ℂ) (v : ι → ℤ)
    (κ s : ι → ℝ) : ‖invKernelIntegrand k v (complexMomentum κ s)‖ =
      Real.exp (-dotInt s v) * ‖Ring.inverse (complexSymb k (complexMomentum κ s))‖ := by
  rw [invKernelIntegrand, norm_smul, cdotInt_complexMomentum, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

end Holomorphy

/-! ### The contour shift -/

section Shift

/-- **The contour shift**: if the symbol is invertible on the segment `κ + its`, `t ∈ [0, 1]`,
for every `κ`, then the Brillouin-zone integral of `e^{iz·v} (symb k z)⁻¹` over `z = κ + is`
equals the one over `z = κ`. The `t`-derivative of the integrand is `∑_a i s_a ∂_{κ_a}` of a
smooth periodic function (holomorphy), whose integral over the zone vanishes. -/
theorem integral_invKernelIntegrand_shift (k : (ι → ℤ) →₀ Matrix n n ℂ) (v : ι → ℤ)
    (s : ι → ℝ) (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ : ι → ℝ,
      IsUnit (complexSymb k (complexMomentum κ (t • s)))) :
    ∫ κ in brillouinZone ι, invKernelIntegrand k v (complexMomentum κ s) =
      ∫ κ in brillouinZone ι, invKernelIntegrand k v (complexMomentum κ 0) := by
  classical
  set Ψ := invKernelIntegrand k v with hΨdef
  set w : ι → ℂ := fun a ↦ (s a : ℂ) * I with hw
  have hΨ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (κ : ι → ℝ) :
      ContDiffAt ℂ ∞ Ψ (complexMomentum κ (t • s)) :=
    contDiffAt_invKernelIntegrand k v (hs t ht κ)
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (κ : ι → ℝ) :
      HasDerivAt (fun t : ℝ ↦ Ψ (complexMomentum κ (t • s)))
        (fderiv ℂ Ψ (complexMomentum κ (t • s)) w) t := by
    have h := (((hΨ t ht κ).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivAt t (hasDerivAt_complexMomentum_smul κ s t)
    exact h
  have hpd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (κ : ι → ℝ) (a : ι) :
      MagneticSymbol.pderiv a (fun κ ↦ Ψ (complexMomentum κ (t • s))) κ =
        fderiv ℂ Ψ (complexMomentum κ (t • s)) (Pi.single a 1) := by
    refine MagneticSymbol.pderiv_eq ?_
    have hF : HasFDerivAt Ψ ((fderiv ℂ Ψ (complexMomentum κ (t • s))).restrictScalars ℝ)
        (complexMomentum (κ + (0 : ℝ) • Pi.single a 1) (t • s)) := by
      rw [zero_smul, add_zero]
      exact ((hΨ t ht κ).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have he : (fun b ↦ (((Pi.single a (1 : ℝ) : ι → ℝ) b : ℝ) : ℂ)) = Pi.single a (1 : ℂ) := by
      funext b
      by_cases h : b = a
      · subst h
        simp
      · simp [h]
    have hc := hasDerivAt_complexMomentum_add_smul κ (t • s) (Pi.single a 1) 0
    rw [he] at hc
    have h := hF.comp_hasDerivAt (0 : ℝ) hc
    exact h
  have hwsum : w = ∑ a, ((s a : ℂ) * I) • (Pi.single a 1 : ι → ℂ) := by
    funext b
    simp [hw, Finset.sum_apply, Pi.single_apply]
  have hDsum (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (κ : ι → ℝ) :
      fderiv ℂ Ψ (complexMomentum κ (t • s)) w = ∑ a, ((s a : ℂ) * I) •
        MagneticSymbol.pderiv a (fun κ ↦ Ψ (complexMomentum κ (t • s))) κ := by
    simp only [hpd t ht κ]
    conv_lhs => rw [hwsum]
    rw [map_sum]
    simp only [map_smul]
  have hcd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiff ℝ ∞ fun κ ↦ Ψ (complexMomentum κ (t • s)) :=
    contDiff_iff_contDiffAt.2 fun κ ↦ by
      have h := ((hΨ t ht κ).restrict_scalars ℝ).comp κ
        (contDiff_complexMomentum (t • s)).contDiffAt
      exact h
  have hper (t : ℝ) : MagneticSymbol.IsPeriodic fun κ ↦ Ψ (complexMomentum κ (t • s)) := by
    intro a κ
    simp only [complexMomentum_add_single]
    exact invKernelIntegrand_add_single k v _ a
  have hint0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∫ κ in brillouinZone ι, fderiv ℂ Ψ (complexMomentum κ (t • s)) w = 0 := by
    have hpc (a : ι) : Integrable (fun κ ↦ ((s a : ℂ) * I) •
        MagneticSymbol.pderiv a (fun κ ↦ Ψ (complexMomentum κ (t • s))) κ)
        (volume.restrict (brillouinZone ι)) :=
      ((MagneticSymbol.contDiff_pderiv (hcd t ht) a).continuous.const_smul
        ((s a : ℂ) * I)).continuousOn.integrableOn_compact isCompact_brillouinZone
    rw [integral_congr_ae (ae_of_all _ fun κ ↦ hDsum t ht κ),
      integral_finsetSum _ fun a _ ↦ hpc a]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_smul, MagneticSymbol.integral_brillouinZone_pderiv (hcd t ht) (hper t) a,
      smul_zero]
  have hcontD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (κ : ι → ℝ) :
      ContinuousAt (fun p : (ι → ℝ) × ℝ ↦ fderiv ℂ Ψ (complexMomentum p.1 (p.2 • s)) w)
        (κ, t) := by
    have h1 : ContinuousAt (fderiv ℂ Ψ) (complexMomentum κ (t • s)) :=
      ((hΨ t ht κ).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun p : (ι → ℝ) × ℝ ↦ fderiv ℂ Ψ (complexMomentum p.1 (p.2 • s)))
        (κ, t) :=
      ContinuousAt.comp (f := fun p : (ι → ℝ) × ℝ ↦ complexMomentum p.1 (p.2 • s)) (x := (κ, t))
        h1 (continuous_complexMomentum_smul s).continuousAt
    exact h2.clm_apply continuousAt_const
  have hftc (κ : ι → ℝ) :
      Ψ (complexMomentum κ ((1 : ℝ) • s)) - Ψ (complexMomentum κ ((0 : ℝ) • s)) =
        ∫ t in (0 : ℝ)..1, fderiv ℂ Ψ (complexMomentum κ (t • s)) w := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht ↦ (hderiv t ht κ).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht) κ) ?_).symm
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact fun t ht ↦ (ContinuousAt.comp (f := fun r : ℝ ↦ (κ, r)) (x := t) (hcontD t ht κ)
      (Continuous.prodMk_right κ).continuousAt).continuousWithinAt
  have hcon : ContinuousOn
      (Function.uncurry fun κ t ↦ fderiv ℂ Ψ (complexMomentum κ (t • s)) w)
      (brillouinZone ι ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun p hp ↦ (hcontD p.2 hp.2 p.1).continuousWithinAt
  have hInt : Integrable (Function.uncurry fun κ t ↦ fderiv ℂ Ψ (complexMomentum κ (t • s)) w)
      ((volume.restrict (brillouinZone ι)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hcon.integrableOn_compact (isCompact_brillouinZone.prod isCompact_Icc)).mono_set
      (Set.prod_mono subset_rfl Set.Ioc_subset_Icc_self)
  have hi (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Integrable (fun κ ↦ Ψ (complexMomentum κ (t • s))) (volume.restrict (brillouinZone ι)) :=
    (hcd t ht).continuous.continuousOn.integrableOn_compact isCompact_brillouinZone
  have key : ∫ κ in brillouinZone ι,
      (Ψ (complexMomentum κ ((1 : ℝ) • s)) - Ψ (complexMomentum κ ((0 : ℝ) • s))) = 0 := by
    simp_rw [hftc, intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap hInt]
    refine (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      hint0 t (Set.Ioc_subset_Icc_self ht)).trans ?_
    exact integral_zero _ _
  rw [integral_sub (hi 1 ⟨zero_le_one, le_rfl⟩) (hi 0 ⟨le_rfl, zero_le_one⟩), sub_eq_zero] at key
  simpa only [one_smul, zero_smul] using key

end Shift

/-! ### Exponential decay -/

section Decay

/-- **The inverse kernel decays exponentially**: `‖k⁻¹(v)‖ ≤ C e^{-ε |v|₁}`. -/
theorem exists_norm_invKernel_le {k : (ι → ℤ) →₀ Matrix n n ℂ}
    (hk : ∀ κ, IsUnit (symb k κ).det) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ v, ‖invKernel k v‖ ≤ C * Real.exp (-ε * ∑ a, |(v a : ℝ)|) := by
  obtain ⟨δ, hδ, M, -, hgood⟩ := exists_isUnit_complexSymb hk
  refine ⟨‖((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹‖ * (M * volume.real (brillouinZone ι)), δ / 2,
    by positivity, fun v ↦ ?_⟩
  set s : ι → ℝ := fun a ↦ if 0 ≤ v a then δ / 2 else -(δ / 2) with hsdef
  have hs : ‖s‖ < δ := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (r := δ / 2) (by positivity)).2 fun a ↦ ?_)
      (by linarith)
    simp only [hsdef]
    split_ifs <;> rw [Real.norm_eq_abs] <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsv : dotInt s v = δ / 2 * ∑ a, |(v a : ℝ)| := by
    simp only [dotInt, hsdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]
    · rw [abs_of_neg (by exact_mod_cast not_le.1 h)]
      ring
  have hts (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (κ : ι → ℝ) :
      IsUnit (complexSymb k (complexMomentum κ (t • s))) := by
    refine (hgood _ ?_ κ).1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖s‖ ≤ 1 * ‖s‖ := by gcongr; exact ht.2
      _ < δ := by rwa [one_mul]
  have hinv : invKernel k v = ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ •
      ∫ κ in brillouinZone ι, invKernelIntegrand k v (complexMomentum κ s) := by
    rw [integral_invKernelIntegrand_shift k v s hts, invKernel]
    simp only [invKernelIntegrand_complexMomentum_zero]
  have hb : ∀ κ ∈ brillouinZone ι, ‖invKernelIntegrand k v (complexMomentum κ s)‖ ≤
      M * Real.exp (-(δ / 2) * ∑ a, |(v a : ℝ)|) := by
    intro κ _
    rw [norm_invKernelIntegrand_complexMomentum, hsv, ← neg_mul, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right (hgood s hs κ).2 (Real.exp_pos _).le
  rw [hinv, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
    isCompact_brillouinZone.measure_lt_top hb) (norm_nonneg _)).trans (le_of_eq ?_)
  ring

/-- **Exponential moments of an exponentially decaying function on `ℤ^ι`**: if
`‖f(v)‖ ≤ C e^{-ε |v|₁}`, then `v ↦ e^{ε' |v|₁} ‖f(v)‖` is summable for every `ε' < ε`. -/
theorem summable_exp_mul_norm_of_le {E : Type*} [SeminormedAddCommGroup E] {f : (ι → ℤ) → E}
    {C ε ε' : ℝ} (hf : ∀ v, ‖f v‖ ≤ C * Real.exp (-ε * ∑ a, |(v a : ℝ)|)) (hε' : ε' < ε) :
    Summable fun v ↦ Real.exp (ε' * ∑ a, |(v a : ℝ)|) * ‖f v‖ := by
  have hg : Summable fun v : ι → ℤ ↦ ∏ a, Real.exp (-((ε - ε') * |(v a : ℝ)|)) :=
    summable_pi_prod (f := fun j : ℤ ↦ Real.exp (-((ε - ε') * |(j : ℝ)|)))
      (summable_exp_neg_mul_abs_int (sub_pos.2 hε')) fun _ ↦ (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun v ↦ ?_) (hg.mul_left C)
  calc Real.exp (ε' * ∑ a, |(v a : ℝ)|) * ‖f v‖
      ≤ Real.exp (ε' * ∑ a, |(v a : ℝ)|) * (C * Real.exp (-ε * ∑ a, |(v a : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (hf v) (Real.exp_pos _).le
    _ = C * ∏ a, Real.exp (-((ε - ε') * |(v a : ℝ)|)) := by
        rw [← Real.exp_sum, mul_left_comm, ← Real.exp_add]
        congr 2
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        ring

/-- **Polynomial moments of an exponentially decaying function on `ℤ^ι`** are summable. -/
theorem summable_pow_mul_norm_of_le {E : Type*} [SeminormedAddCommGroup E] {f : (ι → ℤ) → E}
    {C ε : ℝ} (hε : 0 < ε) (hf : ∀ v, ‖f v‖ ≤ C * Real.exp (-ε * ∑ a, |(v a : ℝ)|)) (N : ℕ) :
    Summable fun v ↦ (1 + ∑ a, |(v a : ℝ)|) ^ N * ‖f v‖ := by
  have hs := (summable_exp_mul_norm_of_le hf (half_lt_self hε)).mul_left
    (N.factorial * (2 / ε) ^ N * Real.exp (ε / 2))
  refine Summable.of_nonneg_of_le (fun v ↦ by positivity) (fun v ↦ ?_) hs
  set x := ∑ a, |(v a : ℝ)|
  have hx : 0 ≤ x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hN : (0 : ℝ) < N.factorial := Nat.cast_pos.2 (Nat.factorial_pos N)
  have key := Real.pow_div_factorial_le_exp (ε / 2 * (1 + x)) (by positivity) N
  rw [div_le_iff₀ hN] at key
  have h1 : (1 + x) ^ N ≤
      N.factorial * (2 / ε) ^ N * Real.exp (ε / 2) * Real.exp (ε / 2 * x) := by
    have he : (1 + x) ^ N = (2 / ε) ^ N * (ε / 2 * (1 + x)) ^ N := by
      rw [← mul_pow]
      congr 1
      field_simp
    have hexp : Real.exp (ε / 2 * (1 + x)) = Real.exp (ε / 2) * Real.exp (ε / 2 * x) := by
      rw [← Real.exp_add]
      ring_nf
    rw [he]
    calc (2 / ε) ^ N * (ε / 2 * (1 + x)) ^ N
        ≤ (2 / ε) ^ N * (Real.exp (ε / 2 * (1 + x)) * N.factorial) := by gcongr
      _ = _ := by rw [hexp]; ring
  calc (1 + x) ^ N * ‖f v‖
      ≤ (N.factorial * (2 / ε) ^ N * Real.exp (ε / 2) * Real.exp (ε / 2 * x)) * ‖f v‖ := by
        gcongr
    _ = _ := by ring

/-- **The inverse kernel has summable exponential moments** of some positive rate. -/
theorem exists_summable_exp_mul_norm_invKernel {k : (ι → ℤ) →₀ Matrix n n ℂ}
    (hk : ∀ κ, IsUnit (symb k κ).det) :
    ∃ ε > 0, ∀ ε' < ε, Summable fun v ↦ Real.exp (ε' * ∑ a, |(v a : ℝ)|) * ‖invKernel k v‖ := by
  obtain ⟨C, ε, hε, h⟩ := exists_norm_invKernel_le hk
  exact ⟨ε, hε, fun ε' hε' ↦ summable_exp_mul_norm_of_le h hε'⟩

/-- **The inverse kernel has summable polynomial moments.** -/
theorem summable_pow_mul_norm_invKernel {k : (ι → ℤ) →₀ Matrix n n ℂ}
    (hk : ∀ κ, IsUnit (symb k κ).det) (N : ℕ) :
    Summable fun v ↦ (1 + ∑ a, |(v a : ℝ)|) ^ N * ‖invKernel k v‖ := by
  obtain ⟨C, ε, hε, h⟩ := exists_norm_invKernel_le hk
  exact summable_pow_mul_norm_of_le hε h N

/-- The inverse kernel is in `ℓ¹`. -/
theorem summable_norm_invKernel {k : (ι → ℤ) →₀ Matrix n n ℂ}
    (hk : ∀ κ, IsUnit (symb k κ).det) : Summable fun v ↦ ‖invKernel k v‖ := by
  simpa using summable_pow_mul_norm_invKernel hk 0

end Decay

end MagneticKernel
