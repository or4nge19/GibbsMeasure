/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticExpFamily

/-!
# The proper-time logarithmic determinant per cell to second order

For reduced kernels `k, k₀` the **proper-time logarithmic determinant per cell** of `H + m`
relative to `H₀ + m`, `H = op θ k`, `H₀ = op 0 k₀`, is
`properTimeLogDet θ k k₀ m = -∫_0^∞ σ⁻¹ e^{-mσ} Re (τ(e^{-σH}) - τ(e^{-σH₀})) dσ`, `τ` the trace per
cell (`heatTrace`). For a family `h(s)` with a kernel jet `J` (cubic remainder in `ℓ¹`, supports in
a ball) and the phase `s θ`, its expansion to second order in `s` is obtained from the expansion of
the heat trace per cell (`exists_norm_heatTrace_sub_le`) with a remainder integrable against
`σ⁻¹ e^{-mσ}`, uniformly in `σ`:

* `heatTrace_add_smul_one`: **the scalar shift** `τ(e^{-σ(λ + H)}) = e^{-σλ} τ(e^{-σH})`, from the
  binomial formula `twistPow_add_smul_one` and the Cauchy product;
  `heatCoeff_eq_exp_mul_shift`: the same for the heat coefficients (`eq_zero_of_norm_jet_le`:
  uniqueness of the expansion to second order).
* `l1_pow_comp_le`, `l1_twistPow_sub_eval_le'`: **sharp growth**: for `‖k₀‖₁ ≤ A`, `1 ≤ A`, the
  kernels of the powers of the jet grow like `(1+N)⁴ A^N` and the remainders of the twisted powers
  like `(1+N)⁸ ρ^N |s|³`, `ρ = A + (‖k₁‖₁ + ‖k₂‖₁ + B)|s|` (the factor of the remainder in the
  recursion is `‖J(s)‖₁`, `l1_wconv_sub_eval_le'`).
* `norm_heatTrace_sub_le_shift`, `norm_heatCoeff_le_shift`: if `‖k₀ - λ δ₀‖₁ ≤ A` (diagonal
  dominance), the remainder of the heat trace per cell is
  `≤ e^{-σλ} C |s|³ σ e^{σ ρ η}` and the heat coefficients of order `1, 2` are
  `≤ e^{-σλ} C σ e^{σ A η}`, for every `η > 1`.
* `exists_abs_properTimeLogDet_sub_le`: **for `1 ≤ A ≤ λ` and every `m > 0` there are `s₀ > 0`,
  `C` with `|L(s) - s L₁ - s² L₂| ≤ C |s|³`, `|s| ≤ s₀`**, `L(s)` the proper-time logarithmic
  determinant per cell of `H_s + m` relative to `H_0 + m` and `L_j` the proper-time transforms
  of the heat coefficients (`properTimeCoeff`). The radius `s₀` depends on `m`.
* `eq_of_symb_eq`: a reduced kernel is determined by its symbol; `laplaceKernel`,
  `symb_laplaceKernel`, `l1_laplaceKernel_sub_le`: the lattice Laplacian is diagonally dominant,
  `‖K_Δ - 2d δ₀‖₁ ≤ 2d`.
* `exists_abs_properTimeLogDet_sub_logDetCoeff_le`, `IsExpFamily.exists_properTimeLogDet`:
  **if the kernel of order zero has the symbol of the lattice Laplacian, the coefficient of `s²`
  of the proper-time logarithmic determinant per cell is
  `MagneticSymbol.logDetCoeff Θ (symb k₁) (symb k₂) m`**.

No spectral theory of the operators on `ℓ²(ℤ^d)` enters: the bound from below of `H_s` is
replaced by the diagonal dominance of the kernel of order zero in `ℓ¹`.
-/

@[expose] public section

open Complex Finset
open scoped Matrix ComplexConjugate Nat

namespace MagneticKernel

/-! ### Bilinearity of the weighted convolution and the scalar shift -/

section Shift

variable {G : Type*} [AddCommGroup G] {n : Type*} [Fintype n]

theorem wconv_add_left (g : G → G → ℂ) (k k' l : G →₀ Matrix n n ℂ) :
    wconv g (k + k') l = wconv g k l + wconv g k' l := by
  unfold wconv
  refine Finsupp.sum_add_index' (fun v ↦ by simp) fun v A B ↦ ?_
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w _ ↦ ?_
  rw [add_mul, smul_add, Finsupp.single_add]

theorem wconv_smul_left (g : G → G → ℂ) (z : ℂ) (k l : G →₀ Matrix n n ℂ) :
    wconv g (z • k) l = z • wconv g k l := by
  unfold wconv
  rw [Finsupp.sum_smul_index' (fun v ↦ by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun v _ ↦ ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun w _ ↦ ?_
  rw [Finsupp.smul_single, smul_mul_assoc, smul_comm]

theorem wconv_add_right (g : G → G → ℂ) (k l l' : G →₀ Matrix n n ℂ) :
    wconv g k (l + l') = wconv g k l + wconv g k l' := by
  unfold wconv
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun v _ ↦ ?_
  refine Finsupp.sum_add_index' (fun w ↦ by simp) fun w B C ↦ ?_
  rw [mul_add, smul_add, Finsupp.single_add]

theorem wconv_smul_right (g : G → G → ℂ) (z : ℂ) (k l : G →₀ Matrix n n ℂ) :
    wconv g k (z • l) = z • wconv g k l := by
  unfold wconv
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun v _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun w ↦ by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun w _ ↦ ?_
  rw [Finsupp.smul_single, mul_smul_comm, smul_comm]

variable [DecidableEq n]

theorem wconv_single_zero_one_left (g : G → G → ℂ) (hg : ∀ w, g 0 w = 1)
    (l : G →₀ Matrix n n ℂ) : wconv g (Finsupp.single 0 1) l = l := by
  unfold wconv
  rw [Finsupp.sum_single_index (by simp)]
  simp only [zero_add, hg, one_smul, one_mul]
  exact Finsupp.sum_single l

variable (θ : G →+ G →+ ℝ)

/-- Left twisted multiplication `l ↦ k ⋆_θ l` as a linear map. -/
noncomputable def lmulK (k : G →₀ Matrix n n ℂ) :
    (G →₀ Matrix n n ℂ) →ₗ[ℂ] (G →₀ Matrix n n ℂ) where
  toFun := wconv (phase θ) k
  map_add' := wconv_add_right _ k
  map_smul' z l := wconv_smul_right _ z k l

theorem twistPow_eq_pow_apply (k : G →₀ Matrix n n ℂ) (N : ℕ) :
    twistPow θ k N = (lmulK θ k ^ N) (Finsupp.single 0 1) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih]
    rfl

theorem lmulK_add_smul_one (z : ℂ) (k : G →₀ Matrix n n ℂ) :
    lmulK θ (z • Finsupp.single 0 1 + k) = algebraMap ℂ _ z + lmulK θ k := by
  refine LinearMap.ext fun l ↦ ?_
  simp only [lmulK, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    Module.algebraMap_end_apply, wconv_add_left, wconv_smul_left]
  rw [wconv_single_zero_one_left _ (fun w ↦ by simp [phase])]

/-- **The binomial formula for a scalar shift**:
`(z δ₀ + k)^{⋆N} = ∑_m C(N, m) z^m k^{⋆(N - m)}`. -/
theorem twistPow_add_smul_one (z : ℂ) (k : G →₀ Matrix n n ℂ) (N : ℕ) :
    twistPow θ (z • Finsupp.single 0 1 + k) N =
      ∑ m ∈ Finset.range (N + 1), ((N.choose m : ℂ) * z ^ m) • twistPow θ k (N - m) := by
  rw [twistPow_eq_pow_apply, lmulK_add_smul_one,
    (Algebra.commute_algebraMap_left z (lmulK θ k)).add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
    ← twistPow_eq_pow_apply, ← map_pow, Module.algebraMap_end_apply,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]

omit [DecidableEq n] in
theorem cellTrace_finset_sum_smul {β : Type*} (S : Finset β) (a : β → ℂ)
    (k : β → G →₀ Matrix n n ℂ) :
    cellTrace (∑ b ∈ S, a b • k b) = ∑ b ∈ S, a b * cellTrace (k b) := by
  simp [cellTrace, Finsupp.finsetSum_apply, Matrix.trace_sum, Matrix.trace_smul]

end Shift

/-! ### The heat trace of a scalar shift -/

section HeatShift

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] [DecidableEq ι] in
theorem summable_norm_heatTrace (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (k : (ι → ℤ) →₀ Matrix n n ℂ)
    (σ : ℝ) :
    Summable fun N ↦ ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * cellTrace (twistPow θ k N)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    ((summable_exp_mul σ (l1 k)).mul_left
      (Fintype.card n * l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))))
  rw [norm_mul]
  calc ‖(((-σ) ^ N / N ! : ℝ) : ℂ)‖ * ‖cellTrace (twistPow θ k N)‖
      ≤ ‖(((-σ) ^ N / N ! : ℝ) : ℂ)‖ * (Fintype.card n *
          (l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) * l1 k ^ N)) :=
        mul_le_mul_of_nonneg_left ((norm_cellTrace_le _).trans (mul_le_mul_of_nonneg_left
          (l1_twistPow_le θ k N) (Nat.cast_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
/-- **The heat trace of a scalar shift**: `τ(e^{-σ(λ + H)}) = e^{-σλ} τ(e^{-σH})`. -/
theorem heatTrace_add_smul_one (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (lam : ℝ)
    (k : (ι → ℤ) →₀ Matrix n n ℂ) (σ : ℝ) :
    heatTrace θ ((lam : ℂ) • Finsupp.single 0 1 + k) σ =
      (Real.exp (-(σ * lam)) : ℂ) * heatTrace θ k σ := by
  set a : ℕ → ℂ := fun m ↦ (((-(σ * lam)) ^ m / m ! : ℝ) : ℂ) with ha_def
  have ha : HasSum a (Real.exp (-(σ * lam)) : ℂ) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-(σ * lam))
    rw [← Real.exp_eq_exp_ℝ] at h
    exact Complex.hasSum_ofReal.2 h
  have hna : Summable fun m ↦ ‖a m‖ := by
    refine (Real.summable_pow_div_factorial |σ * lam|).congr fun m ↦ ?_
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      Nat.abs_cast]
  have hnb := summable_norm_heatTrace θ k σ
  rw [← ha.tsum_eq, heatTrace, heatTrace,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hna hnb]
  refine tsum_congr fun N ↦ ?_
  rw [twistPow_add_smul_one, cellTrace_finset_sum_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmN
  simp only [a, Nat.add_sub_cancel_left]
  rw [Nat.cast_choose ℂ (Nat.le_add_right m j), Nat.add_sub_cancel_left]
  have h1 : ((m + j)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : ((m)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : ((j)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp
  ring

end HeatShift

/-! ### Uniqueness of the expansion to second order -/

section Unique

theorem eq_zero_of_norm_jet_le {d : Fin 3 → ℂ} {s₀ C : ℝ} (hs₀ : 0 < s₀)
    (h : ∀ s : ℝ, |s| ≤ s₀ → ‖∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * d j‖ ≤ C * |s| ^ 3) :
    d = 0 := by
  have hsum (s : ℝ) : ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * d j = d 0 + s * d 1 + s ^ 2 * d 2 := by
    simp [Fin.sum_univ_three]
  have h0 : d 0 = 0 := by
    have := h 0 (by simp [hs₀.le])
    rw [hsum] at this
    simpa using this
  have hpos : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖d 1 + s * d 2‖ ≤ C * s ^ 2 := by
    intro s hs hss
    have := h s (by rw [abs_of_pos hs]; exact hss)
    rw [hsum, h0, zero_add, abs_of_pos hs] at this
    have e : (s : ℂ) * d 1 + (s : ℂ) ^ 2 * d 2 = (s : ℂ) * (d 1 + s * d 2) := by ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at this
    have : s * ‖d 1 + s * d 2‖ ≤ s * (C * s ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hs
  have hlim : Filter.Tendsto (fun s : ℝ ↦ s * ‖d 2‖ + C * s ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have : Filter.Tendsto (fun s : ℝ ↦ s * ‖d 2‖ + C * s ^ 2) (nhds 0) (nhds 0) := by
      have hc : Continuous fun s : ℝ ↦ s * ‖d 2‖ + C * s ^ 2 := by fun_prop
      simpa using hc.tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖d 1‖ ≤ s * ‖d 2‖ + C * s ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
    have h1 := hpos s hs.1 hs.2.le
    have h2 : ‖d 1‖ ≤ ‖d 1 + s * d 2‖ + ‖(s : ℂ) * d 2‖ := by
      calc ‖d 1‖ = ‖(d 1 + s * d 2) - s * d 2‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1] at h2
    linarith
  have h1 : d 1 = 0 := by
    have := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
    exact norm_le_zero_iff.1 this
  have hlim2 : Filter.Tendsto (fun s : ℝ ↦ C * s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun s : ℝ ↦ C * s) (nhds 0) (nhds 0) := by
      have hc : Continuous fun s : ℝ ↦ C * s := by fun_prop
      simpa using hc.tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  have hev2 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖d 2‖ ≤ C * s := by
    filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
    have := hpos s hs.1 hs.2.le
    rw [h1, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1] at this
    have : s * ‖d 2‖ ≤ s * (C * s) := by nlinarith
    exact le_of_mul_le_mul_left this hs.1
  have h2 : d 2 = 0 := by
    have := le_of_tendsto_of_tendsto tendsto_const_nhds hlim2 hev2
    exact norm_le_zero_iff.1 this
  funext j
  fin_cases j <;> simp [h0, h1, h2]

end Unique

/-! ### Sharp growth of the powers of a kernel jet -/

section Sharp

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] [DecidableEq ι] in
theorem l1_smul_le (z : ℂ) (k : (ι → ℤ) →₀ Matrix n n ℂ) : l1 (z • k) ≤ ‖z‖ * l1 k := by
  classical
  rw [l1_eq_sum_of_subset (Finsupp.support_smul (b := z) (g := k)), l1, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ ↦ by
    rw [Finsupp.smul_apply]
    exact norm_smul_le _ _

omit [Fintype ι] [DecidableEq ι] in
/-- `‖k₀ + s k₁ + s² k₂‖₁ ≤ ‖k₀‖₁ + |s| (‖k₁‖₁ + ‖k₂‖₁)` for `|s| ≤ 1`. -/
theorem l1_eval_le (P : KJet ι n) (s : ℝ) (hs : |s| ≤ 1) :
    l1 (P.eval s) ≤ l1 P.k₀ + |s| * (l1 P.k₁ + l1 P.k₂) := by
  refine (l1_finset_sum_le _ _).trans ?_
  rw [Fin.sum_univ_three]
  have h0 := l1_smul_le ((s : ℂ) ^ ((0 : Fin 3) : ℕ)) (P.comp 0)
  have h1 := l1_smul_le ((s : ℂ) ^ ((1 : Fin 3) : ℕ)) (P.comp 1)
  have h2 := l1_smul_le ((s : ℂ) ^ ((2 : Fin 3) : ℕ)) (P.comp 2)
  simp only [KJet.comp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, norm_one, one_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs] at h0 h1 h2 ⊢
  have hs2 : |s| ^ 2 ≤ |s| := by nlinarith [abs_nonneg s]
  have := l1_nonneg P.k₂
  nlinarith [mul_le_mul_of_nonneg_right hs2 this]

omit [DecidableEq ι] in
/-- **The one-step remainder, sharp in the factor of the remainder**: as
`l1_wconv_sub_eval_le`, with `‖A(s)‖₁` in place of `∑ ‖A_i‖₁`. -/
theorem l1_wconv_sub_eval_le' (Θ : ι → ι → ℝ) (A B : KJet ι n)
    (a b : (ι → ℤ) →₀ Matrix n n ℂ) (s : ℝ) (hs : |s| ≤ 1) (S T : Finset (ι → ℤ))
    (haS : a.support ⊆ S) (hAS : ∀ i, (A.comp i).support ⊆ S) (hbT : b.support ⊆ T)
    (hBT : ∀ j, (B.comp j).support ⊆ T) (Θb : ℝ)
    (hΘ : ∀ v ∈ S, ∀ w ∈ T, |intPhase Θ v w| ≤ Θb) :
    l1 (wconv (phase (s • intPhase Θ)) a b - (KJet.mul (intPhase Θ) A B).eval s) ≤
      l1 (a - A.eval s) * l1 b + l1 (A.eval s) * l1 (b - B.eval s) +
        4 * (1 + Θb) ^ 3 * |s| ^ 3 * ((∑ i, l1 (A.comp i)) * ∑ j, l1 (B.comp j)) := by
  classical
  set E : (ι → ℤ) → (ι → ℤ) → ℂ := fun v w ↦ exp (I * ((s * intPhase Θ v w : ℝ) : ℂ))
  have hph (v w : ι → ℤ) : phase (s • intPhase Θ) v w = E v w := by
    simp only [phase, AddMonoidHom.smul_apply, smul_eq_mul, E]
    rw [mul_comm]
  have hE (v w : ι → ℤ) : ‖E v w‖ = 1 := by
    simp only [E]
    rw [show I * ((s * intPhase Θ v w : ℝ) : ℂ) = ((s * intPhase Θ v w : ℝ) : ℂ) * I by ring,
      norm_exp_ofReal_mul_I]
  set X : (ι → ℤ) → (ι → ℤ) → Matrix n n ℂ := fun v w ↦ E v w • (a v * b w) -
    jetProd s (I * ((s * intPhase Θ v w : ℝ) : ℂ)) (fun i ↦ A.comp i v) (fun j ↦ B.comp j w)
  have hK : ∀ u, (wconv (phase (s • intPhase Θ)) a b - (KJet.mul (intPhase Θ) A B).eval s) u =
      ∑ v ∈ S, ∑ w ∈ T, if v + w = u then X v w else 0 := by
    intro u
    rw [Finsupp.sub_apply, wconv_apply_of_subset _ haS hbT, KJet.mul_eval_apply _ A B s hAS hBT,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs
    · simp only [X, hph]
    · rw [sub_zero]
  have hX (v : ι → ℤ) (hv : v ∈ S) (w : ι → ℤ) (hw : w ∈ T) : ‖X v w‖ ≤
      ‖(a - A.eval s) v‖ * ‖b w‖ + ‖(A.eval s) v‖ * ‖(b - B.eval s) w‖ +
        4 * (1 + Θb) ^ 3 * |s| ^ 3 * ((∑ i, ‖A.comp i v‖) * ∑ j, ‖B.comp j w‖) := by
    have hsplit : X v w = E v w • ((a - A.eval s) v * b w) +
        E v w • ((A.eval s) v * (b - B.eval s) w) +
        (E v w • (jetPoly s (fun i ↦ A.comp i v) * jetPoly s (fun j ↦ B.comp j w)) -
          jetProd s (I * ((s * intPhase Θ v w : ℝ) : ℂ)) (fun i ↦ A.comp i v)
            (fun j ↦ B.comp j w)) := by
      simp only [X, Finsupp.sub_apply, KJet.eval_apply, ← smul_add]
      rw [sub_mul, mul_sub]
      module
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · refine (norm_smul_le _ _).trans ?_
      rw [hE, one_mul]
      exact norm_mul_le _ _
    · refine (norm_smul_le _ _).trans ?_
      rw [hE, one_mul]
      exact norm_mul_le _ _
    · refine (norm_exp_mul_sub_jet_le (intPhase Θ v w) s hs _ _).trans ?_
      have h1 : (1 + |intPhase Θ v w|) ^ 3 ≤ (1 + Θb) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith [hΘ v hv w hw]) 3
      have h2 : 0 ≤ (∑ i, ‖A.comp i v‖) * ∑ j, ‖B.comp j w‖ := by positivity
      have h3 : 0 ≤ |s| ^ 3 := by positivity
      nlinarith [mul_nonneg h3 h2]
  have hsubS : (a - A.eval s).support ⊆ S :=
    Finsupp.support_sub.trans (Finset.union_subset haS (support_eval_subset A s hAS))
  have hsubT : (b - B.eval s).support ⊆ T :=
    Finsupp.support_sub.trans (Finset.union_subset hbT (support_eval_subset B s hBT))
  refine (l1_le_of_apply_eq _ S T X hK).trans ?_
  refine (Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun w hw ↦ hX v hv w hw).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [l1_eq_sum_of_subset hsubS, l1_eq_sum_of_subset hbT, l1_eq_sum_of_subset hsubT,
    l1_eq_sum_of_subset (support_eval_subset A s hAS)]
  have hA : ∑ v ∈ S, ∑ i, ‖A.comp i v‖ = ∑ i, l1 (A.comp i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (l1_eq_sum_of_subset (hAS i)).symm
  have hB : ∑ w ∈ T, ∑ j, ‖B.comp j w‖ = ∑ j, l1 (B.comp j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (l1_eq_sum_of_subset (hBT j)).symm
  rw [hA, hB]

/-- The growth constant `‖k₁‖₁ + ‖k₂‖₁ + ‖Θ‖₁ r² + 1` of a kernel jet with supports of
radius `r`. -/
noncomputable def jetGrowth (Θ : ι → ι → ℝ) (J : KJet ι n) (r : ℕ) : ℝ :=
  l1 J.k₁ + l1 J.k₂ + (∑ a, ∑ b, |Θ a b|) * r * r + 1

omit [DecidableEq ι] in
theorem one_le_jetGrowth (Θ : ι → ι → ℝ) (J : KJet ι n) (r : ℕ) : 1 ≤ jetGrowth Θ J r := by
  have := l1_nonneg J.k₁
  have := l1_nonneg J.k₂
  have : 0 ≤ (∑ a, ∑ b, |Θ a b|) * r * r := by positivity
  unfold jetGrowth
  linarith

omit [DecidableEq ι] in
/-- **The kernels of the powers of a kernel jet grow like `‖k₀‖₁^N`, up to polynomial factors**:
for `1 ≤ A`, `‖k₀‖₁ ≤ A`, `c = ‖δ₀‖₁`, `G = jetGrowth Θ J r`,
`‖(J^N)₀‖₁ ≤ c A^N`, `‖(J^N)₁‖₁ ≤ c G (1+N)² A^N`, `‖(J^N)₂‖₁ ≤ 5 c G² (1+N)⁴ A^N`. -/
theorem l1_pow_comp_le (Θ : ι → ι → ℝ) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : l1 J.k₀ ≤ A) (N : ℕ) :
    l1 ((KJet.pow (intPhase Θ) J N).comp 0) ≤
        l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) * A ^ N ∧
      l1 ((KJet.pow (intPhase Θ) J N).comp 1) ≤
        l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) * jetGrowth Θ J r *
          (1 + N) ^ 2 * A ^ N ∧
      l1 ((KJet.pow (intPhase Θ) J N).comp 2) ≤
        5 * l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) * jetGrowth Θ J r ^ 2 *
          (1 + N) ^ 4 * A ^ N := by
  classical
  obtain ⟨c, hc_def⟩ : ∃ c, c = l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) := ⟨_, rfl⟩
  obtain ⟨G, hG_def⟩ : ∃ G, G = jetGrowth Θ J r := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T, T = (∑ a, ∑ b, |Θ a b|) * r * r := ⟨_, rfl⟩
  rw [← hc_def, ← hG_def]
  have hc : 0 ≤ c := hc_def ▸ l1_nonneg _
  have hG1 : 1 ≤ G := hG_def ▸ one_le_jetGrowth Θ J r
  have hT : 0 ≤ T := by rw [hT_def]; positivity
  have hK1G : l1 J.k₁ ≤ G := by
    rw [hG_def, jetGrowth]; linarith [l1_nonneg J.k₂, hT_def ▸ hT]
  have hK2G : l1 J.k₂ ≤ G := by
    rw [hG_def, jetGrowth]; linarith [l1_nonneg J.k₁, hT_def ▸ hT]
  have hTG : T ≤ G := by
    rw [hG_def, jetGrowth, ← hT_def]; linarith [l1_nonneg J.k₁, l1_nonneg J.k₂]
  have hA0 : 0 ≤ A := by linarith
  have hθ (N : ℕ) (i j : Fin 3) (v : ι → ℤ) (hv : v ∈ (J.comp i).support) (w : ι → ℤ)
      (hw : w ∈ ((KJet.pow (intPhase Θ) J N).comp j).support) :
      |intPhase Θ v w| ≤ T * N := by
    have := norm_le_of_rad Θ (hJ i v hv) (rad_pow_comp_le _ J hJ N j w hw)
    rw [hT_def]
    push_cast at this
    linarith
  have hw1 (k l : (ι → ℤ) →₀ Matrix n n ℂ) : l1 (wconv 1 k l) ≤ l1 k * l1 l := by
    have := l1_wconv_le 1 k l 1 fun _ _ _ _ ↦ by simp
    linarith
  have hwθ (N : ℕ) (i j : Fin 3) : l1 (wconv (fun v w ↦ I * (intPhase Θ v w : ℂ)) (J.comp i)
      ((KJet.pow (intPhase Θ) J N).comp j)) ≤
        T * N * (l1 (J.comp i) * l1 ((KJet.pow (intPhase Θ) J N).comp j)) :=
    l1_wconv_le _ _ _ _ fun v hv w hw ↦ by
      rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hθ N i j v hv w hw
  have hwθ2 (N : ℕ) : l1 (wconv (fun v w ↦ -(intPhase Θ v w : ℂ) ^ 2 / 2) (J.comp 0)
      ((KJet.pow (intPhase Θ) J N).comp 0)) ≤
        (T * N) ^ 2 * (l1 (J.comp 0) * l1 ((KJet.pow (intPhase Θ) J N).comp 0)) :=
    l1_wconv_le _ _ _ _ fun v hv w hw ↦ by
      rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
      have h := hθ N 0 0 v hv w hw
      have h' : |intPhase Θ v w| ^ 2 ≤ (T * N) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      have : (0 : ℝ) ≤ |intPhase Θ v w| ^ 2 := by positivity
      linarith
  induction N with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [KJet.pow, KJet.one, KJet.comp, hc_def]
    · simp only [KJet.pow, KJet.one, KJet.comp, Fin.isValue, Matrix.cons_val_one,
        CharP.cast_eq_zero, add_zero, one_pow, mul_one, pow_zero]
      simp only [l1]
      positivity
    · simp only [KJet.pow, KJet.one, KJet.comp, Fin.isValue, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, CharP.cast_eq_zero, add_zero, one_pow, mul_one,
        pow_zero]
      simp only [l1, Finsupp.support_zero]
      positivity
  | succ N ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    obtain ⟨p0, hp0_def⟩ : ∃ x, x = l1 ((KJet.pow (intPhase Θ) J N).comp 0) := ⟨_, rfl⟩
    obtain ⟨p1, hp1_def⟩ : ∃ x, x = l1 ((KJet.pow (intPhase Θ) J N).comp 1) := ⟨_, rfl⟩
    obtain ⟨p2, hp2_def⟩ : ∃ x, x = l1 ((KJet.pow (intPhase Θ) J N).comp 2) := ⟨_, rfl⟩
    rw [← hp0_def] at i0
    rw [← hp1_def] at i1
    rw [← hp2_def] at i2
    have hp0 : 0 ≤ p0 := hp0_def ▸ l1_nonneg _
    have hp1 : 0 ≤ p1 := hp1_def ▸ l1_nonneg _
    have hp2 : 0 ≤ p2 := hp2_def ▸ l1_nonneg _
    obtain ⟨X, hX_def⟩ : ∃ X, X = c * A ^ N := ⟨_, rfl⟩
    have hX : 0 ≤ X := by rw [hX_def]; positivity
    rw [← hX_def] at i0
    have i1' : p1 ≤ G * (1 + N) ^ 2 * X := by rw [hX_def]; linarith [i1]
    have i2' : p2 ≤ 5 * G ^ 2 * (1 + N) ^ 4 * X := by rw [hX_def]; linarith [i2]
    have hXA : c * A ^ (N + 1) = A * X := by rw [hX_def, pow_succ]; ring
    have hJ0 : l1 (J.comp 0) = l1 J.k₀ := rfl
    have hJ1 : l1 (J.comp 1) = l1 J.k₁ := rfl
    have hJ2 : l1 (J.comp 2) = l1 J.k₂ := rfl
    have hP0 : l1 ((KJet.pow (intPhase Θ) J N).comp 0) = p0 := hp0_def.symm
    have hP1 : l1 ((KJet.pow (intPhase Θ) J N).comp 1) = p1 := hp1_def.symm
    have hP2 : l1 ((KJet.pow (intPhase Θ) J N).comp 2) = p2 := hp2_def.symm
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hc0 : (KJet.pow (intPhase Θ) J (N + 1)).comp 0 =
        wconv 1 (J.comp 0) ((KJet.pow (intPhase Θ) J N).comp 0) := rfl
    have hc1 : (KJet.pow (intPhase Θ) J (N + 1)).comp 1 =
        wconv 1 (J.comp 0) ((KJet.pow (intPhase Θ) J N).comp 1) +
          wconv 1 (J.comp 1) ((KJet.pow (intPhase Θ) J N).comp 0) +
          wconv (fun v w ↦ I * (intPhase Θ v w : ℂ)) (J.comp 0)
            ((KJet.pow (intPhase Θ) J N).comp 0) := rfl
    have hc2 : (KJet.pow (intPhase Θ) J (N + 1)).comp 2 =
        wconv 1 (J.comp 0) ((KJet.pow (intPhase Θ) J N).comp 2) +
          wconv 1 (J.comp 1) ((KJet.pow (intPhase Θ) J N).comp 1) +
          wconv 1 (J.comp 2) ((KJet.pow (intPhase Θ) J N).comp 0) +
          wconv (fun v w ↦ I * (intPhase Θ v w : ℂ)) (J.comp 0)
            ((KJet.pow (intPhase Θ) J N).comp 1) +
          wconv (fun v w ↦ I * (intPhase Θ v w : ℂ)) (J.comp 1)
            ((KJet.pow (intPhase Θ) J N).comp 0) +
          wconv (fun v w ↦ -(intPhase Θ v w : ℂ) ^ 2 / 2) (J.comp 0)
            ((KJet.pow (intPhase Θ) J N).comp 0) := rfl
    have a0 : l1 J.k₀ * p0 ≤ A * X := mul_le_mul hA i0 hp0 hA0
    refine ⟨?_, ?_, ?_⟩
    · rw [hc0, hXA]
      refine (hw1 _ _).trans ?_
      rw [hJ0, hP0]
      exact a0
    · rw [hc1, show c * G * (1 + ((N + 1 : ℕ) : ℝ)) ^ 2 * A ^ (N + 1) =
          G * (1 + (N + 1)) ^ 2 * (A * X) by rw [hX_def]; push_cast; ring]
      refine (l1_add_le _ _).trans ?_
      refine (add_le_add (l1_add_le _ _) (hwθ N 0 0)).trans ?_
      refine (add_le_add (add_le_add (hw1 _ _) (hw1 _ _)) le_rfl).trans ?_
      rw [hJ0, hJ1, hP0, hP1]
      have hG0 : 0 ≤ G := by linarith
      have e1 : l1 J.k₀ * p1 ≤ A * (G * (1 + N) ^ 2 * X) := mul_le_mul hA i1' hp1 hA0
      have e2 : l1 J.k₁ * p0 ≤ G * (A * X) :=
        (mul_le_mul hK1G i0 hp0 hG0).trans
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX hA1) hG0)
      have e3 : T * N * (l1 J.k₀ * p0) ≤ G * N * (A * X) := by
        have h1 : T * N ≤ G * N := mul_le_mul_of_nonneg_right hTG hN0
        exact mul_le_mul h1 a0 (mul_nonneg (l1_nonneg _) hp0) (by positivity)
      have key : (1 + (N : ℝ)) ^ 2 + 1 + N ≤ (1 + (N + 1)) ^ 2 := by
        have : (1 + ((N : ℝ) + 1)) ^ 2 - ((1 + N) ^ 2 + 1 + N) = 2 + N := by ring
        linarith
      have hGAX : 0 ≤ G * (A * X) := by positivity
      calc l1 J.k₀ * p1 + l1 J.k₁ * p0 + T * N * (l1 J.k₀ * p0)
          ≤ A * (G * (1 + N) ^ 2 * X) + G * (A * X) + G * N * (A * X) := by linarith
        _ = G * (A * X) * ((1 + N) ^ 2 + 1 + N) := by ring
        _ ≤ G * (A * X) * (1 + (N + 1)) ^ 2 := mul_le_mul_of_nonneg_left key hGAX
        _ = G * (1 + (N + 1)) ^ 2 * (A * X) := by ring
    · rw [hc2, show 5 * c * G ^ 2 * (1 + ((N + 1 : ℕ) : ℝ)) ^ 4 * A ^ (N + 1) =
          5 * G ^ 2 * (1 + (N + 1)) ^ 4 * (A * X) by rw [hX_def]; push_cast; ring]
      refine (l1_add₆_le _ _ _ _ _ _).trans ?_
      refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hw1 _ _)
        (hw1 _ _)) (hw1 _ _)) (hwθ N 0 1)) (hwθ N 1 0)) (hwθ2 N)).trans ?_
      rw [hJ0, hJ1, hJ2, hP0, hP1, hP2]
      have hG0 : 0 ≤ G := by linarith
      have hGG : G ≤ G ^ 2 := le_self_pow₀ hG1 two_ne_zero
      have hXAX : X ≤ A * X := le_mul_of_one_le_left hX hA1
      have hY : 0 ≤ G ^ 2 * (A * X) := by positivity
      have hN1 : 1 ≤ 1 + (N : ℝ) := by linarith
      have hN3 : 1 ≤ (1 + (N : ℝ)) ^ 3 := one_le_pow₀ hN1
      have hN23 : (1 + (N : ℝ)) ^ 2 ≤ (1 + (N : ℝ)) ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
      have hNN3 : (N : ℝ) ≤ (1 + (N : ℝ)) ^ 3 := by
        have : (1 + (N : ℝ)) ^ 3 - N = 1 + 2 * N + 3 * N ^ 2 + N ^ 3 := by ring
        have : 0 ≤ 1 + 2 * (N : ℝ) + 3 * N ^ 2 + N ^ 3 := by positivity
        linarith
      have hN2N3 : (N : ℝ) ^ 2 ≤ (1 + (N : ℝ)) ^ 3 := by
        have : (1 + (N : ℝ)) ^ 3 - N ^ 2 = 1 + 3 * N + 2 * N ^ 2 + N ^ 3 := by ring
        have : 0 ≤ 1 + 3 * (N : ℝ) + 2 * N ^ 2 + N ^ 3 := by positivity
        linarith
      have hNsq3 : (N : ℝ) * (1 + N) ^ 2 ≤ (1 + (N : ℝ)) ^ 3 := by
        have : (1 + (N : ℝ)) ^ 3 - N * (1 + N) ^ 2 = (1 + N) ^ 2 := by ring
        have : 0 ≤ (1 + (N : ℝ)) ^ 2 := by positivity
        linarith
      have f1 : l1 J.k₀ * p2 ≤ A * (5 * G ^ 2 * (1 + N) ^ 4 * X) := mul_le_mul hA i2' hp2 hA0
      have f2 : l1 J.k₁ * p1 ≤ G ^ 2 * (A * X) * (1 + N) ^ 3 := by
        have g1 : l1 J.k₁ * p1 ≤ G * (G * (1 + N) ^ 2 * X) := mul_le_mul hK1G i1' hp1 hG0
        have g2 : G * (G * (1 + N) ^ 2 * X) = G ^ 2 * X * (1 + N) ^ 2 := by ring
        have g3 : G ^ 2 * X ≤ G ^ 2 * (A * X) := mul_le_mul_of_nonneg_left hXAX (by positivity)
        rw [g2] at g1
        exact g1.trans (mul_le_mul g3 hN23 (by positivity) hY)
      have f3 : l1 J.k₂ * p0 ≤ G ^ 2 * (A * X) * (1 + N) ^ 3 := by
        have g1 : l1 J.k₂ * p0 ≤ G * X := mul_le_mul hK2G i0 hp0 hG0
        have g2 : G * X ≤ G ^ 2 * (A * X) := mul_le_mul hGG hXAX hX (by positivity)
        have g3 : G ^ 2 * (A * X) ≤ G ^ 2 * (A * X) * (1 + N) ^ 3 :=
          le_mul_of_one_le_right hY hN3
        linarith
      have f4 : T * N * (l1 J.k₀ * p1) ≤ G ^ 2 * (A * X) * (1 + N) ^ 3 := by
        have g1 : l1 J.k₀ * p1 ≤ A * (G * (1 + N) ^ 2 * X) := mul_le_mul hA i1' hp1 hA0
        have g2 : T * N ≤ G * N := mul_le_mul_of_nonneg_right hTG hN0
        have g3 : T * N * (l1 J.k₀ * p1) ≤ G * N * (A * (G * (1 + N) ^ 2 * X)) :=
          mul_le_mul g2 g1 (mul_nonneg (l1_nonneg _) hp1) (by positivity)
        have g4 : G * N * (A * (G * (1 + N) ^ 2 * X)) = G ^ 2 * (A * X) * (N * (1 + N) ^ 2) := by
          ring
        rw [g4] at g3
        exact g3.trans (mul_le_mul_of_nonneg_left hNsq3 hY)
      have f5 : T * N * (l1 J.k₁ * p0) ≤ G ^ 2 * (A * X) * (1 + N) ^ 3 := by
        have g1 : l1 J.k₁ * p0 ≤ G * X := mul_le_mul hK1G i0 hp0 hG0
        have g2 : T * N ≤ G * N := mul_le_mul_of_nonneg_right hTG hN0
        have g3 : T * N * (l1 J.k₁ * p0) ≤ G * N * (G * X) :=
          mul_le_mul g2 g1 (mul_nonneg (l1_nonneg _) hp0) (by positivity)
        have g4 : G * N * (G * X) = G ^ 2 * X * N := by ring
        have g5 : G ^ 2 * X * N ≤ G ^ 2 * (A * X) * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXAX (by positivity)) hN0
        rw [g4] at g3
        exact g3.trans (g5.trans (mul_le_mul_of_nonneg_left hNN3 hY))
      have f6 : (T * N) ^ 2 * (l1 J.k₀ * p0) ≤ G ^ 2 * (A * X) * (1 + N) ^ 3 := by
        have g2 : (T * N) ^ 2 ≤ G ^ 2 * N ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT hTG 2) (by positivity)
        have g3 : (T * N) ^ 2 * (l1 J.k₀ * p0) ≤ G ^ 2 * N ^ 2 * (A * X) :=
          mul_le_mul g2 a0 (mul_nonneg (l1_nonneg _) hp0) (by positivity)
        have g4 : G ^ 2 * N ^ 2 * (A * X) = G ^ 2 * (A * X) * N ^ 2 := by ring
        rw [g4] at g3
        exact g3.trans (mul_le_mul_of_nonneg_left hN2N3 hY)
      have key : (1 + (N : ℝ)) ^ 4 + (1 + N) ^ 3 ≤ (1 + (N + 1)) ^ 4 := by
        have : (1 + ((N : ℝ) + 1)) ^ 4 - ((1 + N) ^ 4 + (1 + N) ^ 3) =
            3 * (1 + N) ^ 3 + 6 * (1 + N) ^ 2 + 4 * (1 + N) + 1 := by ring
        have : 0 ≤ 3 * (1 + (N : ℝ)) ^ 3 + 6 * (1 + N) ^ 2 + 4 * (1 + N) + 1 := by positivity
        linarith
      calc l1 J.k₀ * p2 + l1 J.k₁ * p1 + l1 J.k₂ * p0 + T * N * (l1 J.k₀ * p1) +
            T * N * (l1 J.k₁ * p0) + (T * N) ^ 2 * (l1 J.k₀ * p0)
          ≤ A * (5 * G ^ 2 * (1 + N) ^ 4 * X) + 5 * (G ^ 2 * (A * X) * (1 + N) ^ 3) := by
            linarith
        _ = 5 * (G ^ 2 * (A * X)) * ((1 + N) ^ 4 + (1 + N) ^ 3) := by ring
        _ ≤ 5 * (G ^ 2 * (A * X)) * (1 + (N + 1)) ^ 4 :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = 5 * G ^ 2 * (1 + (N + 1)) ^ 4 * (A * X) := by ring

/-- The remainder constant `c B + 28 (1 + ‖Θ‖₁ r²)³ (∑ ‖k_i‖₁) c G²` of the powers of a family
with a kernel jet (`c = ‖δ₀‖₁`, `G = jetGrowth Θ J r`). -/
noncomputable def jetRem (Θ : ι → ι → ℝ) (J : KJet ι n) (r : ℕ) (B : ℝ) : ℝ :=
  l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) * B +
    28 * (1 + (∑ a, ∑ b, |Θ a b|) * r * r) ^ 3 * (∑ i, l1 (J.comp i)) *
      l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) * jetGrowth Θ J r ^ 2

omit [DecidableEq ι] in
theorem jetRem_nonneg (Θ : ι → ι → ℝ) (J : KJet ι n) (r : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ jetRem Θ J r B := by
  have hc := l1_nonneg (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))
  have hK : 0 ≤ ∑ i, l1 (J.comp i) := Finset.sum_nonneg fun i _ ↦ l1_nonneg _
  have hT : 0 ≤ (∑ a, ∑ b, |Θ a b|) * r * r :=
    mul_nonneg (mul_nonneg (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      abs_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hT3 : 0 ≤ (1 + (∑ a, ∑ b, |Θ a b|) * r * r) ^ 3 := pow_nonneg (by linarith) 3
  have hG : 0 ≤ jetGrowth Θ J r ^ 2 := sq_nonneg _
  unfold jetRem
  exact add_nonneg (mul_nonneg hc hB) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (by norm_num) hT3) hK) hc) hG)

omit [DecidableEq ι] in
/-- `∑_j ‖(J^N)_j‖₁ ≤ 7 c G² (1+N)⁴ A^N`. -/
theorem sum_l1_pow_comp_le (Θ : ι → ι → ℝ) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : l1 J.k₀ ≤ A) (N : ℕ) :
    ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j) ≤
      7 * l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) * jetGrowth Θ J r ^ 2 *
        (1 + N) ^ 4 * A ^ N := by
  obtain ⟨i0, i1, i2⟩ := l1_pow_comp_le Θ J hJ hA1 hA N
  obtain ⟨c, hc_def⟩ : ∃ c, c = l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) := ⟨_, rfl⟩
  obtain ⟨G, hG_def⟩ : ∃ G, G = jetGrowth Θ J r := ⟨_, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ P, P = (1 + (N : ℝ)) := ⟨_, rfl⟩
  obtain ⟨W, hW_def⟩ : ∃ W, W = A ^ N := ⟨_, rfl⟩
  rw [← hc_def, ← hW_def] at i0
  rw [← hc_def, ← hP_def, ← hW_def, ← hG_def] at i1 i2
  rw [← hc_def, ← hP_def, ← hW_def, ← hG_def]
  have hc : 0 ≤ c := hc_def ▸ l1_nonneg _
  have hG1 : 1 ≤ G := hG_def ▸ one_le_jetGrowth Θ J r
  have hP1 : 1 ≤ P := by rw [hP_def]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hW : 0 ≤ W := by rw [hW_def]; exact pow_nonneg (by linarith) N
  have hP24 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP4 : 1 ≤ P ^ 4 := one_le_pow₀ hP1
  have hGG : G ≤ G ^ 2 := le_self_pow₀ hG1 two_ne_zero
  have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG1
  obtain ⟨Y, hY_def⟩ : ∃ Y, Y = c * W * (G ^ 2 * P ^ 4) := ⟨_, rfl⟩
  have hcW : 0 ≤ c * W := mul_nonneg hc hW
  have t0 : c * W ≤ Y := by
    rw [hY_def]; exact le_mul_of_one_le_right hcW (one_le_mul_of_one_le_of_one_le hG2 hP4)
  have t1 : c * G * P ^ 2 * W ≤ Y := by
    have : c * G * P ^ 2 * W = c * W * (G * P ^ 2) := by ring
    rw [this, hY_def]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hGG hP24 (by positivity) (by positivity)) hcW
  have t2 : 5 * c * G ^ 2 * P ^ 4 * W = 5 * Y := by rw [hY_def]; ring
  have t4 : 7 * c * G ^ 2 * P ^ 4 * W = 7 * Y := by rw [hY_def]; ring
  rw [Fin.sum_univ_three, t4]
  linarith

omit [DecidableEq ι] in
theorem one_add_pow_eight_add_le (N : ℕ) :
    (1 + (N : ℝ)) ^ 8 + (1 + N) ^ 7 ≤ (1 + ((N + 1 : ℕ) : ℝ)) ^ 8 := by
  push_cast
  have h1 : (1 + (N : ℝ)) ^ 7 * (1 + N + 1) = (1 + N) ^ 8 + (1 + N) ^ 7 := by ring
  have h2 : (1 + (N : ℝ)) ^ 7 * (1 + N + 1) ≤ (1 + (N + 1)) ^ 7 * (1 + (N + 1)) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 7) (by linarith)
      (by positivity) (by positivity)
  have h3 : (1 + ((N : ℝ) + 1)) ^ 7 * (1 + (N + 1)) = (1 + (N + 1)) ^ 8 := by ring
  linarith

omit [DecidableEq ι] in
/-- **The cubic remainder of the twisted powers, sharp in the growth**: for `1 ≤ A`,
`‖k₀‖₁ ≤ A` and `ρ = A + (‖k₁‖₁ + ‖k₂‖₁ + B)|s|`,
`‖h(s)^{⋆N} - (J^N)(s)‖₁ ≤ jetRem Θ J r B (1+N)⁸ ρ^N |s|³`. -/
theorem l1_twistPow_sub_eval_le' (Θ : ι → ι → ℝ) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {A B : ℝ} (hA1 : 1 ≤ A)
    (hA : l1 J.k₀ ≤ A) (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3)
    (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    l1 (twistPow (s • intPhase Θ) (h s) N - (KJet.pow (intPhase Θ) J N).eval s) ≤
      jetRem Θ J r B * (1 + N) ^ 8 * (A + (l1 J.k₁ + l1 J.k₂ + B) * |s|) ^ N * |s| ^ 3 := by
  classical
  have hB0 : 0 ≤ B := by
    have := (l1_nonneg _).trans (hB 1 (by simp))
    simpa using this
  obtain ⟨c, hc_def⟩ : ∃ c, c = l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) := ⟨_, rfl⟩
  obtain ⟨G, hG_def⟩ : ∃ G, G = jetGrowth Θ J r := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T, T = (∑ a, ∑ b, |Θ a b|) * r * r := ⟨_, rfl⟩
  obtain ⟨K, hK_def⟩ : ∃ K, K = ∑ i, l1 (J.comp i) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = A + (l1 J.k₁ + l1 J.k₂ + B) * |s| := ⟨_, rfl⟩
  obtain ⟨F, hF_def⟩ : ∃ F, F = jetRem Θ J r B := ⟨_, rfl⟩
  rw [← hρ_def, ← hF_def]
  have hc : 0 ≤ c := hc_def ▸ l1_nonneg _
  have hG1 : 1 ≤ G := hG_def ▸ one_le_jetGrowth Θ J r
  have hT : 0 ≤ T := by rw [hT_def]; positivity
  have hK : 0 ≤ K := by rw [hK_def]; exact Finset.sum_nonneg fun i _ ↦ l1_nonneg _
  have hF : F = c * B + 28 * (1 + T) ^ 3 * K * c * G ^ 2 := by
    rw [hF_def, jetRem, hc_def, hG_def, hT_def, hK_def]
  have hF0 : 0 ≤ F := hF_def ▸ jetRem_nonneg Θ J r hB0
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hK₁ := l1_nonneg J.k₁
  have hK₂ := l1_nonneg J.k₂
  have hρA : A ≤ ρ := by rw [hρ_def]; nlinarith
  have hρ1 : 1 ≤ ρ := hA1.trans hρA
  have hρ0 : 0 ≤ ρ := by linarith
  have hs3 : |s| ^ 3 ≤ |s| := by
    have : |s| ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hev : l1 (J.eval s) ≤ ρ := by
    refine (l1_eval_le J s hs).trans ?_
    rw [hρ_def]
    nlinarith
  have hh : l1 (h s) ≤ ρ := by
    have e : h s = (h s - J.eval s) + J.eval s := by abel
    rw [e]
    refine (l1_add_le _ _).trans ?_
    have := hB s hs
    rw [hρ_def]
    nlinarith [l1_eval_le J s hs]
  have hTw (N : ℕ) : l1 (twistPow (s • intPhase Θ) (h s) N) ≤ c * ρ ^ N :=
    (l1_twistPow_le _ _ N).trans (hc_def ▸ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (l1_nonneg _) hh N) (hc_def ▸ hc))
  have hcomp (N : ℕ) : ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j) ≤
      7 * c * G ^ 2 * (1 + N) ^ 4 * ρ ^ N := by
    have h1 := sum_l1_pow_comp_le Θ J hJ hA1 hA N
    rw [← hc_def, ← hG_def] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hρA N) ?_)
    have := sq_nonneg G
    have : (0 : ℝ) ≤ (1 + N) ^ 4 := by positivity
    positivity
  induction N with
  | zero =>
    simp only [twistPow, KJet.pow, one_eval, sub_self]
    simp only [l1, Finsupp.support_zero, Finset.sum_empty, CharP.cast_eq_zero, add_zero,
      one_pow, mul_one, pow_zero]
    positivity
  | succ N ih =>
    have hrT := rad_twistPow_le (s • intPhase Θ) (h s) (hsupp s hs) N
    have hrP := rad_pow_comp_le (intPhase Θ) J hJ N
    set S : Finset (ι → ℤ) :=
      (h s).support ∪ Finset.univ.biUnion fun i ↦ (J.comp i).support
    set U : Finset (ι → ℤ) := (twistPow (s • intPhase Θ) (h s) N).support ∪
      Finset.univ.biUnion fun j ↦ ((KJet.pow (intPhase Θ) J N).comp j).support
    have hS : ∀ v ∈ S, rad v ≤ r := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · exact hsupp s hs v hv
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hv
        exact hJ i v hi
    have hU : ∀ w ∈ U, rad w ≤ N * r := by
      intro w hw
      rcases Finset.mem_union.1 hw with hw | hw
      · exact hrT w hw
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hw
        exact hrP j w hj
    have hSJ : ∀ i, (J.comp i).support ⊆ S := fun i ↦
      (Finset.subset_biUnion_of_mem (fun i ↦ (J.comp i).support) (Finset.mem_univ i)).trans
        Finset.subset_union_right
    have hUP : ∀ j, ((KJet.pow (intPhase Θ) J N).comp j).support ⊆ U := fun j ↦
      (Finset.subset_biUnion_of_mem (fun j ↦ ((KJet.pow (intPhase Θ) J N).comp j).support)
        (Finset.mem_univ j)).trans Finset.subset_union_right
    have hΘ : ∀ v ∈ S, ∀ w ∈ U, |intPhase Θ v w| ≤ T * N := by
      intro v hv w hw
      have := norm_le_of_rad Θ (hS v hv) (hU w hw)
      rw [hT_def]
      push_cast at this
      linarith
    have step := l1_wconv_sub_eval_le' Θ J (KJet.pow (intPhase Θ) J N) (h s)
      (twistPow (s • intPhase Θ) (h s) N) s hs S U Finset.subset_union_left hSJ
      Finset.subset_union_left hUP (T * N) hΘ
    have hlhs : twistPow (s • intPhase Θ) (h s) (N + 1) -
        (KJet.pow (intPhase Θ) J (N + 1)).eval s =
        wconv (phase (s • intPhase Θ)) (h s) (twistPow (s • intPhase Θ) (h s) N) -
          (KJet.mul (intPhase Θ) J (KJet.pow (intPhase Θ) J N)).eval s := rfl
    rw [hlhs]
    refine step.trans ?_
    obtain ⟨R, hR_def⟩ : ∃ R, R = l1 (twistPow (s • intPhase Θ) (h s) N -
        (KJet.pow (intPhase Θ) J N).eval s) := ⟨_, rfl⟩
    rw [← hR_def]
    have hR : R ≤ F * (1 + N) ^ 8 * ρ ^ N * |s| ^ 3 := hR_def ▸ ih
    have hR0 : 0 ≤ R := hR_def ▸ l1_nonneg _
    obtain ⟨Z, hZ_def⟩ : ∃ Z, Z = ρ ^ N * |s| ^ 3 := ⟨_, rfl⟩
    have hZ : 0 ≤ Z := by rw [hZ_def]; positivity
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hN1 : 1 ≤ 1 + (N : ℝ) := by linarith
    have hN7 : 1 ≤ (1 + (N : ℝ)) ^ 7 := one_le_pow₀ hN1
    -- the three terms
    have t1 : l1 (h s - J.eval s) * l1 (twistPow (s • intPhase Θ) (h s) N) ≤
        c * B * (1 + N) ^ 7 * (ρ * Z) := by
      have a1 := mul_le_mul (hB s hs) (hTw N) (l1_nonneg _) (by positivity)
      have a2 : B * |s| ^ 3 * (c * ρ ^ N) = c * B * Z := by rw [hZ_def]; ring
      have a3 : c * B * Z ≤ c * B * (1 + N) ^ 7 * (ρ * Z) := by
        have : Z ≤ (1 + N) ^ 7 * (ρ * Z) := by
          calc Z ≤ ρ * Z := le_mul_of_one_le_left hZ hρ1
            _ ≤ (1 + N) ^ 7 * (ρ * Z) := le_mul_of_one_le_left (by positivity) hN7
        have := mul_le_mul_of_nonneg_left this (mul_nonneg hc hB0)
        linarith [this]
      linarith
    have t2 : l1 (J.eval s) * R ≤ F * (1 + N) ^ 8 * (ρ * Z) := by
      have := mul_le_mul hev hR hR0 hρ0
      rw [hZ_def]
      linarith [this, show ρ * (F * (1 + N) ^ 8 * ρ ^ N * |s| ^ 3) =
        F * (1 + N) ^ 8 * (ρ * (ρ ^ N * |s| ^ 3)) by ring]
    have t3 : 4 * (1 + T * N) ^ 3 * |s| ^ 3 * ((∑ i, l1 (J.comp i)) *
        ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j)) ≤
        28 * (1 + T) ^ 3 * K * c * G ^ 2 * (1 + N) ^ 7 * (ρ * Z) := by
      rw [← hK_def]
      have b1 : (1 + T * N) ^ 3 ≤ (1 + T) ^ 3 * (1 + N) ^ 3 := by
        rw [← mul_pow]
        have e : (1 + T) * (1 + N) = 1 + T * N + T + N := by ring
        exact pow_le_pow_left₀ (by positivity) (by rw [e]; linarith) 3
      have b2 : K * ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j) ≤
          K * (7 * c * G ^ 2 * (1 + N) ^ 4 * ρ ^ N) := mul_le_mul_of_nonneg_left (hcomp N) hK
      have b3 : 4 * (1 + T * N) ^ 3 * |s| ^ 3 * (K * ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j))
          ≤ 4 * ((1 + T) ^ 3 * (1 + N) ^ 3) * |s| ^ 3 *
            (K * (7 * c * G ^ 2 * (1 + N) ^ 4 * ρ ^ N)) := by
        have hsum0 : 0 ≤ K * ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j) :=
          mul_nonneg hK (Finset.sum_nonneg fun j _ ↦ l1_nonneg _)
        have q1 := mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 4)
        have q2 := mul_le_mul_of_nonneg_right q1 (by positivity : (0 : ℝ) ≤ |s| ^ 3)
        exact mul_le_mul q2 b2 hsum0 (by positivity)
      have b4 : 4 * ((1 + T) ^ 3 * (1 + N) ^ 3) * |s| ^ 3 *
          (K * (7 * c * G ^ 2 * (1 + N) ^ 4 * ρ ^ N)) =
          28 * (1 + T) ^ 3 * K * c * G ^ 2 * (1 + N) ^ 7 * Z := by
        rw [hZ_def]; ring
      have b5 : 28 * (1 + T) ^ 3 * K * c * G ^ 2 * (1 + N) ^ 7 * Z ≤
          28 * (1 + T) ^ 3 * K * c * G ^ 2 * (1 + N) ^ 7 * (ρ * Z) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hZ hρ1) (by positivity)
      linarith
    have key := one_add_pow_eight_add_le N
    have hfin : F * (1 + ((N + 1 : ℕ) : ℝ)) ^ 8 * ρ ^ (N + 1) * |s| ^ 3 =
        F * (1 + ((N + 1 : ℕ) : ℝ)) ^ 8 * (ρ * Z) := by
      rw [hZ_def, pow_succ]; ring
    rw [hfin]
    obtain ⟨P7, hP7⟩ : ∃ x, x = (1 + (N : ℝ)) ^ 7 := ⟨_, rfl⟩
    obtain ⟨P8, hP8⟩ : ∃ x, x = (1 + (N : ℝ)) ^ 8 := ⟨_, rfl⟩
    obtain ⟨Q8, hQ8⟩ : ∃ x, x = (1 + ((N + 1 : ℕ) : ℝ)) ^ 8 := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ x, x = ρ * Z := ⟨_, rfl⟩
    rw [← hP7, ← hW] at t1 t3
    rw [← hP8, ← hW] at t2
    rw [← hP7, ← hP8, ← hQ8] at key
    rw [← hQ8, ← hW]
    have hW0 : 0 ≤ W := by rw [hW]; exact mul_nonneg hρ0 hZ
    have hsum : c * B * P7 * W + 28 * (1 + T) ^ 3 * K * c * G ^ 2 * P7 * W = F * P7 * W := by
      rw [hF]; ring
    have hk : F * (P8 + P7) * W ≤ F * Q8 * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key hF0) hW0
    have e : F * (P8 + P7) * W = F * P8 * W + F * P7 * W := by ring
    linarith

end Sharp

/-! ### Exponential series with polynomial weights -/

section Series

/-- `(1+N)^q ≤ q!/(log η)^q η^{N+1}` for `η > 1`. -/
theorem one_add_pow_le (q : ℕ) {η : ℝ} (hη : 1 < η) (N : ℕ) :
    (1 + (N : ℝ)) ^ q ≤ q ! / Real.log η ^ q * η ^ (N + 1) := by
  have hx : 0 < Real.log η := Real.log_pos hη
  have h := Real.pow_div_factorial_le_exp (Real.log η * (1 + N)) (mul_nonneg hx.le
    (by positivity : (0 : ℝ) ≤ 1 + N)) q
  have he : Real.exp (Real.log η * (1 + N)) = η ^ (N + 1) := by
    rw [show Real.log η * (1 + N) = ((N + 1 : ℕ) : ℝ) * Real.log η by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [he, mul_pow, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [h]

theorem hasSum_exp_sub_one (y : ℝ) :
    HasSum (fun N : ℕ ↦ y ^ N / (N ! : ℝ) - if N = 0 then 1 else 0) (Real.exp y - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp y
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.sub (hasSum_ite_eq 0 1)

theorem exp_sub_one_le (y : ℝ) : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  rw [Real.exp_neg] at h
  have hp := Real.exp_pos y
  have : (1 - y) * Real.exp y ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h hp.le
    rwa [inv_mul_cancel₀ hp.ne', show (-y + 1) = 1 - y by ring] at this
  nlinarith

/-- **The exponential series with polynomial weights and no constant term**: if `t 0 = 0` and
`‖t N‖ ≤ D (1+N)^q R^N`, then for `η > 1`
`‖∑_N (-σ)^N/N! t N‖ ≤ D q!/(log η)^q η · |σ| R η e^{|σ| R η}`. -/
theorem norm_tsum_heat_le {t : ℕ → ℂ} {D R η : ℝ} {q : ℕ} (hR : 0 ≤ R) (hη : 1 < η)
    (ht0 : t 0 = 0) (ht : ∀ N, ‖t N‖ ≤ D * (1 + N) ^ q * R ^ N) (σ : ℝ) :
    Summable (fun N ↦ (((-σ) ^ N / N ! : ℝ) : ℂ) * t N) ∧
      ‖∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ ≤
        D * (q ! / Real.log η ^ q * η) * (|σ| * R * η * Real.exp (|σ| * R * η)) := by
  have hD : 0 ≤ D := by
    have := (norm_nonneg _).trans (ht 0)
    simpa using this
  set C : ℝ := q ! / Real.log η ^ q * η with hC
  have hC0 : 0 ≤ C := by
    have := Real.log_pos hη
    rw [hC]; positivity
  set y : ℝ := |σ| * R * η with hy
  set g : ℕ → ℝ := fun N ↦ D * C * (y ^ N / (N ! : ℝ) - if N = 0 then 1 else 0) with hg
  have hgs : HasSum g (D * C * (Real.exp y - 1)) := (hasSum_exp_sub_one y).mul_left (D * C)
  have hbound (N : ℕ) : ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ ≤ g N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [ht0, hg]
    · have hN0 : N ≠ 0 := hN.ne'
      simp only [hg, hN0, ↓reduceIte, sub_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
        Nat.abs_cast]
      have h1 := ht N
      have h2 := one_add_pow_le q hη N
      have hσN : 0 ≤ |σ| ^ N / N ! := by positivity
      have hRN : 0 ≤ R ^ N := pow_nonneg hR N
      calc |σ| ^ N / N ! * ‖t N‖ ≤ |σ| ^ N / N ! * (D * (1 + N) ^ q * R ^ N) :=
            mul_le_mul_of_nonneg_left h1 hσN
        _ ≤ |σ| ^ N / N ! * (D * (q ! / Real.log η ^ q * η ^ (N + 1)) * R ^ N) := by
            gcongr
        _ = D * C * (y ^ N / N !) := by
            rw [hC, hy, pow_succ, mul_pow, mul_pow]
            ring
  have hsum : Summable fun N ↦ ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgs.summable
  refine ⟨hsum.of_norm, ?_⟩
  calc ‖∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖
      ≤ ∑' N, ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' N, g N := hsum.tsum_le_tsum hbound hgs.summable
    _ = D * C * (Real.exp y - 1) := hgs.tsum_eq
    _ ≤ D * C * (y * Real.exp y) :=
        mul_le_mul_of_nonneg_left (exp_sub_one_le y) (mul_nonneg hD hC0)

/-- The same without the condition `t 0 = 0`:
`‖∑_N (-σ)^N/N! t N‖ ≤ D q!/(log η)^q η e^{|σ| R η}`. -/
theorem norm_tsum_heat_le' {t : ℕ → ℂ} {D R η : ℝ} {q : ℕ} (hR : 0 ≤ R) (hη : 1 < η)
    (ht : ∀ N, ‖t N‖ ≤ D * (1 + N) ^ q * R ^ N) (σ : ℝ) :
    Summable (fun N ↦ (((-σ) ^ N / N ! : ℝ) : ℂ) * t N) ∧
      ‖∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ ≤
        D * (q ! / Real.log η ^ q * η) * Real.exp (|σ| * R * η) := by
  have hD : 0 ≤ D := by
    have := (norm_nonneg _).trans (ht 0)
    simpa using this
  set C : ℝ := q ! / Real.log η ^ q * η with hC
  have hC0 : 0 ≤ C := by
    have := Real.log_pos hη
    rw [hC]; positivity
  set y : ℝ := |σ| * R * η with hy
  set g : ℕ → ℝ := fun N ↦ D * C * (y ^ N / N !) with hg
  have hgs : HasSum g (D * C * Real.exp y) := by
    have h := NormedSpace.expSeries_div_hasSum_exp y
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left (D * C)
  have hbound (N : ℕ) : ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ ≤ g N := by
    simp only [hg]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast]
    have h1 := ht N
    have h2 := one_add_pow_le q hη N
    have hσN : 0 ≤ |σ| ^ N / N ! := by positivity
    calc |σ| ^ N / N ! * ‖t N‖ ≤ |σ| ^ N / N ! * (D * (1 + N) ^ q * R ^ N) :=
          mul_le_mul_of_nonneg_left h1 hσN
      _ ≤ |σ| ^ N / N ! * (D * (q ! / Real.log η ^ q * η ^ (N + 1)) * R ^ N) := by
          gcongr
      _ = D * C * (y ^ N / N !) := by
          rw [hC, hy, pow_succ, mul_pow, mul_pow]
          ring
  have hsum : Summable fun N ↦ ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgs.summable
  refine ⟨hsum.of_norm, ?_⟩
  calc ‖∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖
      ≤ ∑' N, ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * t N‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' N, g N := hsum.tsum_le_tsum hbound hgs.summable
    _ = D * C * Real.exp y := hgs.tsum_eq

/-- **Continuity in `σ`** of `∑_N (-σ)^N/N! t N` for `‖t N‖ ≤ D L^N`. -/
theorem continuous_tsum_heat {t : ℕ → ℂ} {D L : ℝ} (ht : ∀ N, ‖t N‖ ≤ D * L ^ N) :
    Continuous fun σ : ℝ ↦ ∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * t N := by
  rw [continuous_iff_continuousAt]
  intro σ₀
  have hL : ∀ N, ‖t N‖ ≤ D * |L| ^ N := fun N ↦ (ht N).trans (by
    have hD : 0 ≤ D := by have := (norm_nonneg _).trans (ht 0); simpa using this
    exact mul_le_mul_of_nonneg_left (by rw [← abs_pow]; exact le_abs_self _) hD)
  have hD : 0 ≤ D := by have := (norm_nonneg _).trans (ht 0); simpa using this
  have hcont : ContinuousOn (fun σ : ℝ ↦ ∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * t N)
      (Set.Ioo (σ₀ - 1) (σ₀ + 1)) := by
    refine continuousOn_tsum (u := fun N ↦ D * ((|σ₀| + 1) * |L|) ^ N / N !)
      (fun N ↦ by fun_prop) ?_ fun N σ hσ ↦ ?_
    · have := (Real.summable_pow_div_factorial ((|σ₀| + 1) * |L|)).mul_left D
      refine this.congr fun N ↦ ?_
      ring
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
        Nat.abs_cast]
      have hσ' : |σ| ≤ |σ₀| + 1 := by
        rcases hσ with ⟨h1, h2⟩
        have : |σ - σ₀| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith [abs_sub_abs_le_abs_sub σ σ₀]
      calc |σ| ^ N / N ! * ‖t N‖ ≤ (|σ₀| + 1) ^ N / N ! * (D * |L| ^ N) :=
            mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hσ' N)
              (by positivity)) (hL N) (norm_nonneg _) (by positivity)
        _ = D * ((|σ₀| + 1) * |L|) ^ N / N ! := by rw [mul_pow]; ring
  exact hcont.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))

end Series

/-! ### The heat trace per cell: sharp bounds -/

section HeatSharp

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq ι] in
theorem norm_cellTrace_pow_comp_le (Θ : ι → ι → ℝ) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : l1 J.k₀ ≤ A) (N : ℕ) (j : Fin 3) :
    ‖cellTrace ((KJet.pow (intPhase Θ) J N).comp j)‖ ≤
      Fintype.card n * (7 * l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) *
        jetGrowth Θ J r ^ 2) * (1 + N) ^ 4 * A ^ N := by
  refine (norm_cellTrace_le _).trans ?_
  have hS := sum_l1_pow_comp_le Θ J hJ hA1 hA N
  have hj : l1 ((KJet.pow (intPhase Θ) J N).comp j) ≤
      ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j) :=
    Finset.single_le_sum (f := fun j ↦ l1 ((KJet.pow (intPhase Θ) J N).comp j))
      (fun _ _ ↦ l1_nonneg _) (Finset.mem_univ j)
  have := mul_le_mul_of_nonneg_left (hj.trans hS) (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
  linarith [this]

omit [DecidableEq ι] in
/-- **The heat coefficients of order `1` and `2` grow like `σ e^{σ A η}`**:
`‖heatCoeff Θ J σ j‖ ≤ n 7 c G² 4!/(log η)⁴ η · |σ| A η e^{|σ| A η}`, `j ≠ 0`. -/
theorem norm_heatCoeff_le (Θ : ι → ι → ℝ) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : l1 J.k₀ ≤ A) {η : ℝ} (hη : 1 < η) (σ : ℝ) {j : Fin 3} (hj : j ≠ 0) :
    ‖heatCoeff Θ J σ j‖ ≤
      Fintype.card n * (7 * l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) *
        jetGrowth Θ J r ^ 2) * (4 ! / Real.log η ^ 4 * η) *
          (|σ| * A * η * Real.exp (|σ| * A * η)) := by
  have ht0 : cellTrace ((KJet.pow (intPhase Θ) J 0).comp j) = 0 := by
    fin_cases j
    · exact absurd rfl hj
    · simp [KJet.pow, KJet.one, KJet.comp, cellTrace]
    · simp [KJet.pow, KJet.one, KJet.comp, cellTrace]
  exact (norm_tsum_heat_le (t := fun N ↦ cellTrace ((KJet.pow (intPhase Θ) J N).comp j))
    (by linarith) hη ht0 (fun N ↦ norm_cellTrace_pow_comp_le Θ J hJ hA1 hA N j) σ).2

omit [DecidableEq ι] in
theorem summable_heatCoeff (Θ : ι → ι → ℝ) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) (σ : ℝ) (j : Fin 3) :
    Summable fun N ↦ (((-σ) ^ N / N ! : ℝ) : ℂ) *
      cellTrace ((KJet.pow (intPhase Θ) J N).comp j) :=
  (norm_tsum_heat_le' (t := fun N ↦ cellTrace ((KJet.pow (intPhase Θ) J N).comp j))
    (R := max 1 (l1 J.k₀)) (η := 2) (by positivity) one_lt_two
    (fun N ↦ norm_cellTrace_pow_comp_le Θ J hJ (le_max_left _ _) (le_max_right _ _) N j)
    σ).1

omit [DecidableEq ι] in
/-- **The heat trace per cell to second order, with the sharp growth in `σ`**: for `1 ≤ A`,
`‖k₀‖₁ ≤ A`, `ρ = A + (‖k₁‖₁ + ‖k₂‖₁ + B)|s|`, `η > 1`,
`‖τ(e^{-σH_s}) - ∑_j s^j a_j(σ)‖ ≤ n F 8!/(log η)⁸ η |s|³ |σ| ρ η e^{|σ| ρ η}`,
`F = jetRem Θ J r B`. -/
theorem norm_heatTrace_sub_le' (Θ : ι → ι → ℝ) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {A B : ℝ} (hA1 : 1 ≤ A)
    (hA : l1 J.k₀ ≤ A) (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3)
    {η : ℝ} (hη : 1 < η) (σ s : ℝ) (hs : |s| ≤ 1) :
    ‖heatTrace (s • intPhase Θ) (h s) σ - ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ J σ j‖ ≤
      Fintype.card n * jetRem Θ J r B * |s| ^ 3 * (8 ! / Real.log η ^ 8 * η) *
        (|σ| * (A + (l1 J.k₁ + l1 J.k₂ + B) * |s|) * η *
          Real.exp (|σ| * (A + (l1 J.k₁ + l1 J.k₂ + B) * |s|) * η)) := by
  classical
  have hB0 : 0 ≤ B := by
    have := (l1_nonneg _).trans (hB 1 (by simp))
    simpa using this
  set c : ℕ → ℂ := fun N ↦ (((-σ) ^ N / N ! : ℝ) : ℂ)
  have hsT : Summable fun N ↦ c N * cellTrace (twistPow (s • intPhase Θ) (h s) N) :=
    (summable_norm_heatTrace _ _ σ).of_norm
  have hsJ (j : Fin 3) : Summable fun N ↦ c N *
      cellTrace ((KJet.pow (intPhase Θ) J N).comp j) := summable_heatCoeff Θ J hJ σ j
  have hdiff : heatTrace (s • intPhase Θ) (h s) σ -
      ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ J σ j =
      ∑' N, c N * cellTrace (twistPow (s • intPhase Θ) (h s) N -
        (KJet.pow (intPhase Θ) J N).eval s) := by
    simp only [heatTrace, heatCoeff]
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun j _ ↦ ((hsJ j).mul_left _), ← hsT.tsum_sub
      (summable_sum fun j _ ↦ (hsJ j).mul_left _)]
    refine tsum_congr fun N ↦ ?_
    rw [cellTrace_sub, cellTrace_eval, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff]
  set ρ : ℝ := A + (l1 J.k₁ + l1 J.k₂ + B) * |s| with hρ
  have hρ0 : 0 ≤ ρ := by
    have := l1_nonneg J.k₁
    have := l1_nonneg J.k₂
    have := abs_nonneg s
    rw [hρ]; nlinarith
  have ht0 : cellTrace (twistPow (s • intPhase Θ) (h s) 0 -
      (KJet.pow (intPhase Θ) J 0).eval s) = 0 := by
    simp [twistPow, KJet.pow, one_eval, cellTrace]
  have ht (N : ℕ) : ‖cellTrace (twistPow (s • intPhase Θ) (h s) N -
      (KJet.pow (intPhase Θ) J N).eval s)‖ ≤
      (Fintype.card n * jetRem Θ J r B * |s| ^ 3) * (1 + N) ^ 8 * ρ ^ N := by
    refine (norm_cellTrace_le _).trans ?_
    have := l1_twistPow_sub_eval_le' Θ h J hJ hsupp hA1 hA hB N s hs
    rw [← hρ] at this
    have h1 := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
    linarith [h1, show (Fintype.card n : ℝ) * (jetRem Θ J r B * (1 + N) ^ 8 * ρ ^ N * |s| ^ 3)
      = (Fintype.card n * jetRem Θ J r B * |s| ^ 3) * (1 + N) ^ 8 * ρ ^ N by ring]
  have := (norm_tsum_heat_le hρ0 hη ht0 ht σ).2
  linarith [this, show (Fintype.card n * jetRem Θ J r B * |s| ^ 3) * (8 ! / Real.log η ^ 8 * η) *
    (|σ| * ρ * η * Real.exp (|σ| * ρ * η)) = Fintype.card n * jetRem Θ J r B * |s| ^ 3 *
      (8 ! / Real.log η ^ 8 * η) * (|σ| * ρ * η * Real.exp (|σ| * ρ * η)) by ring]

end HeatSharp

/-! ### The scalar shift of a kernel jet -/

section Shifted

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The kernel jet shifted by a scalar**: `(k₀ - λ δ₀, k₁, k₂)`. -/
noncomputable def KJet.shift (J : KJet ι n) (lam : ℝ) : KJet ι n :=
  ⟨J.k₀ - (lam : ℂ) • Finsupp.single 0 1, J.k₁, J.k₂⟩

omit [Fintype ι] [DecidableEq ι] [Fintype n] in
theorem KJet.shift_eval (J : KJet ι n) (lam s : ℝ) :
    (J.shift lam).eval s = J.eval s - (lam : ℂ) • Finsupp.single 0 1 := by
  simp only [KJet.eval, KJet.shift, KJet.comp, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_smul, pow_one]
  abel

omit [DecidableEq ι] [Fintype n] in
theorem rad_mem_support_sub_smul_single {k : (ι → ℤ) →₀ Matrix n n ℂ} {r : ℕ}
    (hk : ∀ v ∈ k.support, rad v ≤ r) (lam : ℝ) :
    ∀ v ∈ (k - (lam : ℂ) • Finsupp.single 0 1).support, rad v ≤ r := by
  classical
  intro v hv
  rcases Finset.mem_union.1 (Finsupp.support_sub hv) with h | h
  · exact hk v h
  · have h' := Finsupp.support_smul h
    have hv0 : v = 0 := Finset.mem_singleton.1 (Finsupp.support_single_subset h')
    simp [hv0, rad]

omit [DecidableEq ι] [Fintype n] in
theorem rad_shift_comp (J : KJet ι n) (lam : ℝ) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) :
    ∀ i, ∀ v ∈ ((J.shift lam).comp i).support, rad v ≤ r := by
  intro i
  fin_cases i
  · exact rad_mem_support_sub_smul_single (hJ 0) lam
  · exact hJ 1
  · exact hJ 2

omit [DecidableEq ι] in
/-- **The heat coefficients of a scalar shift**: `a_j(J) = e^{-σλ} a_j(J - λ δ₀)`. -/
theorem heatCoeff_eq_exp_mul_shift (Θ : ι → ι → ℝ) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3) (lam σ : ℝ) :
    ∀ j, heatCoeff Θ J σ j = (Real.exp (-(σ * lam)) : ℂ) * heatCoeff Θ (J.shift lam) σ j := by
  classical
  set δ : (ι → ℤ) →₀ Matrix n n ℂ := (lam : ℂ) • Finsupp.single 0 1 with hδ
  set h' : ℝ → (ι → ℤ) →₀ Matrix n n ℂ := fun s ↦ h s - δ with hh'
  have hB' : ∀ s, |s| ≤ 1 → l1 (h' s - (J.shift lam).eval s) ≤ B * |s| ^ 3 := by
    intro s hs
    rw [KJet.shift_eval, ← hδ, show h' s = h s - δ from rfl, sub_sub_sub_cancel_right]
    exact hB s hs
  have hJev (s : ℝ) (hs : |s| ≤ 1) : l1 (J.eval s) ≤ l1 J.k₀ + l1 J.k₁ + l1 J.k₂ := by
    have := l1_eval_le J s hs
    have := l1_nonneg J.k₁
    have := l1_nonneg J.k₂
    have : |s| * (l1 J.k₁ + l1 J.k₂) ≤ l1 J.k₁ + l1 J.k₂ := by nlinarith [abs_nonneg s]
    linarith
  have hB0 : 0 ≤ B := by
    have := (l1_nonneg _).trans (hB 1 (by simp))
    simpa using this
  have hM : ∀ s, |s| ≤ 1 → l1 (h s) ≤ l1 J.k₀ + l1 J.k₁ + l1 J.k₂ + B := by
    intro s hs
    have e : h s = (h s - J.eval s) + J.eval s := by abel
    rw [e]
    refine (l1_add_le _ _).trans ?_
    have h3 : |s| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
    nlinarith [hB s hs, hJev s hs]
  have hM' : ∀ s, |s| ≤ 1 → l1 (h' s) ≤ l1 J.k₀ + l1 J.k₁ + l1 J.k₂ + B + l1 δ := by
    intro s hs
    have e : h' s = h s + (-δ) := by simp [hh', sub_eq_add_neg]
    rw [e]
    refine (l1_add_le _ _).trans ?_
    have : l1 (-δ) = l1 δ := by
      simp only [l1, Finsupp.support_neg, Finsupp.neg_apply, norm_neg]
    linarith [hM s hs]
  have hsupp' : ∀ s, |s| ≤ 1 → ∀ v ∈ (h' s).support, rad v ≤ r :=
    fun s hs ↦ rad_mem_support_sub_smul_single (hsupp s hs) lam
  obtain ⟨C₁, h₁⟩ := exists_norm_heatTrace_sub_le Θ h J hJ hsupp hM hB σ
  obtain ⟨C₂, h₂⟩ := exists_norm_heatTrace_sub_le Θ h' (J.shift lam) (rad_shift_comp J lam hJ)
    hsupp' hM' hB' σ
  set e : ℂ := (Real.exp (-(σ * lam)) : ℂ)
  have hsh (s : ℝ) : heatTrace (s • intPhase Θ) (h s) σ =
      e * heatTrace (s • intPhase Θ) (h' s) σ := by
    rw [← heatTrace_add_smul_one]
    congr 1
    simp only [hh', hδ]
    abel
  set d : Fin 3 → ℂ := fun j ↦ heatCoeff Θ J σ j - e * heatCoeff Θ (J.shift lam) σ j
  have hd : d = 0 := by
    refine eq_zero_of_norm_jet_le (s₀ := 1) (C := C₁ + ‖e‖ * C₂) one_pos fun s hs ↦ ?_
    have e1 : ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * d j =
        -(heatTrace (s • intPhase Θ) (h s) σ -
          ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ J σ j) +
        e * (heatTrace (s • intPhase Θ) (h' s) σ -
          ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ (J.shift lam) σ j) := by
      rw [hsh]
      simp only [d, Fin.sum_univ_three]
      ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul]
    have := h₁ s hs
    have := h₂ s hs
    have := norm_nonneg e
    nlinarith [mul_le_mul_of_nonneg_left (h₂ s hs) (norm_nonneg e)]
  intro j
  have := congrFun hd j
  simp only [d, Pi.zero_apply, sub_eq_zero] at this
  exact this

omit [DecidableEq ι] in
/-- **The heat trace per cell to second order, sharp after a scalar shift**: if
`‖k₀ - λ δ₀‖₁ ≤ A`, `1 ≤ A`, then
`‖τ(e^{-σH_s}) - ∑_j s^j a_j(σ)‖ ≤ e^{-σλ} n F 8!/(log η)⁸ η |s|³ |σ| ρ η e^{|σ| ρ η}`,
`ρ = A + (‖k₁‖₁ + ‖k₂‖₁ + B)|s|`, `F = jetRem Θ (J.shift λ) r B`. -/
theorem norm_heatTrace_sub_le_shift (Θ : ι → ι → ℝ) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3) {lam A : ℝ} (hA1 : 1 ≤ A)
    (hk₀ : l1 (J.k₀ - (lam : ℂ) • Finsupp.single 0 1) ≤ A) {η : ℝ} (hη : 1 < η)
    (σ s : ℝ) (hs : |s| ≤ 1) :
    ‖heatTrace (s • intPhase Θ) (h s) σ - ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ J σ j‖ ≤
      Real.exp (-(σ * lam)) * (Fintype.card n * jetRem Θ (J.shift lam) r B * |s| ^ 3 *
        (8 ! / Real.log η ^ 8 * η) * (|σ| * (A + (l1 J.k₁ + l1 J.k₂ + B) * |s|) * η *
          Real.exp (|σ| * (A + (l1 J.k₁ + l1 J.k₂ + B) * |s|) * η))) := by
  classical
  set δ : (ι → ℤ) →₀ Matrix n n ℂ := (lam : ℂ) • Finsupp.single 0 1 with hδ
  set h' : ℝ → (ι → ℤ) →₀ Matrix n n ℂ := fun s ↦ h s - δ with hh'
  have hB' : ∀ s, |s| ≤ 1 → l1 (h' s - (J.shift lam).eval s) ≤ B * |s| ^ 3 := by
    intro s hs
    rw [KJet.shift_eval, ← hδ, show h' s = h s - δ from rfl, sub_sub_sub_cancel_right]
    exact hB s hs
  have hsupp' : ∀ s, |s| ≤ 1 → ∀ v ∈ (h' s).support, rad v ≤ r :=
    fun s hs ↦ rad_mem_support_sub_smul_single (hsupp s hs) lam
  have key := norm_heatTrace_sub_le' Θ h' (J.shift lam) (rad_shift_comp J lam hJ) hsupp' hA1
    hk₀ hB' hη σ s hs
  have hsh : heatTrace (s • intPhase Θ) (h s) σ = (Real.exp (-(σ * lam)) : ℂ) *
      heatTrace (s • intPhase Θ) (h' s) σ := by
    rw [← heatTrace_add_smul_one]
    congr 1
    simp only [hh', hδ]
    abel
  have hco := heatCoeff_eq_exp_mul_shift Θ h J hJ hsupp hB lam σ
  have e1 : heatTrace (s • intPhase Θ) (h s) σ -
      ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ J σ j =
      (Real.exp (-(σ * lam)) : ℂ) * (heatTrace (s • intPhase Θ) (h' s) σ -
        ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ (J.shift lam) σ j) := by
    rw [hsh]
    simp only [hco, Fin.sum_univ_three]
    ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

omit [DecidableEq ι] in
/-- **The heat coefficients of order `1`, `2`, sharp after a scalar shift**:
`‖a_j(σ)‖ ≤ e^{-σλ} n 7 c G² 4!/(log η)⁴ η |σ| A η e^{|σ| A η}`, `G = jetGrowth Θ (J.shift λ) r`. -/
theorem norm_heatCoeff_le_shift (Θ : ι → ι → ℝ) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3) {lam A : ℝ} (hA1 : 1 ≤ A)
    (hk₀ : l1 (J.k₀ - (lam : ℂ) • Finsupp.single 0 1) ≤ A) {η : ℝ} (hη : 1 < η)
    (σ : ℝ) {j : Fin 3} (hj : j ≠ 0) :
    ‖heatCoeff Θ J σ j‖ ≤ Real.exp (-(σ * lam)) * (Fintype.card n *
      (7 * l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) *
        jetGrowth Θ (J.shift lam) r ^ 2) * (4 ! / Real.log η ^ 4 * η) *
          (|σ| * A * η * Real.exp (|σ| * A * η))) := by
  rw [heatCoeff_eq_exp_mul_shift Θ h J hJ hsupp hB lam σ j, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_heatCoeff_le Θ (J.shift lam) (rad_shift_comp J lam hJ)
    hA1 hk₀ hη σ hj) (Real.exp_pos _).le

end Shifted

/-! ### The proper-time logarithmic determinant per cell -/

section ProperTime

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The proper-time logarithmic determinant per cell** of `H + m` relative to `H₀ + m`,
`H = op θ k`, `H₀ = op 0 k₀`: `-∫_0^∞ σ⁻¹ e^{-mσ} Re (τ(e^{-σH}) - τ(e^{-σH₀})) dσ`, `τ` the
trace per cell. -/
noncomputable def properTimeLogDet (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (k k₀ : (ι → ℤ) →₀ Matrix n n ℂ) (m : ℝ) : ℝ :=
  -∫ σ in Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) * (heatTrace θ k σ - heatTrace 0 k₀ σ).re

/-- The proper-time transform `-∫_0^∞ σ⁻¹ e^{-mσ} Re a_j(σ) dσ` of a heat coefficient. -/
noncomputable def properTimeCoeff (Θ : ι → ι → ℝ) (J : KJet ι n) (m : ℝ) (j : Fin 3) : ℝ :=
  -∫ σ in Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) * (heatCoeff Θ J σ j).re

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_heatTrace (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    Continuous fun σ ↦ heatTrace θ k σ := by
  unfold heatTrace
  refine continuous_tsum_heat (D := Fintype.card n *
    l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))) (L := l1 k) fun N ↦ ?_
  refine (norm_cellTrace_le _).trans ?_
  have := mul_le_mul_of_nonneg_left (l1_twistPow_le θ k N)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
  linarith [this, show (Fintype.card n : ℝ) * (l1 (Finsupp.single (0 : ι → ℤ)
    (1 : Matrix n n ℂ)) * l1 k ^ N) = Fintype.card n * l1 (Finsupp.single (0 : ι → ℤ)
    (1 : Matrix n n ℂ)) * l1 k ^ N by ring]

omit [DecidableEq ι] in
theorem continuous_heatCoeff (Θ : ι → ι → ℝ) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) (j : Fin 3) :
    Continuous fun σ ↦ heatCoeff Θ J σ j := by
  obtain ⟨D, L, -, -, hpow⟩ := exists_l1_pow_comp_le Θ J hJ
  unfold heatCoeff
  refine continuous_tsum_heat (D := Fintype.card n * D) (L := L) fun N ↦ ?_
  refine (norm_cellTrace_le _).trans ?_
  have := mul_le_mul_of_nonneg_left (hpow N j) (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
  linarith [this, show (Fintype.card n : ℝ) * (D * L ^ N) = Fintype.card n * D * L ^ N by ring]

theorem integrableOn_Ioi_of_abs_le {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {K b : ℝ}
    (hb : 0 < b) (h : ∀ σ ∈ Ioi (0 : ℝ), |f σ| ≤ K * Real.exp (-(b * σ))) :
    IntegrableOn f (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hb).const_mul K)
    (hf.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun σ hσ ↦ ?_)
  rw [Real.norm_eq_abs, neg_mul]
  exact h σ hσ

theorem integral_Ioi_exp_neg_mul {b : ℝ} (hb : 0 < b) :
    ∫ σ in Ioi (0 : ℝ), Real.exp (-(b * σ)) = 1 / b := by
  have := integral_exp_mul_Ioi (a := -b) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at this
  rw [this]
  field_simp

/-- `σ⁻¹ e^{-mσ} e^{-σλ} K σ R e^{σR} ≤ K R e^{-mσ/2}` for `σ > 0`, `R ≤ λ + m/2`. -/
theorem inv_mul_exp_mul_le {σ m lam R K X : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hRl : R ≤ lam + m / 2)
    (hX : X ≤ Real.exp (-(σ * lam)) * (K * (σ * R * Real.exp (σ * R)))) :
    σ⁻¹ * Real.exp (-(m * σ)) * X ≤ K * R * Real.exp (-(m / 2 * σ)) := by
  have h1 : σ⁻¹ * Real.exp (-(m * σ)) * (Real.exp (-(σ * lam)) *
      (K * (σ * R * Real.exp (σ * R)))) =
      K * R * Real.exp (-(m * σ) + -(σ * lam) + σ * R) := by
    rw [Real.exp_add, Real.exp_add]
    field_simp
  have h2 : Real.exp (-(m * σ) + -(σ * lam) + σ * R) ≤ Real.exp (-(m / 2 * σ)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hRl hσ.le
    nlinarith
  calc σ⁻¹ * Real.exp (-(m * σ)) * X ≤ σ⁻¹ * Real.exp (-(m * σ)) *
        (Real.exp (-(σ * lam)) * (K * (σ * R * Real.exp (σ * R)))) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = K * R * Real.exp (-(m * σ) + -(σ * lam) + σ * R) := h1
    _ ≤ K * R * Real.exp (-(m / 2 * σ)) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hK hR)

omit [DecidableEq ι] in
/-- At `s = 0` the heat trace per cell is the heat coefficient of order zero. -/
theorem heatTrace_zero_eq_heatCoeff (Θ : ι → ι → ℝ) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3) (σ : ℝ) :
    heatTrace 0 (h 0) σ = heatCoeff Θ J σ 0 := by
  have h1 := norm_heatTrace_sub_le' Θ h J hJ hsupp (A := max 1 (l1 J.k₀)) (le_max_left _ _)
    (le_max_right _ _) hB (η := 2) one_lt_two σ 0 (by simp)
  simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, norm_le_zero_iff, zero_smul, Complex.ofReal_zero, Fin.sum_univ_three, Fin.isValue,
    Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.val_two, add_zero,
    sub_eq_zero] at h1
  exact h1

omit [DecidableEq ι] in
theorem re_heatTrace_sub (Θ : ι → ι → ℝ) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3) (s σ : ℝ) :
    (heatTrace (s • intPhase Θ) (h s) σ - heatTrace 0 (h 0) σ).re =
      s * (heatCoeff Θ J σ 1).re + s ^ 2 * (heatCoeff Θ J σ 2).re +
        (heatTrace (s • intPhase Θ) (h s) σ -
          ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ J σ j).re := by
  rw [heatTrace_zero_eq_heatCoeff Θ h J hJ hsupp hB σ]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one,
    pow_one, Fin.val_two, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
    ← Complex.ofReal_pow]
  ring

omit [DecidableEq ι] in
/-- **The proper-time logarithmic determinant per cell to second order**: for a family `h(s)`
with a kernel jet `J` (cubic remainder in `ℓ¹`, supports in a ball), phase `s θ`, and
`‖k₀ - λ δ₀‖₁ ≤ A`, `1 ≤ A ≤ λ` (the operator of `k₀` is at least `λ - A ≥ 0`), for every mass
`m > 0` there are `s₀ > 0` and `C` with
`|L(s) - s L₁ - s² L₂| ≤ C |s|³` for `|s| ≤ s₀`, where `L(s)` is the proper-time logarithmic
determinant per cell of `H_s + m` relative to `H_0 + m` and `L_j` the proper-time transforms of
the heat coefficients. -/
theorem exists_abs_properTimeLogDet_sub_le (Θ : ι → ι → ℝ) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3) {lam A : ℝ} (hA1 : 1 ≤ A)
    (hAl : A ≤ lam) (hk₀ : l1 (J.k₀ - (lam : ℂ) • Finsupp.single 0 1) ≤ A) {m : ℝ}
    (hm : 0 < m) :
    ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
      |properTimeLogDet (s • intPhase Θ) (h s) (h 0) m - s * properTimeCoeff Θ J m 1 -
        s ^ 2 * properTimeCoeff Θ J m 2| ≤ C * |s| ^ 3 := by
  classical
  have hB0 : 0 ≤ B := by
    have := (l1_nonneg _).trans (hB 1 (by simp))
    simpa using this
  obtain ⟨b, hb_def⟩ : ∃ b, b = l1 J.k₁ + l1 J.k₂ + B := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb_def]; linarith [l1_nonneg J.k₁, l1_nonneg J.k₂]
  have hA0 : 0 < A := by linarith
  obtain ⟨η, hη_def⟩ : ∃ η, η = 1 + m / (4 * A) := ⟨_, rfl⟩
  have hη : 1 < η := by
    rw [hη_def]
    have : 0 < m / (4 * A) := by positivity
    linarith
  have hη0 : 0 < η := by linarith
  have hAη : A * η = A + m / 4 := by rw [hη_def]; field_simp
  obtain ⟨s₀, hs₀_def⟩ : ∃ s₀, s₀ = min 1 (m / (4 * η * (b + 1))) := ⟨_, rfl⟩
  have hs₀ : 0 < s₀ := by rw [hs₀_def]; exact lt_min one_pos (by positivity)
  obtain ⟨F, hF_def⟩ : ∃ F, F = jetRem Θ (J.shift lam) r B := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF_def ▸ jetRem_nonneg Θ (J.shift lam) r hB0
  obtain ⟨C₈, hC₈_def⟩ : ∃ C, C = (8 ! / Real.log η ^ 8 * η : ℝ) := ⟨_, rfl⟩
  have hC₈ : 0 ≤ C₈ := by rw [hC₈_def]; have := Real.log_pos hη; positivity
  obtain ⟨C₄, hC₄_def⟩ : ∃ C, C = (4 ! / Real.log η ^ 4 * η : ℝ) := ⟨_, rfl⟩
  have hC₄ : 0 ≤ C₄ := by rw [hC₄_def]; have := Real.log_pos hη; positivity
  obtain ⟨G, hG_def⟩ : ∃ G, G = Fintype.card n * (7 * l1 (Finsupp.single (0 : ι → ℤ)
      (1 : Matrix n n ℂ)) * jetGrowth Θ (J.shift lam) r ^ 2) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG_def]
    have := l1_nonneg (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))
    positivity
  obtain ⟨Kr, hKr_def⟩ : ∃ K, K = Fintype.card n * F * C₈ * ((A + b) * η) := ⟨_, rfl⟩
  have hKr : 0 ≤ Kr := by rw [hKr_def]; positivity
  refine ⟨s₀, hs₀, Kr * (2 / m), fun s hs ↦ ?_⟩
  have hs1 : |s| ≤ 1 := hs.trans (hs₀_def ▸ min_le_left _ _)
  have hs2 : |s| ≤ m / (4 * η * (b + 1)) := hs.trans (hs₀_def ▸ min_le_right _ _)
  have hs0 : 0 ≤ |s| := abs_nonneg s
  -- the rate of the remainder
  have hρη : (A + b * |s|) * η ≤ lam + m / 2 := by
    have h1 : b * |s| * η ≤ m / 4 := by
      have : b * |s| * η ≤ (b + 1) * (m / (4 * η * (b + 1))) * η :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hs2 hs0 (by linarith)) hη0.le
      have e : (b + 1) * (m / (4 * η * (b + 1))) * η = m / 4 := by field_simp
      linarith
    nlinarith
  have hρη0 : 0 ≤ (A + b * |s|) * η := by positivity
  have hρ1 : (A + b * |s|) * η ≤ (A + b) * η :=
    mul_le_mul_of_nonneg_right (by nlinarith) hη0.le
  -- the functions
  set R : ℝ → ℂ := fun σ ↦ heatTrace (s • intPhase Θ) (h s) σ -
    ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ J σ j with hR_def
  set f : Fin 3 → ℝ → ℝ := fun j σ ↦ σ⁻¹ * Real.exp (-(m * σ)) * (heatCoeff Θ J σ j).re
    with hf_def
  set g : ℝ → ℝ := fun σ ↦ σ⁻¹ * Real.exp (-(m * σ)) * (R σ).re with hg_def
  have hcR : Continuous R := by
    simp only [hR_def]
    exact (continuous_heatTrace _ _).sub (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_heatCoeff Θ J hJ j))
  have hcont (u : ℝ → ℝ) (hu : Continuous u) :
      ContinuousOn (fun σ ↦ σ⁻¹ * Real.exp (-(m * σ)) * u σ) (Ioi 0) :=
    ((continuousOn_inv₀.mono (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hσ ↦ ne_of_gt hσ)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
      hu.continuousOn
  -- bounds
  have hgb : ∀ σ ∈ Ioi (0 : ℝ), |g σ| ≤ Kr * |s| ^ 3 * Real.exp (-(m / 2 * σ)) := by
    intro σ hσ
    have hσ0 : (0 : ℝ) < σ := hσ
    have hRσ := norm_heatTrace_sub_le_shift Θ h J hJ hsupp hB hA1 hk₀ hη σ s hs1
    rw [← hF_def, ← hC₈_def, ← hb_def, abs_of_pos hσ0] at hRσ
    have hX : ‖R σ‖ ≤ Real.exp (-(σ * lam)) * ((Fintype.card n * F * |s| ^ 3 * C₈) *
        (σ * ((A + b * |s|) * η) * Real.exp (σ * ((A + b * |s|) * η)))) := by
      refine hRσ.trans (le_of_eq ?_)
      ring_nf
    have key := inv_mul_exp_mul_le hσ0 (by positivity) hρη0 hρη hX
    have habs : |g σ| = σ⁻¹ * Real.exp (-(m * σ)) * |(R σ).re| := by
      simp only [hg_def, abs_mul, abs_inv, abs_of_pos hσ0, abs_of_pos (Real.exp_pos _)]
    rw [habs]
    have hre : |(R σ).re| ≤ ‖R σ‖ := Complex.abs_re_le_norm _
    calc σ⁻¹ * Real.exp (-(m * σ)) * |(R σ).re| ≤ σ⁻¹ * Real.exp (-(m * σ)) * ‖R σ‖ :=
          mul_le_mul_of_nonneg_left hre (by positivity)
      _ ≤ Fintype.card n * F * |s| ^ 3 * C₈ * ((A + b * |s|) * η) *
          Real.exp (-(m / 2 * σ)) := key
      _ ≤ Kr * |s| ^ 3 * Real.exp (-(m / 2 * σ)) := by
          rw [hKr_def]
          have : 0 ≤ Fintype.card n * F * |s| ^ 3 * C₈ := by positivity
          have := mul_le_mul_of_nonneg_left hρ1 this
          have hE := (Real.exp_pos (-(m / 2 * σ))).le
          nlinarith [mul_le_mul_of_nonneg_right this hE]
  have hfb (j : Fin 3) (hj : j ≠ 0) :
      ∀ σ ∈ Ioi (0 : ℝ), |f j σ| ≤ G * C₄ * (A * η) * Real.exp (-(m / 2 * σ)) := by
    intro σ hσ
    have hσ0 : (0 : ℝ) < σ := hσ
    have hcσ := norm_heatCoeff_le_shift Θ h J hJ hsupp hB hA1 hk₀ hη σ hj
    rw [← hG_def, ← hC₄_def, abs_of_pos hσ0] at hcσ
    have hX : ‖heatCoeff Θ J σ j‖ ≤ Real.exp (-(σ * lam)) * ((G * C₄) *
        (σ * (A * η) * Real.exp (σ * (A * η)))) := by
      refine hcσ.trans (le_of_eq ?_)
      ring_nf
    have hAηl : A * η ≤ lam + m / 2 := by rw [hAη]; linarith
    have key := inv_mul_exp_mul_le hσ0 (by positivity) (by positivity) hAηl hX
    have habs : |f j σ| = σ⁻¹ * Real.exp (-(m * σ)) * |(heatCoeff Θ J σ j).re| := by
      simp only [hf_def, abs_mul, abs_inv, abs_of_pos hσ0, abs_of_pos (Real.exp_pos _)]
    rw [habs]
    calc σ⁻¹ * Real.exp (-(m * σ)) * |(heatCoeff Θ J σ j).re| ≤
          σ⁻¹ * Real.exp (-(m * σ)) * ‖heatCoeff Θ J σ j‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
      _ ≤ _ := key
  have hm2 : 0 < m / 2 := by positivity
  have hgi : IntegrableOn g (Ioi 0) :=
    integrableOn_Ioi_of_abs_le (hcont _ (Complex.continuous_re.comp hcR)) hm2 hgb
  have hfi (j : Fin 3) (hj : j ≠ 0) : IntegrableOn (f j) (Ioi 0) :=
    integrableOn_Ioi_of_abs_le (hcont _ (Complex.continuous_re.comp
      (continuous_heatCoeff Θ J hJ j))) hm2 (hfb j hj)
  -- the decomposition of the integrand
  have hdec : (fun σ ↦ σ⁻¹ * Real.exp (-(m * σ)) *
      (heatTrace (s • intPhase Θ) (h s) σ - heatTrace 0 (h 0) σ).re) =
      fun σ ↦ (s * f 1 σ + s ^ 2 * f 2 σ) + g σ := by
    funext σ
    rw [re_heatTrace_sub Θ h J hJ hsupp hB s σ]
    simp only [hf_def, hg_def, hR_def]
    ring
  obtain ⟨I1, hI1⟩ : ∃ x, x = ∫ σ in Ioi (0 : ℝ), f 1 σ := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ x, x = ∫ σ in Ioi (0 : ℝ), f 2 σ := ⟨_, rfl⟩
  obtain ⟨Ig, hIg⟩ : ∃ x, x = ∫ σ in Ioi (0 : ℝ), g σ := ⟨_, rfl⟩
  have hL : properTimeLogDet (s • intPhase Θ) (h s) (h 0) m = -(s * I1) - s ^ 2 * I2 - Ig := by
    have h12 : IntegrableOn (fun σ ↦ s * f 1 σ + s ^ 2 * f 2 σ) (Ioi 0) :=
      ((hfi 1 (by decide)).const_mul s).add ((hfi 2 (by decide)).const_mul (s ^ 2))
    rw [properTimeLogDet, hdec, integral_add (f := fun σ ↦ s * f 1 σ + s ^ 2 * f 2 σ) h12 hgi,
      integral_add (f := fun σ ↦ s * f 1 σ) (g := fun σ ↦ s ^ 2 * f 2 σ)
        ((hfi 1 (by decide)).const_mul s) ((hfi 2 (by decide)).const_mul (s ^ 2)),
      integral_const_mul, integral_const_mul, ← hI1, ← hI2, ← hIg]
    ring
  have hP1 : properTimeCoeff Θ J m 1 = -I1 := by rw [hI1]; rfl
  have hP2 : properTimeCoeff Θ J m 2 = -I2 := by rw [hI2]; rfl
  rw [hL, hP1, hP2]
  have e : -(s * I1) - s ^ 2 * I2 - Ig - s * -I1 - s ^ 2 * -I2 = -Ig := by ring
  rw [e, abs_neg, hIg]
  have hint : Integrable (fun σ ↦ Kr * |s| ^ 3 * Real.exp (-(m / 2 * σ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have := (exp_neg_integrableOn_Ioi 0 hm2).const_mul (Kr * |s| ^ 3)
    simpa only [neg_mul] using this
  have hle := norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall fun σ hσ ↦ by rw [Real.norm_eq_abs]; exact hgb σ hσ))
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_exp_neg_mul hm2] at hle
  calc |∫ σ in Ioi (0 : ℝ), g σ| ≤ Kr * |s| ^ 3 * (1 / (m / 2)) := hle
    _ = Kr * (2 / m) * |s| ^ 3 := by field_simp

end ProperTime

/-! ### The lattice Laplacian -/

section Laplace

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq ι] [DecidableEq n] in
/-- `symb (∑_w δ_{w - v} k(w) X) = symb k · e^{iκ·v} X`. -/
theorem symb_sum_single_sub_mul (k : (ι → ℤ) →₀ Matrix n n ℂ) (v : ι → ℤ)
    (X : Matrix n n ℂ) (κ : ι → ℝ) :
    symb (k.sum fun w A ↦ Finsupp.single (w - v) (A * X)) κ =
      symb k κ * monoSymbol (-v) X κ := by
  rw [Finsupp.sum, symb_finset_sum, symb_eq_sum, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [symb_single, monoSymbol_mul, sub_eq_add_neg]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem cellTrace_sum_single_sub_mul (k : (ι → ℤ) →₀ Matrix n n ℂ) (v : ι → ℤ)
    (X : Matrix n n ℂ) :
    cellTrace (k.sum fun w A ↦ Finsupp.single (w - v) (A * X)) = (k v * X).trace := by
  classical
  simp only [cellTrace, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply,
    sub_eq_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hv
  · rfl
  · rw [Finsupp.notMem_support_iff.1 hv, zero_mul, Matrix.trace_zero]

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- **A finitely supported reduced kernel is determined by its symbol.** -/
theorem eq_of_symb_eq [Finite n] {k l : (ι → ℤ) →₀ Matrix n n ℂ}
    (h : ∀ κ, symb k κ = symb l κ) : k = l := by
  classical
  have := Fintype.ofFinite n
  ext1 v
  refine Matrix.ext_iff_trace_mul_right.2 fun X ↦ ?_
  rw [← cellTrace_sum_single_sub_mul, ← cellTrace_sum_single_sub_mul,
    ← integral_brillouinZone_symb, ← integral_brillouinZone_symb]
  simp only [symb_sum_single_sub_mul, h]

/-- **The reduced kernel of the lattice Laplacian** `2d δ₀ - ∑_μ (δ_{e_μ} + δ_{-e_μ})`, times the
identity. -/
noncomputable def laplaceKernel (ι n : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq n] :
    (ι → ℤ) →₀ Matrix n n ℂ :=
  ((2 * Fintype.card ι : ℕ) : ℂ) • Finsupp.single 0 1 -
    ∑ μ, (Finsupp.single (Pi.single μ 1) 1 + Finsupp.single (-Pi.single μ 1) 1)

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem symb_neg (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) : symb (-k) κ = -symb k κ := by
  rw [symb_eq_sum, symb_eq_sum, Finsupp.sum_neg_index (h := fun v A ↦ monoSymbol v A κ)
    (fun v ↦ monoSymbol_zero_right v κ),
    Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [monoSymbol]

omit [Fintype n] in
theorem symb_laplaceKernel (κ : ι → ℝ) :
    symb (laplaceKernel ι n) κ = (latticeLaplaceSymbol κ : ℂ) • 1 := by
  have hdot (μ : ι) (z : ℤ) : dotInt κ (Pi.single μ z) = κ μ * z := by
    simp [dotInt, Pi.single_apply]
  have hpair (μ : ι) : monoSymbol (Pi.single μ (1 : ℤ)) (1 : Matrix n n ℂ) κ +
      monoSymbol (-Pi.single μ (1 : ℤ)) (1 : Matrix n n ℂ) κ =
        ((2 * Real.cos (κ μ) : ℝ) : ℂ) • 1 := by
    rw [← Pi.single_neg, monoSymbol, monoSymbol, hdot, hdot, ← add_smul]
    congr 1
    push_cast
    rw [Complex.two_cos]
    ring_nf
  rw [laplaceKernel, sub_eq_add_neg, symb_add, symb_neg, symb_finset_sum]
  simp only [symb_add, Finsupp.smul_single, symb_single, hpair]
  rw [show monoSymbol 0 (((2 * Fintype.card ι : ℕ) : ℂ) • (1 : Matrix n n ℂ)) κ =
      ((2 * Fintype.card ι : ℕ) : ℂ) • 1 by simp [monoSymbol, dotInt]]
  rw [← Finset.sum_smul, ← sub_eq_add_neg, ← sub_smul]
  congr 1
  have hreal : ((2 * Fintype.card ι : ℕ) : ℝ) - ∑ μ, 2 * Real.cos (κ μ) =
      latticeLaplaceSymbol κ := by
    have h2 (μ : ι) : 4 * Real.sin (κ μ / 2) ^ 2 = 2 - 2 * Real.cos (κ μ) := by
      have := Real.cos_two_mul' (κ μ / 2)
      rw [show 2 * (κ μ / 2) = κ μ by ring] at this
      rw [this]
      nlinarith [Real.sin_sq_add_cos_sq (κ μ / 2)]
    simp only [latticeLaplaceSymbol, h2, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring
  rw [← hreal]
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem l1_neg (k : (ι → ℤ) →₀ Matrix n n ℂ) : l1 (-k) = l1 k := by
  simp only [l1, Finsupp.support_neg, Finsupp.neg_apply, norm_neg]

omit [Fintype ι] [DecidableEq ι] in
theorem norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.norm_id_le

/-- **The Laplacian is diagonally dominant**: `‖K_Δ - 2d δ₀‖₁ ≤ 2d`. -/
theorem l1_laplaceKernel_sub_le :
    l1 (laplaceKernel ι n - (((2 * Fintype.card ι : ℕ) : ℝ) : ℂ) • Finsupp.single 0 1) ≤
      2 * Fintype.card ι := by
  have e : laplaceKernel ι n - (((2 * Fintype.card ι : ℕ) : ℝ) : ℂ) • Finsupp.single 0 1 =
      -∑ μ, (Finsupp.single (Pi.single μ 1) 1 + Finsupp.single (-Pi.single μ 1) 1) := by
    rw [laplaceKernel, Complex.ofReal_natCast]
    exact sub_sub_cancel_left _ _
  rw [e, l1_neg]
  have h1 (μ : ι) : l1 (Finsupp.single (Pi.single μ 1 : ι → ℤ) (1 : Matrix n n ℂ) +
      Finsupp.single (-(Pi.single μ 1 : ι → ℤ)) 1) ≤ 2 := by
    have a := (l1_single_le (Pi.single μ 1 : ι → ℤ) (1 : Matrix n n ℂ)).trans norm_one_le
    have b := (l1_single_le (-(Pi.single μ 1 : ι → ℤ)) (1 : Matrix n n ℂ)).trans norm_one_le
    exact (l1_add_le _ _).trans (by linarith)
  refine (l1_finset_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun μ _ ↦ h1 μ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The proper-time logarithmic determinant per cell of a magnetic perturbation of the
lattice Laplacian, to second order**: if the kernel of order zero of the jet `J` of `h(s)` has
the symbol of the lattice Laplacian, then for every mass `m > 0` there are `s₀ > 0` and `C` with
`|L(s) - s L₁ - s² logDetCoeff Θ (symb k₁) (symb k₂) m| ≤ C |s|³`, `|s| ≤ s₀`: **the coefficient of
`s²` of the proper-time logarithmic determinant per cell of `H_s + m` is the coefficient of the
symbol calculus**. -/
theorem exists_abs_properTimeLogDet_sub_logDetCoeff_le [Nonempty ι] (Θ : ι → ι → ℝ)
    (hΘ : ∀ a b, Θ b a = -Θ a b) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3)
    (h₀ : ∀ κ, symb J.k₀ κ = (latticeLaplaceSymbol κ : ℂ) • 1) {m : ℝ} (hm : 0 < m) :
    ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
      |properTimeLogDet (s • intPhase Θ) (h s) (h 0) m - s * properTimeCoeff Θ J m 1 -
        s ^ 2 * MagneticSymbol.logDetCoeff Θ (symb J.k₁) (symb J.k₂) m| ≤ C * |s| ^ 3 := by
  have hk : J.k₀ = laplaceKernel ι n :=
    eq_of_symb_eq fun κ ↦ (h₀ κ).trans (symb_laplaceKernel κ).symm
  have hl : l1 (J.k₀ - (((2 * Fintype.card ι : ℕ) : ℝ) : ℂ) • Finsupp.single 0 1) ≤
      ((2 * Fintype.card ι : ℕ) : ℝ) := by
    rw [hk]
    exact (l1_laplaceKernel_sub_le).trans_eq (by push_cast; ring)
  have hA1 : (1 : ℝ) ≤ ((2 * Fintype.card ι : ℕ) : ℝ) := by
    have := Fintype.card_pos (α := ι)
    exact_mod_cast (by omega : 1 ≤ 2 * Fintype.card ι)
  obtain ⟨s₀, hs₀, C, hC⟩ := exists_abs_properTimeLogDet_sub_le Θ h J hJ hsupp hB hA1 le_rfl
    hl hm
  refine ⟨s₀, hs₀, C, fun s hs ↦ ?_⟩
  have e : MagneticSymbol.logDetCoeff Θ (symb J.k₁) (symb J.k₂) m = properTimeCoeff Θ J m 2 :=
    logDetCoeff_eq_properTime_heatCoeff Θ hΘ J h₀ hJ hm
  rw [e]
  exact hC s hs

/-- **The proper-time logarithmic determinant per cell of an exponential family to second
order**: if the symbol at `s = 0` of an exponential family is that of the lattice Laplacian,
there is a kernel jet `J` whose symbols are the value and the derivatives at `s = 0` of the
symbols of the family, such that for every `m > 0`, for small `s`,
`L(s) = s L₁ + s² logDetCoeff Θ (symb J.k₁) (symb J.k₂) m + O(|s|³)`. -/
theorem IsExpFamily.exists_properTimeLogDet [Nonempty ι] (Θ : ι → ι → ℝ)
    (hΘ : ∀ a b, Θ b a = -Θ a b) {f : ℝ → (ι → ℤ) →₀ Matrix n n ℂ} (hf : IsExpFamily f)
    (hε : ∀ κ, symb (f 0) κ = (latticeLaplaceSymbol κ : ℂ) • 1) :
    ∃ (J : KJet ι n) (D : ℝ → (ι → ℝ) → Matrix n n ℂ),
      (∀ κ, symb J.k₀ κ = (latticeLaplaceSymbol κ : ℂ) • 1) ∧
      (∃ r : ℕ, ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) ∧
      (∀ s κ ρ σ, HasDerivAt (fun t ↦ symb (f t) κ ρ σ) (D s κ ρ σ) s) ∧
      (∀ κ, D 0 κ = symb J.k₁ κ) ∧
      (∀ κ ρ σ, HasDerivAt (fun t ↦ D t κ ρ σ) (2 * symb J.k₂ κ ρ σ) 0) ∧
      ∀ m : ℝ, 0 < m → ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
        |properTimeLogDet (s • intPhase Θ) (f s) (f 0) m - s * properTimeCoeff Θ J m 1 -
          s ^ 2 * MagneticSymbol.logDetCoeff Θ (symb J.k₁) (symb J.k₂) m| ≤ C * |s| ^ 3 := by
  obtain ⟨J, r, M, B, D₀, hJ, hsupp, -, hB, h0, hD₀, hD₀0, hD₀2⟩ := hf.exists_jet
  refine ⟨J, D₀, fun κ ↦ (h0 κ).trans (hε κ), ⟨r, hJ⟩,
    fun s κ ρ σ ↦ hasDerivAt_matrix_apply (hD₀ s κ) ρ σ, hD₀0, fun κ ρ σ ↦ ?_, fun m hm ↦ ?_⟩
  · have := hasDerivAt_matrix_apply (hD₀2 κ) ρ σ
    simpa [Matrix.smul_apply] using this
  · exact exists_abs_properTimeLogDet_sub_logDetCoeff_le Θ hΘ f J hJ (fun s _ ↦ hsupp s) hB
      (fun κ ↦ (h0 κ).trans (hε κ)) hm

end Laplace

end MagneticKernel
