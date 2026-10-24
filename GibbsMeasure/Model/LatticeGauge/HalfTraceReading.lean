/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SecondMomentDecay
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.BilinearTsum
public import Mathlib.Analysis.Normed.Group.Tannery
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.DiscreteConvolution

/-!
# The typed reading of the half trace ([CA] §10.6 Lemma half-trace (c))

Kernels on the links of `ℤ^ι` (the Hessians at `U = 1` of local terms, in the directions
`t₀ δ_b`) are read through their second moments `secondMomentD` and the coefficient
`cfCoeffD` along the constant curvature field (`GibbsMeasure.Model.LatticeGauge.SecondMomentDecay`).

* `typedCurvatureForm h f = ¼ ∑_{μ, κ} (h_μ + h_κ) f_{κμ}²` (`= ½ ∑_{μ<κ}` for antisymmetric
  `f`), the curvature form `𝗍³(h; f)` of the orientation weights `h`;
  `cfCoeffD_eq_mul_typedCurvatureForm`: **the typed reading**: a moment-summable kernel with
  typed second moments `m_{μκ,νλ} = β (h_μ + h_κ) (δ_{μν} δ_{κλ} - δ_{μλ} δ_{κν})` has
  `cf = β 𝗍³(h; f)` (the `𝖵₃` adapter of RS7 §8.6, by `cfCoeffD_eq`).
* `gradientKernel P cell S K`: the Hessian kernel `∑_{b ∈ cell} ⟨S(b,c), K(b,c')⟩ +
  ⟨S(b,c'), K(b,c)⟩` at `1` of the local term `∑_{b ∈ cell} ⟨s(b), w(b)⟩` with
  `s(1) = w(1) = 0` (RS3 (8.5); `ContinuousLinearMap.hasFDerivAt_fderiv_bilinear_of_eq_zero`);
  `secondMomentD_gradientKernel_eq_zero`: **its second moments vanish** if the kernels of `s`
  annihilate the constant and the affine fields of each direction (zeroth and first moments,
  RS3 (8.6)); `momentSummable_gradientKernel`.
* `tsum_apply_constant_eq_zero_of_gradient`: **a kernel with finite first moment that
  annihilates the gradients of finitely supported functions annihilates the constant link
  fields** (RS7 §8.4, by compact cutoffs of the linear functions and dominated convergence; on
  `ZMod N` no linear gauge exists, hence the infinite lattice).
* `moments_eq_zero_of_double_factor`: **the double zero** (AFF-INF as repaired by the research
  note RS10 §7): a translation-covariant link kernel `S(b, c) = Θ(Ŝ(c - b))` with
  `Ŝ = B ⋆ (c A) ⋆ R`, `∑' B = ∑' A = 0` and summable first absolute moments has vanishing zeroth
  and first moments in every direction (`ContinuousLinearMap.discreteConv`, the Leibniz rule
  `ContinuousLinearMap.tsum_smul_discreteConv`); `tsum_ite_dir_translation`,
  `tsum_ite_dir_smul_translation` read the moments of `S` off those of `Ŝ`.
* `neg_mul_typedCurvatureForm_eq_neg_cfCoeffD`: **half-trace (c)**: if the response kernel is
  the half-trace kernel minus the first and plus the second gradient kernel, the gradient kernels
  have vanishing second moments, and the response has typed moments with coefficient `β`
  (so that the cut-free number is `𝗆° = -β`), then `𝗆° 𝗍³(h; f) = -cf[ψ](f)`.

The parity step of [CA] Proposition vertex-response is not used (RS3 §8): the response is the
second coefficient of a logarithmic integral, the response jet `MeasureTheory.responseJet`
(`MeasureTheory.isLittleO_integral_div_integral_sub`), whose Gaussian value is
`ProbabilityTheory.responseJet_vertex_eq`.

**Not in this file** (the concrete leaves of RS7 §8.7): the identification of Bałaban's
fluctuation objects (`OBJ-CARRIER`: `C`, `C^{(j)}`, `V^{(j)}`, the chart, `h C̃^{(2)}`), the
factorization `Ds(1) = (d H_j)† c_h (d H_j) D V^{(j)}(1)` of the response kernel with
`∑' d H_j = 0` and the first moments of its factors (the premises of
`moments_eq_zero_of_double_factor`; no affine reproduction is needed), the gauge covariance of
`w₁`, `w₂` (`W-EQV`, which gives the gradient annihilation of their kernels), and the concrete
local Hessians with their decay and signed-permutation equivariance (`RW2-EQV`, which gives the
moment summability and the typed form of the moments).

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (the one-loop number as a half trace),
  Lemma (terms linear in a vertex gradient drop).
-/

@[expose] public section

open Finset Filter Topology

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The typed curvature form and the typed reading -/

/-- **The typed curvature form** `𝗍³(h; f) = ¼ ∑_{μ, κ} (h_μ + h_κ) f_{κμ}²`, which is
`½ ∑_{μ<κ} (h_μ + h_κ) f_{κμ}²` for antisymmetric `f`. -/
noncomputable def typedCurvatureForm (h : ι → ℝ) (f : ι → ι → ℝ) : ℝ :=
  1 / 4 * ∑ μ, ∑ κ, (h μ + h κ) * f κ μ ^ 2

omit [DecidableEq ι] in
theorem typedCurvatureForm_smul (h : ι → ℝ) (f : ι → ι → ℝ) (t : ℝ) :
    typedCurvatureForm h (t • f) = t ^ 2 * typedCurvatureForm h f := by
  simp only [typedCurvatureForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
  ring

/-- **The typed reading** (RS7 §8.6): a moment-summable kernel with typed second moments
`m_{μκ,νλ} = β (h_μ + h_κ) (δ_{μν} δ_{κλ} - δ_{μλ} δ_{κν})` has coefficient
`cf = β 𝗍³(h; f)` along the constant curvature field of every antisymmetric `f`. -/
theorem cfCoeffD_eq_mul_typedCurvatureForm {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (hK : MomentSummable K) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) {β : ℝ} {h : ι → ℝ}
    (hm : ∀ μ κ ν l, secondMomentD K μ κ ν l =
      β * (h μ + h κ) * ((if μ = ν ∧ κ = l then 1 else 0) - (if μ = l ∧ κ = ν then 1 else 0))) :
    cfCoeffD K f = β * typedCurvatureForm h f := by
  rw [cfCoeffD_eq hK]
  simp_rw [hm]
  have key (κ μ : ι) : ∑ l, ∑ ν, f κ μ * f l ν * (β * (h μ + h κ) *
      ((if μ = ν ∧ κ = l then 1 else 0) - (if μ = l ∧ κ = ν then 1 else 0))) =
      2 * β * ((h μ + h κ) * f κ μ ^ 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ite_and, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [hf κ μ]
    ring
  simp_rw [key, typedCurvatureForm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
  ring

/-! ### Additivity of the second moments -/

theorem secondMomentD_add_sub {K₀ K₁ K₂ : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (h₀ : MomentSummable K₀) (h₁ : MomentSummable K₁) (h₂ : MomentSummable K₂) (μ κ ν l : ι) :
    secondMomentD (fun c c' ↦ K₀ c c' - K₁ c c' + K₂ c c') μ κ ν l =
      secondMomentD K₀ μ κ ν l - secondMomentD K₁ μ κ ν l + secondMomentD K₂ μ κ ν l := by
  have s (K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ) (hK : MomentSummable K) :=
    hK.summable_ite_mul_mul μ ν (a := fun p ↦ (p.1.site κ : ℝ)) (b := fun p ↦ (p.2.site l : ℝ))
      (fun p ↦ abs_site_fst_le p κ) (fun p ↦ abs_site_snd_le p l)
  simp only [secondMomentD]
  rw [← ((s K₀ h₀).tsum_sub (s K₁ h₁)), ← ((s K₀ h₀).sub (s K₁ h₁)).tsum_add (s K₂ h₂)]
  refine tsum_congr fun p ↦ ?_
  split_ifs <;> ring

/-! ### The kernel of a gradient term -/

section Gradient

variable {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]

/-- **The Hessian kernel of a gradient term** (RS3 (8.5)): for the local term
`∑_{b ∈ cell} ⟨s(b), w(b)⟩` with `s(1) = w(1) = 0` and derivative kernels
`S(b,c) = Ds(1)(b)[δ_c]`, `K(b,c) = Dw(1)(b)[δ_c]`, the kernel
`∑_{b ∈ cell} ⟨S(b,c), K(b,c')⟩ + ⟨S(b,c'), K(b,c)⟩`. -/
noncomputable def gradientKernel (P : M →L[ℝ] N →L[ℝ] ℝ) (cell : Finset (LatticeLink (ι → ℤ) ι))
    (S : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → M)
    (K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → N) (c c' : LatticeLink (ι → ℤ) ι) : ℝ :=
  ∑ b ∈ cell, (P (S b c) (K b c') + P (S b c') (K b c))

omit [CompleteSpace M] [CompleteSpace N] in
/-- A moment-weighted family dominates its direction-filtered first moments. -/
theorem summable_norm_ite_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : LatticeLink (ι → ℤ) ι → E} (hF : Summable fun c ↦ ‖F c‖ * (1 + oneNorm c.site) ^ 2)
    (μ ρ : ι) :
    Summable fun c : LatticeLink (ι → ℤ) ι ↦ ‖if c.dir = μ then (c.site ρ : ℝ) • F c else 0‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun c ↦ ?_) hF
  have h1 := abs_le_oneNorm c.site ρ
  have h0 := oneNorm_nonneg c.site
  have hw : (1 + oneNorm c.site) ≤ (1 + oneNorm c.site) ^ 2 := by nlinarith
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    have := norm_nonneg (F c)
    calc ‖F c‖ * |(c.site ρ : ℝ)| ≤ ‖F c‖ * (1 + oneNorm c.site) := by gcongr; linarith
      _ ≤ ‖F c‖ * (1 + oneNorm c.site) ^ 2 := by gcongr
  · simp only [norm_zero]
    positivity

/-- **The second moments of a gradient kernel vanish** (RS3 (8.6)–(8.8)): if, for every `b` in
the cell and every direction `μ`, the kernel `S(b, ·)` restricted to the links along `μ`
annihilates the constant field and the coordinate fields `c ↦ (x_c - x_b)_ρ`, then every
second moment of `gradientKernel P cell S K` vanishes. The kernels `S(b, ·)` and `K(b, ·)` are
assumed summable with the weight `(1 + |x_c|₁)²`. -/
theorem secondMomentD_gradientKernel_eq_zero (P : M →L[ℝ] N →L[ℝ] ℝ)
    {cell : Finset (LatticeLink (ι → ℤ) ι)} {S : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → M}
    {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → N}
    (hS : ∀ b ∈ cell, Summable fun c ↦ ‖S b c‖ * (1 + oneNorm c.site) ^ 2)
    (hK : ∀ b ∈ cell, Summable fun c ↦ ‖K b c‖ * (1 + oneNorm c.site) ^ 2)
    (hS₀ : ∀ b ∈ cell, ∀ μ, ∑' c, (if c.dir = μ then S b c else 0) = 0)
    (hS₁ : ∀ b ∈ cell, ∀ μ ρ,
      ∑' c, (if c.dir = μ then ((c.site ρ : ℝ) - b.site ρ) • S b c else 0) = 0)
    (μ κ ν l : ι) : secondMomentD (gradientKernel P cell S K) μ κ ν l = 0 := by
  -- the absolute first moments of `S`
  have hS₂ (b) (hb : b ∈ cell) (μ ρ : ι) :
      ∑' c, (if c.dir = μ then (c.site ρ : ℝ) • S b c else 0) = 0 := by
    have hz : Summable fun c : LatticeLink (ι → ℤ) ι ↦ if c.dir = μ then S b c else 0 := by
      have h0 := summable_norm_ite_smul (F := S b) (hS b hb) μ ρ
      refine Summable.of_norm_bounded (g := fun c ↦ ‖S b c‖ * (1 + oneNorm c.site) ^ 2)
        (hS b hb) fun c ↦ ?_
      have : 1 ≤ (1 + oneNorm c.site) ^ 2 := by nlinarith [oneNorm_nonneg c.site]
      split_ifs
      · nlinarith [norm_nonneg (S b c)]
      · simp only [norm_zero]; positivity
    have h1 := (summable_norm_ite_smul (F := S b) (hS b hb) μ ρ).of_norm
    have e : ∀ c : LatticeLink (ι → ℤ) ι, (if c.dir = μ then (c.site ρ : ℝ) • S b c else 0) =
        (if c.dir = μ then ((c.site ρ : ℝ) - b.site ρ) • S b c else 0) +
          (b.site ρ : ℝ) • (if c.dir = μ then S b c else 0) := by
      intro c
      split_ifs
      · rw [sub_smul]; abel
      · simp
    have hsub : Summable fun c : LatticeLink (ι → ℤ) ι ↦
        if c.dir = μ then ((c.site ρ : ℝ) - b.site ρ) • S b c else 0 := by
      have := h1.sub (hz.const_smul (b.site ρ : ℝ))
      refine this.congr fun c ↦ ?_
      split_ifs
      · rw [sub_smul]
      · simp
    simp_rw [e]
    rw [hsub.tsum_add (hz.const_smul _), hz.tsum_const_smul, hS₁ b hb μ ρ, hS₀ b hb μ,
      smul_zero, add_zero]
  -- the summand as a finite sum of products
  have hpt (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) :
      (if p.1.dir = μ ∧ p.2.dir = ν then
        gradientKernel P cell S K p.1 p.2 * (p.1.site κ : ℝ) * (p.2.site l : ℝ) else 0) =
      ∑ b ∈ cell, (P (if p.1.dir = μ then (p.1.site κ : ℝ) • S b p.1 else 0)
          (if p.2.dir = ν then (p.2.site l : ℝ) • K b p.2 else 0) +
        P (if p.2.dir = ν then (p.2.site l : ℝ) • S b p.2 else 0)
          (if p.1.dir = μ then (p.1.site κ : ℝ) • K b p.1 else 0)) := by
    obtain ⟨c, c'⟩ := p
    by_cases h1 : c.dir = μ <;> by_cases h2 : c'.dir = ν
    · simp only [h1, h2, and_self, ite_true, gradientKernel, Finset.sum_mul, map_smul,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have f₁ (b) (hb : b ∈ cell) := P.summable_norm_prod_apply_apply
    (summable_norm_ite_smul (hS b hb) μ κ) (summable_norm_ite_smul (hK b hb) ν l)
  have f₂ (b) (hb : b ∈ cell) := P.summable_norm_prod_apply_apply
    (summable_norm_ite_smul (hS b hb) ν l) (summable_norm_ite_smul (hK b hb) μ κ)
  have f₂' (b) (hb : b ∈ cell) : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      P (if p.2.dir = ν then (p.2.site l : ℝ) • S b p.2 else 0)
        (if p.1.dir = μ then (p.1.site κ : ℝ) • K b p.1 else 0) :=
    ((Equiv.prodComm _ _).summable_iff.2 (f₂ b hb).of_norm)
  rw [secondMomentD]
  simp_rw [hpt]
  rw [Summable.tsum_finsetSum fun b hb ↦ (f₁ b hb).of_norm.add (f₂' b hb)]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  rw [(f₁ b hb).of_norm.tsum_add (f₂' b hb), P.tsum_prod_apply_apply
    (summable_norm_ite_smul (hS b hb) μ κ) (summable_norm_ite_smul (hK b hb) ν l), hS₂ b hb μ κ,
    map_zero, zero_apply, zero_add]
  have hswap := (Equiv.prodComm (LatticeLink (ι → ℤ) ι) (LatticeLink (ι → ℤ) ι)).tsum_eq
    (fun q ↦ P (if q.1.dir = ν then (q.1.site l : ℝ) • S b q.1 else 0)
      (if q.2.dir = μ then (q.2.site κ : ℝ) • K b q.2 else 0))
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hswap
  refine hswap.trans ?_
  rw [P.tsum_prod_apply_apply (summable_norm_ite_smul (hS b hb) ν l)
    (summable_norm_ite_smul (hK b hb) μ κ), hS₂ b hb ν l, map_zero,
    zero_apply]

omit [DecidableEq ι] [CompleteSpace M] [CompleteSpace N] in
/-- **A gradient kernel is moment summable** if its factors are summable with the weight
`(1 + |x_c|₁)²`. -/
theorem momentSummable_gradientKernel (P : M →L[ℝ] N →L[ℝ] ℝ)
    {cell : Finset (LatticeLink (ι → ℤ) ι)} {S : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → M}
    {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → N}
    (hS : ∀ b ∈ cell, Summable fun c ↦ ‖S b c‖ * (1 + oneNorm c.site) ^ 2)
    (hK : ∀ b ∈ cell, Summable fun c ↦ ‖K b c‖ * (1 + oneNorm c.site) ^ 2) :
    MomentSummable (gradientKernel P cell S K) := by
  unfold MomentSummable
  set w : LatticeLink (ι → ℤ) ι → ℝ := fun c ↦ (1 + oneNorm c.site) ^ 2 with hw
  have hsum := summable_sum fun b hb ↦
    (((hS b hb).mul_of_nonneg (hK b hb) (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_left
      ‖P‖).add
    (((hK b hb).mul_of_nonneg (hS b hb) (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_left
      ‖P‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hsum
  have h0 := oneNorm_nonneg p.1.site
  have h1 := oneNorm_nonneg p.2.site
  have hww : (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 ≤ w p.1 * w p.2 := by
    simp only [hw, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hwp : 0 ≤ (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 := sq_nonneg _
  calc |gradientKernel P cell S K p.1 p.2| * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2
      ≤ (∑ b ∈ cell, (‖P‖ * ‖S b p.1‖ * ‖K b p.2‖ + ‖P‖ * ‖S b p.2‖ * ‖K b p.1‖)) *
          (w p.1 * w p.2) := by
        refine mul_le_mul ?_ hww hwp (Finset.sum_nonneg fun b _ ↦ by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [← Real.norm_eq_abs]; exact P.le_opNorm₂ _ _
        · rw [← Real.norm_eq_abs]; exact P.le_opNorm₂ _ _
    _ = ∑ b ∈ cell, (‖P‖ * (‖S b p.1‖ * w p.1 * (‖K b p.2‖ * w p.2)) +
          ‖P‖ * (‖K b p.1‖ * w p.1 * (‖S b p.2‖ * w p.2))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ ↦ by ring

/-! ### Gauge-covariant kernels annihilate the constant link fields -/

omit [CompleteSpace M] in
/-- **A kernel annihilating the gradients of finitely supported functions annihilates the
constant link fields** (RS7 §8.4): if `∑_c ‖K(c)‖ (1 + |x_c|₁) < ∞` and
`∑_c K(c) (λ(x_c + e_c) - λ(x_c)) = 0` for every finitely supported `λ` (the derivative at `1`
of a gauge-covariant map vanishing at `1`, along the infinitesimal gauge transformations), then
`∑_c K(c) ξ_{dir c} = 0` for every constant field `ξ`. Proof: the gradients of the cutoffs
`λ_R(x) = 1_{|x|₁ ≤ R} ∑_ν x_ν ξ_ν` converge to `ξ`, dominated by `2 (1 + |x_c|₁) ∑ ‖ξ‖`. -/
theorem tsum_apply_constant_eq_zero_of_gradient (K : LatticeLink (ι → ℤ) ι → M →L[ℝ] N)
    (hK : Summable fun c ↦ ‖K c‖ * (1 + oneNorm c.site))
    (hgrad : ∀ g : (ι → ℤ) → M, (Function.support g).Finite →
      ∑' c, K c (g (c.site + Pi.single c.dir 1) - g c.site) = 0) (ξ : ι → M) :
    ∑' c, K c (ξ c.dir) = 0 := by
  set C : ℝ := ∑ ν, ‖ξ ν‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set g : ℕ → (ι → ℤ) → M := fun R x ↦ if oneNorm x ≤ R then ∑ ν, (x ν : ℝ) • ξ ν else 0
  have hg_le (R : ℕ) (x : ι → ℤ) : ‖g R x‖ ≤ oneNorm x * C := by
    simp only [g]
    split_ifs
    · refine (norm_sum_le _ _).trans ?_
      rw [hC, Finset.mul_sum]
      refine Finset.sum_le_sum fun ν _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le_oneNorm x ν) (norm_nonneg _)
    · simp only [norm_zero]
      exact mul_nonneg (oneNorm_nonneg x) hC0
  have hsupp (R : ℕ) : (Function.support (g R)).Finite := by
    refine Set.Finite.subset (Set.Finite.pi (t := fun _ : ι ↦ Set.Icc (-(R : ℤ)) R)
      fun _ ↦ Set.finite_Icc _ _) fun x hx ↦ ?_
    simp only [Function.mem_support, g] at hx
    split_ifs at hx with h
    · simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
      intro i
      have h1 := (abs_le_oneNorm x i).trans h
      have h2 : |x i| ≤ (R : ℤ) := by exact_mod_cast h1
      exact abs_le.1 h2
    · exact absurd rfl hx
  have hone (x : ι → ℤ) (μ : ι) : oneNorm (x + Pi.single μ 1) ≤ oneNorm x + 1 := by
    simp only [oneNorm, ← Finset.sum_erase_add _ _ (Finset.mem_univ μ)]
    have he : ∑ i ∈ Finset.univ.erase μ, |(((x + Pi.single μ 1 : ι → ℤ) i : ℤ) : ℝ)| =
        ∑ i ∈ Finset.univ.erase μ, |(x i : ℝ)| :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    rw [he]
    simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one]
    linarith [abs_add_le (x μ : ℝ) 1, abs_one (α := ℝ)]
  -- pointwise convergence
  have hlim (c : LatticeLink (ι → ℤ) ι) : Tendsto
      (fun R ↦ K c (g R (c.site + Pi.single c.dir 1) - g R c.site)) atTop (𝓝 (K c (ξ c.dir))) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨R₀, hR₀⟩ := exists_nat_ge (oneNorm c.site + 1)
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hR' : (R₀ : ℝ) ≤ R := by exact_mod_cast hR
    have h1 : oneNorm (c.site + Pi.single c.dir 1) ≤ R := by linarith [hone c.site c.dir]
    have h2 : oneNorm c.site ≤ R := by linarith
    simp only [g, h1, h2, ite_true]
    congr 1
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single c.dir]
    · simp [add_smul]
    · intro ν _ hν
      simp [Pi.single_eq_of_ne hν]
    · simp
  -- domination
  have hbound : ∀ R (c : LatticeLink (ι → ℤ) ι),
      ‖K c (g R (c.site + Pi.single c.dir 1) - g R c.site)‖ ≤
        2 * C * (‖K c‖ * (1 + oneNorm c.site)) := by
    intro R c
    refine (K c).le_opNorm _ |>.trans ?_
    have h1 := hg_le R (c.site + Pi.single c.dir 1)
    have h2 := hg_le R c.site
    have h3 := hone c.site c.dir
    have h4 := oneNorm_nonneg c.site
    have hn : ‖g R (c.site + Pi.single c.dir 1) - g R c.site‖ ≤ 2 * C * (1 + oneNorm c.site) := by
      refine (norm_sub_le _ _).trans ?_
      nlinarith
    calc ‖K c‖ * ‖g R (c.site + Pi.single c.dir 1) - g R c.site‖
        ≤ ‖K c‖ * (2 * C * (1 + oneNorm c.site)) :=
          mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = 2 * C * (‖K c‖ * (1 + oneNorm c.site)) := by ring
  have ht := tendsto_tsum_of_dominated_convergence (hK.mul_left (2 * C)) hlim
    (Eventually.of_forall hbound)
  have hzero : (fun R ↦ ∑' c, K c (g R (c.site + Pi.single c.dir 1) - g R c.site)) = fun _ ↦ 0 :=
    funext fun R ↦ hgrad (g R) (hsupp R)
  rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Gradient

/-! ### Translation-covariant kernels and the double zero -/

section Translation

omit [Fintype ι] in
/-- Sums over the links of one direction are sums over the sites. -/
theorem tsum_ite_dir_eq {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (F : LatticeLink (ι → ℤ) ι → α) (μ : ι) :
    ∑' c, (if c.dir = μ then F c else 0) = ∑' x, F ⟨x, μ⟩ := by
  have hinj : Function.Injective fun x : ι → ℤ ↦ (⟨x, μ⟩ : LatticeLink (ι → ℤ) ι) :=
    fun x y h ↦ (LatticeLink.mk.inj h).1
  rw [← hinj.tsum_eq]
  · simp
  · intro c hc
    have h : c.dir = μ := by
      by_contra h
      exact hc (by simp [h])
    exact ⟨c.site, by rw [← h]⟩

variable {M U Y : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [Fintype ι] in
/-- **The zeroth moment of a translation-covariant link kernel**
`S(b, c) = Θ_{b.dir, c.dir}(Ŝ(c.site - b.site))`: in each direction it is `Θ` of the total mass
`∑' Ŝ`. -/
theorem tsum_ite_dir_translation (Θ : ι → ι → (U →L[ℝ] Y) →L[ℝ] M) {Ŝ : (ι → ℤ) → U →L[ℝ] Y}
    (hŜ : Summable fun z ↦ ‖Ŝ z‖) (b : LatticeLink (ι → ℤ) ι) (μ : ι) :
    ∑' c : LatticeLink (ι → ℤ) ι, (if c.dir = μ then Θ b.dir c.dir (Ŝ (c.site - b.site))
      else 0) = Θ b.dir μ (∑' z, Ŝ z) := by
  rw [tsum_ite_dir_eq]
  have hs : Summable fun x ↦ Ŝ (x - b.site) :=
    ((Equiv.subRight b.site).summable_iff.2 hŜ.of_norm)
  rw [← (Θ b.dir μ).map_tsum hs]
  congr 1
  exact (Equiv.subRight b.site).tsum_eq Ŝ

omit [Fintype ι] in
/-- **The first moment of a translation-covariant link kernel**: in each direction,
`∑' c, (c_ρ - b_ρ) S(b, c) = Θ_{b.dir, μ}(∑' z, z_ρ Ŝ(z))`. -/
theorem tsum_ite_dir_smul_translation (Θ : ι → ι → (U →L[ℝ] Y) →L[ℝ] M)
    {Ŝ : (ι → ℤ) → U →L[ℝ] Y} (ρ : ι) (hŜ : Summable fun z ↦ ‖((z ρ : ℤ) : ℝ) • Ŝ z‖)
    (b : LatticeLink (ι → ℤ) ι) (μ : ι) :
    ∑' c : LatticeLink (ι → ℤ) ι, (if c.dir = μ then
      ((c.site ρ : ℝ) - b.site ρ) • Θ b.dir c.dir (Ŝ (c.site - b.site)) else 0) =
        Θ b.dir μ (∑' z, ((z ρ : ℤ) : ℝ) • Ŝ z) := by
  rw [tsum_ite_dir_eq]
  have hs : Summable fun x ↦ (((x - b.site) ρ : ℤ) : ℝ) • Ŝ (x - b.site) :=
    ((Equiv.subRight b.site).summable_iff.2 hŜ.of_norm)
  have e : ∀ x : ι → ℤ, ((x ρ : ℝ) - b.site ρ) • Θ b.dir μ (Ŝ (x - b.site)) =
      Θ b.dir μ ((((x - b.site) ρ : ℤ) : ℝ) • Ŝ (x - b.site)) := fun x ↦ by
    rw [map_smul, Pi.sub_apply, Int.cast_sub]
  simp_rw [e]
  rw [← (Θ b.dir μ).map_tsum hs]
  congr 1
  exact (Equiv.subRight b.site).tsum_eq (fun z ↦ ((z ρ : ℤ) : ℝ) • Ŝ z)

/-- The coordinate `z ↦ z_ρ` of `ℤ^ι` as an additive weight. -/
noncomputable def coordWeight (ρ : ι) : (ι → ℤ) →+ ℝ :=
  (Int.castAddHom ℝ).comp (Pi.evalAddMonoidHom (fun _ : ι ↦ ℤ) ρ)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem coordWeight_apply (ρ : ι) (z : ι → ℤ) : coordWeight ρ z = (z ρ : ℝ) :=
  rfl

omit [DecidableEq ι] in
theorem summable_coordWeight_of_oneNorm {α : Type*} [SeminormedAddCommGroup α] {K : (ι → ℤ) → α}
    (hK : Summable fun z ↦ (1 + oneNorm z) * ‖K z‖) (ρ : ι) :
    Summable fun z ↦ (1 + ‖coordWeight ρ z‖) * ‖K z‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using abs_le_oneNorm z ρ) (norm_nonneg _)) hK

variable {V X X' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [CompleteSpace X'] [CompleteSpace U]

/-- **The double zero gives the moments of the response** (AFF-INF as repaired in the research
note RS10 §7): for `Ŝ = B ⋆ (c A) ⋆ R` with `∑' B = 0` and `∑' A = 0` (`A = d H_j` annihilates
the direction-constant fields; `B = A†`, `ContinuousLinearMap.tsum_adjoint_neg`) and summable
first absolute moments, the link kernel `S(b, c) = Θ_{b.dir, c.dir}(Ŝ(c.site - b.site))` has
vanishing zeroth and first moments in every direction: the hypotheses `hS₀`, `hS₁` of
`secondMomentD_gradientKernel_eq_zero`. No affine reproduction on a torus is used. -/
theorem moments_eq_zero_of_double_factor (Θ : ι → ι → (U →L[ℝ] Y) →L[ℝ] M) (c : X →L[ℝ] X')
    {B : (ι → ℤ) → X' →L[ℝ] Y} {A : (ι → ℤ) → V →L[ℝ] X} {R : (ι → ℤ) → U →L[ℝ] V}
    (hB : Summable fun z ↦ (1 + oneNorm z) * ‖B z‖)
    (hA : Summable fun z ↦ (1 + oneNorm z) * ‖A z‖)
    (hR : Summable fun z ↦ (1 + oneNorm z) * ‖R z‖) (hB0 : ∑' z, B z = 0) (hA0 : ∑' z, A z = 0)
    (b : LatticeLink (ι → ℤ) ι) :
    (∀ μ, ∑' c' : LatticeLink (ι → ℤ) ι, (if c'.dir = μ then
      Θ b.dir c'.dir (ContinuousLinearMap.discreteConv (ContinuousLinearMap.compL ℝ U X' Y) B
        (ContinuousLinearMap.discreteConv (ContinuousLinearMap.compL ℝ U V X')
          (fun z ↦ c ∘L A z) R) (c'.site - b.site)) else 0) = 0) ∧
    (∀ μ ρ, ∑' c' : LatticeLink (ι → ℤ) ι, (if c'.dir = μ then ((c'.site ρ : ℝ) - b.site ρ) •
      Θ b.dir c'.dir (ContinuousLinearMap.discreteConv (ContinuousLinearMap.compL ℝ U X' Y) B
        (ContinuousLinearMap.discreteConv (ContinuousLinearMap.compL ℝ U V X')
          (fun z ↦ c ∘L A z) R) (c'.site - b.site)) else 0) = 0) := by
  set K := ContinuousLinearMap.discreteConv (ContinuousLinearMap.compL ℝ U V X')
    (fun z ↦ c ∘L A z) R
  set S := ContinuousLinearMap.discreteConv (ContinuousLinearMap.compL ℝ U X' Y) B K
  -- the weights `1 + |z_ρ|`
  have hw (ρ : ι) := ContinuousLinearMap.tsum_eq_zero_and_tsum_smul_eq_zero_of_double_factor
    (coordWeight ρ) c (summable_coordWeight_of_oneNorm hB ρ)
    (summable_coordWeight_of_oneNorm hA ρ) (summable_coordWeight_of_oneNorm hR ρ) hB0 hA0
  have hcA := ContinuousLinearMap.summable_one_add_mul_norm_comp (0 : (ι → ℤ) →+ ℝ) c
    (by simpa using (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦
      le_mul_of_one_le_left (norm_nonneg _) (by linarith [oneNorm_nonneg z])) hA))
  have hR₀ : Summable fun z ↦ (1 + ‖(0 : (ι → ℤ) →+ ℝ) z‖) * ‖R z‖ := by
    simpa using (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦
      le_mul_of_one_le_left (norm_nonneg _) (by linarith [oneNorm_nonneg z])) hR)
  have hB₀ : Summable fun z ↦ (1 + ‖(0 : (ι → ℤ) →+ ℝ) z‖) * ‖B z‖ := by
    simpa using (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦
      le_mul_of_one_le_left (norm_nonneg _) (by linarith [oneNorm_nonneg z])) hB)
  have hK := (ContinuousLinearMap.compL ℝ U V X').summable_one_add_mul_norm_discreteConv 0 hcA hR₀
  have hS := (ContinuousLinearMap.compL ℝ U X' Y).summable_one_add_mul_norm_discreteConv 0 hB₀ hK
  have hS₀ : Summable fun z ↦ ‖S z‖ := by simpa using hS
  have hzero := (ContinuousLinearMap.tsum_eq_zero_and_tsum_smul_eq_zero_of_double_factor
    (0 : (ι → ℤ) →+ ℝ) c hB₀ (by simpa using (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun z ↦ le_mul_of_one_le_left (norm_nonneg _) (by linarith [oneNorm_nonneg z])) hA))
    hR₀ hB0 hA0).1
  refine ⟨fun μ ↦ ?_, fun μ ρ ↦ ?_⟩
  · rw [tsum_ite_dir_translation Θ hS₀ b μ, hzero, map_zero]
  · have hSρ : Summable fun z ↦ ‖((z ρ : ℤ) : ℝ) • S z‖ := by
      have h := (ContinuousLinearMap.compL ℝ U X' Y).summable_one_add_mul_norm_discreteConv
        (coordWeight ρ) (summable_coordWeight_of_oneNorm hB ρ)
        ((ContinuousLinearMap.compL ℝ U V X').summable_one_add_mul_norm_discreteConv
          (coordWeight ρ) (ContinuousLinearMap.summable_one_add_mul_norm_comp (coordWeight ρ) c
            (summable_coordWeight_of_oneNorm hA ρ)) (summable_coordWeight_of_oneNorm hR ρ))
      have := ContinuousLinearMap.summable_norm_smul (coordWeight ρ) h
      simpa using this
    rw [tsum_ite_dir_smul_translation Θ ρ hSρ b μ]
    have := (hw ρ).2
    simp only [coordWeight_apply] at this
    rw [this, map_zero]

end Translation

/-! ### Half-trace (c) -/

/-- **Half-trace (c), the typed reading** ([CA] §10.6, Lemma half-trace (c); RS3 §8.4,
RS7 §8): let the response kernel `K_R` be the half-trace kernel `K_Ψ` minus the gradient kernel
`K₁` plus the gradient kernel `K₂` (RS3 (8.4), the Hessians at `1` of
`½ Tr (𝒢_P ∇²𝒮) - ⟨∇𝒮, w₁⟩ + ⟨∇𝒮, w₂⟩`), all moment summable, with vanishing second
moments of `K₁` and `K₂` (`secondMomentD_gradientKernel_eq_zero`). If the second moments of the
response are typed with coefficient `β`, so that the cut-free number is `𝗆° = -β`, then
`𝗆° 𝗍³(h; f) = -cf[ψ](f)` for every antisymmetric `f`; at the scale `ℓ` take `ℓ² f`
(`typedCurvatureForm_smul`). -/
theorem neg_mul_typedCurvatureForm_eq_neg_cfCoeffD
    {KR KΨ K₁ K₂ : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (hΨ : MomentSummable KΨ) (h₁ : MomentSummable K₁) (h₂ : MomentSummable K₂)
    (hsplit : KR = fun c c' ↦ KΨ c c' - K₁ c c' + K₂ c c')
    (hm₁ : ∀ μ κ ν l, secondMomentD K₁ μ κ ν l = 0) (hm₂ : ∀ μ κ ν l, secondMomentD K₂ μ κ ν l = 0)
    {β : ℝ} {h : ι → ℝ}
    (htyped : ∀ μ κ ν l, secondMomentD KR μ κ ν l =
      β * (h μ + h κ) * ((if μ = ν ∧ κ = l then 1 else 0) - (if μ = l ∧ κ = ν then 1 else 0)))
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) :
    -β * typedCurvatureForm h f = -cfCoeffD KΨ f := by
  have hΨm (μ κ ν l : ι) : secondMomentD KΨ μ κ ν l =
      β * (h μ + h κ) * ((if μ = ν ∧ κ = l then 1 else 0) - (if μ = l ∧ κ = ν then 1 else 0)) := by
    rw [← htyped, hsplit, secondMomentD_add_sub hΨ h₁ h₂, hm₁, hm₂, sub_zero, add_zero]
  rw [cfCoeffD_eq_mul_typedCurvatureForm hΨ hf hΨm]
  ring

end LatticeGauge
