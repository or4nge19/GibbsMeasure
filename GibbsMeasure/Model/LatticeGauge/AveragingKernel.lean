/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauBloch
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockMeanPropagator
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlockKernel
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincare

/-!
# The reduced kernels of the block averages

The straight-line average `Q` (`torusLineAverage`), the block mean `Q′` (`torusSiteAverage`)
and the fine gradient `∇` of the torus `(ℤ/ℓN)^ι` blocked to `(ℤ/N)^ι`, read on the block charts
of `LatticeGauge.Abelian.LandauBloch`, are the periodizations to `(ℤ/N)^ι` of three reduced
kernels of the coarse lattice that do not depend on `N`: the block kernels
(`MagneticKernel.blockKernel`) of the stencils `lineAverageStencil`, `siteAverageStencil`,
`gradientStencil` (`chartMatrix_lineAverage`, `chartMatrix_siteAverage`, `chartMatrix_gradient`).
Hence (`blochSymbol_chartLineAverage`, `blochSymbol_chartSiteAverage`,
`blochSymbol_chartGradient`) **their Bloch symbols at the coarse momenta `p` of every torus are
one family of symbols on `ℝ^ι` at `2π p / N`** (`MagneticKernel.blockKernelSymbol`): the
degree-zero coefficients of the averaging jets `Q`, `Q′`, `D` of
`MagneticSymbol.averagingRegulator`, read at the torus momenta.

* `blockKernelSymbol_siteAverageStencil`: `Q̂′(K) = ℓ^{-d} (1, …, 1)` at every `K`.
* `blockKernelSymbol_gradientStencil_apply`, `gradient_mulVec_of_interior`: the fine gradient in
  the symbol; on the links inside the block it is the plain difference.
* `sum_norm_sq_le_gradient_siteAverage`, `gradient_siteAverage_coercive`: **WB-5 in the
  symbol**, `‖c‖² ≤ max(d/2, 1) (ℓ² ‖∇̂ c‖² + ℓ^d |Q̂′ c|²)` and
  `(ℓ∇)*(ℓ∇) + ℓ^d Q′*Q′ ≥ (2 max(d/2, 1))⁻¹ (1 + (ℓ∇)*(ℓ∇))` at every coarse momentum, uniformly
  in `ℓ`, from the Poincaré inequality on the box (`sum_norm_sub_mean_sq_le_boxEnergy`).
* `blockMeanFormSymbol`, `blochSymbol_chartBlockMeanForm`: the symbol of
  `B = (ℓ∇)*(ℓ∇) + a ℓ^d Q′*Q′` (`blockMeanForm`); `mul_norm_sq_le_re_blockMeanFormSymbol`: it is
  uniformly positive definite.
* `blockMeanPropagatorSymbol`, `blockMeanPropagatorConst_mul_le_symbol_of_forall`: **WB-2 in the
  symbol**, `ℓ^d Q̂′ B̂⁻² Q̂′* ≥ γ₄` at every coarse momentum, uniformly in `ℓ`, from the torus
  bound `blockMeanPropagatorConst_mul_le` at the torus momenta
  (`blockMeanPropagatorConst_mul_le_symbol`, through the Bloch symbols) and continuity.

These are the averaging data at `U = 1`. Their coefficients of degree one and two in the
curvature are those of the averages at the constant-curvature background, which are not
operators of this file.
-/

@[expose] public section

open Finset Matrix Complex ZMod MagneticKernel

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι]

/-! ### The stencils -/

section Stencils

variable [DecidableEq ι] (ℓ : ℕ) [NeZero ℓ]

/-- The fine position `⌊ℓ/2⌋ + n` of the site with offset `n` from the centre of the block at
the origin. -/
def blockPosition (n : ι → ℤ) : ι → ℤ :=
  fun a ↦ ((ℓ / 2 : ℕ) : ℤ) + n a

/-- The fine position `⌊ℓ/2⌋ + n + t e_μ` of the `t`-th step of the straight path from the site
with offset `n` from the centre of the block at the origin. -/
def linePosition (μ : ι) (n : ι → ℤ) (t : ℕ) : ι → ℤ :=
  fun a ↦ blockPosition ℓ n a + if a = μ then (t : ℤ) else 0

/-- **The stencil of the straight-line average** from the coarse link `(0, μ)`:
`ℓ^{-d} ∑_{n, t} δ_{⌊ℓ/2⌋ + n + t e_μ} E_{μμ}`. -/
noncomputable def lineAverageStencil : (ι → ℤ) →₀ Matrix ι ι ℂ :=
  ∑ b ∈ univ ×ˢ (blockOffsets ℓ ×ˢ Finset.range ℓ), Finsupp.single
    (linePosition ℓ b.1 b.2.1 b.2.2) (((ℓ : ℂ) ^ Fintype.card ι)⁻¹ • Matrix.single b.1 b.1 1)

/-- **The stencil of the block mean** from the coarse site `0`: `ℓ^{-d} ∑_n δ_{⌊ℓ/2⌋ + n}`. -/
noncomputable def siteAverageStencil : (ι → ℤ) →₀ Matrix Unit Unit ℂ :=
  ∑ n ∈ blockOffsets ℓ, Finsupp.single (blockPosition ℓ n)
    (((ℓ : ℂ) ^ Fintype.card ι)⁻¹ • (1 : Matrix Unit Unit ℂ))

/-- The fine positions `r` and `r + e_μ` of the ends of the fine link `(r, μ)` of the block at
the origin. -/
def linkEnd (b : (ι → ZMod ℓ) × ι) (s : ℤ) : ι → ℤ :=
  fun a ↦ ((b.1 a).val : ℤ) + if a = b.2 then s else 0

/-- **The stencil of the fine gradient** from the fine links `(r, μ)` of the block at the
origin: `(∇χ)(r, μ) = χ(r + e_μ) - χ(r)`. -/
noncomputable def gradientStencil : (ι → ℤ) →₀ Matrix ((ι → ZMod ℓ) × ι) Unit ℂ :=
  (∑ b, Finsupp.single (linkEnd ℓ b 1) (Matrix.single b () 1)) +
    ∑ b, Finsupp.single (linkEnd ℓ b 0) (-Matrix.single b () 1)

end Stencils

/-! ### The block averages are periodized kernels -/

section Periodize

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N] [LinearOrder ι]

omit [NeZero ℓ] [NeZero N] in
theorem sum_zsmul_single_apply (n : ι → ℤ) (a : ι) :
    (∑ ν, n ν • (Pi.single ν 1 : ι → ZMod (ℓ * N))) a = (n a : ZMod (ℓ * N)) := by
  rw [Finset.sum_apply, Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
  simp

omit [NeZero ℓ] [NeZero N] in
/-- The fine position of the block centre plus a stencil position. -/
theorem natCast_mul_val_add_blockPosition (z : ι → ZMod N) (n : ι → ℤ) :
    (fun a ↦ ((ℓ * (z a).val : ℕ) : ZMod (ℓ * N)) + ((blockPosition ℓ n a : ℤ) :
      ZMod (ℓ * N))) = torusBlockCenter ℓ N z + ∑ ν, n ν • Pi.single ν 1 := by
  funext a
  simp only [Pi.add_apply, sum_zsmul_single_apply, blockPosition, torusBlockCenter, Int.cast_add,
    Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
  ring

omit [NeZero ℓ] [NeZero N] in
theorem natCast_mul_val_add_linePosition (z : ι → ZMod N) (μ : ι) (n : ι → ℤ) (t : ℕ) :
    (fun a ↦ ((ℓ * (z a).val : ℕ) : ZMod (ℓ * N)) + ((linePosition ℓ μ n t a : ℤ) :
      ZMod (ℓ * N))) =
      torusBlockCenter ℓ N z + ∑ ν, n ν • Pi.single ν 1 + t • Pi.single μ 1 := by
  rw [← natCast_mul_val_add_blockPosition]
  funext a
  have ht : (t • (Pi.single μ 1 : ι → ZMod (ℓ * N))) a = if a = μ then (t : ZMod (ℓ * N)) else 0 :=
    by by_cases h : a = μ <;> simp [h]
  simp only [Pi.add_apply, ht, linePosition, Int.cast_add]
  split_ifs
  · simp only [Int.cast_natCast]
    ring
  · simp only [Int.cast_zero, add_zero]

omit [Fintype ι] [LinearOrder ι] in
/-- The fine positions of the ends of a fine link of the block `z`. -/
theorem natCast_mul_val_add_linkEnd [DecidableEq ι] (z : ι → ZMod N) (b : (ι → ZMod ℓ) × ι)
    (s : ℤ) :
    (fun a ↦ ((ℓ * (z a).val : ℕ) : ZMod (ℓ * N)) + ((linkEnd ℓ b s a : ℤ) : ZMod (ℓ * N))) =
      (ZMod.piBlockEquiv ℓ N ι).symm (z, b.1) + s • Pi.single b.2 1 := by
  funext a
  by_cases h : a = b.2
  · subst h
    simp [linkEnd, ZMod.blockEquiv_symm_apply]
    ring
  · simp [linkEnd, ZMod.blockEquiv_symm_apply, h]

/-- **The straight-line average is the periodization of its block kernel**:
`Q = periodize N (blockKernel ℓ (lineAverageStencil ℓ))` on the block chart of the fine links,
for every `N`. -/
theorem chartMatrix_lineAverage :
    chartMatrix LatticeLink.equivProd (blockLinkChart ℓ N ι)
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N)) =
      periodize N (blockKernel ℓ (lineAverageStencil (ι := ι) ℓ)) := by
  rw [periodize_blockKernel]
  have e : chartMatrix LatticeLink.equivProd (blockLinkChart ℓ N ι)
      (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N)) =
      (((LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N)).map Complex.ofRealHom).submatrix
        LatticeLink.equivProd.symm LatticeLink.equivProd.symm).submatrix id
          (ZMod.fineEquiv ℓ N ι ι).symm := rfl
  rw [e]
  congr 1
  refine ext_iff_mulVec.2 fun w ↦ funext fun ⟨z, μ⟩ ↦ ?_
  rw [submatrix_mulVec_equiv, Equiv.symm_symm, lineAverage_map_ofRealHom_mulVec,
    stencilMatrix_mulVec, lineAverageStencil]
  simp only [Function.comp_apply]
  rw [sum_sum_single_mul, Finset.sum_product, Finset.sum_eq_single μ
    (fun ν _ hν ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun j _ ↦ by
      simp [hν]) (by simp)]
  simp only [Finset.sum_product, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, true_and,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, natCast_mul_val_add_linePosition]
  simp only [complexLineAverage, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LatticeLink.equivProd_symm_apply, LatticeLink.equivProd_apply, mul_sum]

/-- **The block mean is the periodization of its block kernel**:
`Q′ = periodize N (blockKernel ℓ (siteAverageStencil ℓ))` on the block chart of the fine sites,
for every `N`. -/
theorem chartMatrix_siteAverage :
    chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)) =
      periodize N (blockKernel ℓ (siteAverageStencil (ι := ι) ℓ)) := by
  rw [periodize_blockKernel]
  have e : chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
      (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)) =
      (((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)).map Complex.ofRealHom).submatrix
        (coarseSiteChart N ι).symm (Equiv.prodPUnit _)).submatrix id
          (ZMod.fineEquiv ℓ N ι Unit).symm := rfl
  rw [e]
  congr 1
  refine ext_iff_mulVec.2 fun w ↦ funext fun ⟨z, u⟩ ↦ ?_
  rw [submatrix_mulVec_equiv, siteAverage_map_ofRealHom_mulVec, stencilMatrix_mulVec,
    siteAverageStencil, sum_sum_single_mul]
  simp only [Function.comp_apply, coarseSiteChart, Equiv.symm_symm, Equiv.prodPUnit_apply,
    Equiv.prodPUnit_symm_apply, natCast_mul_val_add_blockPosition, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Fintype.univ_unit, Finset.sum_singleton,
    complexSiteAverage, LinearMap.coe_mk, AddHom.coe_mk]

/-- **The fine gradient is the periodization of its block kernel**:
`∇ = periodize N (blockKernel ℓ (gradientStencil ℓ))` on the block charts of the fine links and
sites, for every `N`. -/
theorem chartMatrix_gradient :
    chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))) =
      periodize N (blockKernel ℓ (gradientStencil (ι := ι) ℓ)) := by
  rw [periodize_blockKernel]
  have e : chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))) =
      (((LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι)
        (Pi.single · 1))).map Complex.ofRealHom).submatrix
        (blockLinkChart ℓ N ι).symm (Equiv.prodPUnit _)).submatrix id
          (ZMod.fineEquiv ℓ N ι Unit).symm := rfl
  rw [e]
  congr 1
  refine ext_iff_mulVec.2 fun w ↦ funext fun ⟨z, ⟨r, μ⟩⟩ ↦ ?_
  rw [submatrix_mulVec_equiv, gradient_map_ofRealHom_mulVec, stencilMatrix_mulVec,
    gradientStencil, Finsupp.sum_add_index' (fun X ↦ by simp)
      (fun X A B ↦ by simp [add_mul, Finset.sum_add_distrib]), sum_sum_single_mul,
    sum_sum_single_mul, Fintype.sum_eq_single (r, μ) (fun b hb ↦ by
      simp [hb]), Fintype.sum_eq_single (r, μ) (fun b hb ↦ by simp [hb])]
  simp only [Matrix.single_apply, Matrix.neg_apply, and_self, ↓reduceIte, Fintype.univ_unit,
    Finset.sum_singleton, one_mul, neg_mul, natCast_mul_val_add_linkEnd]
  simp only [Function.comp_apply, blockLinkChart, Equiv.symm_trans_apply,
    ZMod.fineEquiv_symm_apply, LatticeLink.equivProd_symm_apply, complexGradient,
    LinearMap.coe_mk, AddHom.coe_mk, Equiv.prodPUnit_symm_apply, one_smul, zero_smul, add_zero]
  exact sub_eq_add_neg _ _

end Periodize

/-! ### The Bloch symbols are the symbols of the kernels -/

section Symbol

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N] [LinearOrder ι]

/-- **The Bloch symbol of the straight-line average is the symbol of its block kernel** at the
momentum `2π p / N`, on every torus. -/
theorem blochSymbol_chartLineAverage (p : ι → ZMod N) :
    (chartMatrix LatticeLink.equivProd (blockLinkChart ℓ N ι)
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) ℓ N))).blochSymbol p =
      blockKernelSymbol ℓ (lineAverageStencil (ι := ι) ℓ)
        (fun a ↦ 2 * Real.pi * (p a).val / N) := by
  rw [chartMatrix_lineAverage, blochSymbol_periodize_eq_sum]
  rfl

/-- **The Bloch symbol of the block mean is the symbol of its block kernel**. -/
theorem blochSymbol_chartSiteAverage (p : ι → ZMod N) :
    (chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))).blochSymbol p =
      blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ)
        (fun a ↦ 2 * Real.pi * (p a).val / N) := by
  rw [chartMatrix_siteAverage, blochSymbol_periodize_eq_sum]
  rfl

/-- **The Bloch symbol of the fine gradient is the symbol of its block kernel**. -/
theorem blochSymbol_chartGradient (p : ι → ZMod N) :
    (chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι)
          (Pi.single · 1)))).blochSymbol p =
      blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ)
        (fun a ↦ 2 * Real.pi * (p a).val / N) := by
  rw [chartMatrix_gradient, blochSymbol_periodize_eq_sum]
  rfl

end Symbol

/-! ### The symbols of the block mean and of the fine gradient -/

section Explicit

variable [DecidableEq ι] {ℓ : ℕ} [NeZero ℓ]

omit [NeZero ℓ] in
theorem blockPosition_mem_Ico {n : ι → ℤ} (hn : n ∈ blockOffsets ℓ) (a : ι) :
    0 ≤ blockPosition ℓ n a ∧ blockPosition ℓ n a < ℓ := by
  have := (mem_blockOffsets.1 hn) a
  simp only [blockPosition]
  constructor <;> omega

omit [NeZero ℓ] in
theorem blockPosition_ediv {n : ι → ℤ} (hn : n ∈ blockOffsets ℓ) (a : ι) :
    blockPosition ℓ n a / ℓ = 0 :=
  Int.ediv_eq_zero_of_lt (blockPosition_mem_Ico hn a).1 (blockPosition_mem_Ico hn a).2

omit [NeZero ℓ] in
theorem blockPosition_emod {n : ι → ℤ} (hn : n ∈ blockOffsets ℓ) (a : ι) :
    blockPosition ℓ n a % ℓ = blockPosition ℓ n a :=
  Int.emod_eq_of_lt (blockPosition_mem_Ico hn a).1 (blockPosition_mem_Ico hn a).2

/-- **The symbol of the block mean is constant**: `Q̂′(K) = ℓ^{-d} (1, …, 1)` at every coarse
momentum (the stencil lies in one block). -/
theorem blockKernelSymbol_siteAverageStencil (K : ι → ℝ) :
    blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K =
      of fun _ _ ↦ ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ := by
  ext u ⟨r, u'⟩
  set n₀ : ι → ℤ := fun a ↦ ((r a).val : ℤ) - ((ℓ / 2 : ℕ) : ℤ)
  have hn₀ : n₀ ∈ blockOffsets ℓ := by
    refine mem_blockOffsets.2 fun a ↦ ?_
    have := (r a).val_lt
    simp only [n₀]
    constructor <;> omega
  have hp₀ (a : ι) : blockPosition ℓ n₀ a = (r a).val := by simp [n₀, blockPosition]
  rw [blockKernelSymbol_apply, siteAverageStencil, sum_sum_single_mul_apply,
    Finset.sum_eq_single n₀]
  · have hc : ∀ a, blockPosition ℓ n₀ a % ℓ = (r a).val := fun a ↦ by
      rw [blockPosition_emod hn₀, hp₀]
    have hz : (fun a ↦ blockPosition ℓ n₀ a / ℓ) = 0 := funext fun a ↦ blockPosition_ediv hn₀ a
    simp only [hc, implies_true, ↓reduceIte, hz]
    simp [dotInt]
  · intro n hn hne
    have hc : ¬ ∀ a, blockPosition ℓ n a % ℓ = (r a).val := fun h ↦ hne (funext fun a ↦ by
      have h1 := h a
      rw [blockPosition_emod hn] at h1
      simp only [blockPosition] at h1
      simp only [n₀]
      omega)
    simp only [hc, ↓reduceIte, zero_mul]
  · intro h
    exact absurd hn₀ h

omit [Fintype ι] [DecidableEq ι] in
theorem natCast_val_emod (r : ZMod ℓ) : ((r.val : ℤ) % ℓ) = r.val :=
  Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.val_lt)

/-- **The symbol of the fine gradient** at the coarse momentum `K`, on the fine link `b = (r, μ)`
of the block: `e^{iK·⌊(r + e_μ)/ℓ⌋} [r′ ≡ r + e_μ] - [r′ = r]`. -/
theorem blockKernelSymbol_gradientStencil_apply (K : ι → ℝ) (b : (ι → ZMod ℓ) × ι)
    (r' : ι → ZMod ℓ) (u : Unit) :
    blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K b (r', u) =
      (if ∀ a, linkEnd ℓ b 1 a % ℓ = (r' a).val then
        exp ((dotInt K (fun a ↦ linkEnd ℓ b 1 a / ℓ) : ℂ) * I) else 0) -
        if r' = b.1 then 1 else 0 := by
  rw [blockKernelSymbol_apply, gradientStencil, Finsupp.sum_add_index' (fun X ↦ by simp)
      (fun X A B ↦ by simp [mul_add]), sum_sum_single_mul_apply, sum_sum_single_mul_apply,
    Fintype.sum_eq_single b (fun b' hb ↦ by simp [hb]),
    Fintype.sum_eq_single b (fun b' hb ↦ by simp [hb])]
  have h0 (a : ι) : linkEnd ℓ b 0 a = (b.1 a).val := by simp [linkEnd]
  have hd (a : ι) : linkEnd ℓ b 0 a / ℓ = 0 := by
    rw [h0]; exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast (b.1 a).val_lt)
  have he : (∀ a, linkEnd ℓ b 0 a % ℓ = (r' a).val) ↔ r' = b.1 := by
    simp only [h0, natCast_val_emod]
    constructor
    · intro h; funext a; exact ZMod.val_injective _ (by exact_mod_cast (h a).symm)
    · rintro rfl a; rfl
  simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one, Matrix.neg_apply, mul_neg, he,
    hd]
  split_ifs <;> simp [dotInt, sub_eq_add_neg]

omit [Fintype ι] in
/-- The upper end of an interior fine link `b = (r, μ)`, `r_μ + 1 < ℓ`: `r + e_μ` in the block. -/
theorem val_update_add_one {b : (ι → ZMod ℓ) × ι} (hb : (b.1 b.2).val + 1 < ℓ) (a : ι) :
    ((Function.update b.1 b.2 (b.1 b.2 + 1) a).val : ℤ) = linkEnd ℓ b 1 a := by
  by_cases h : a = b.2
  · subst h
    have h1 : (1 : ZMod ℓ).val = 1 := by
      rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
    simp only [Function.update_self, linkEnd, ↓reduceIte]
    rw [ZMod.val_add_of_lt (by rw [h1]; exact hb), h1]
    push_cast
    ring
  · simp [h, linkEnd]

/-- **The fine gradient on an interior link of the block** is the plain difference, at every
coarse momentum: `(∇̂(K) c)(r, μ) = c(r + e_μ) - c(r)` for `r_μ + 1 < ℓ`. -/
theorem gradient_mulVec_of_interior (K : ι → ℝ) (c : (ι → ZMod ℓ) × Unit → ℂ)
    {b : (ι → ZMod ℓ) × ι} (hb : (b.1 b.2).val + 1 < ℓ) :
    (blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ c) b =
      c (Function.update b.1 b.2 (b.1 b.2 + 1), ()) - c (b.1, ()) := by
  have hlt (a : ι) : 0 ≤ linkEnd ℓ b 1 a ∧ linkEnd ℓ b 1 a < ℓ := by
    rw [← val_update_add_one hb a]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
  have hd : (fun a ↦ linkEnd ℓ b 1 a / ℓ) = 0 :=
    funext fun a ↦ Int.ediv_eq_zero_of_lt (hlt a).1 (hlt a).2
  have hc (r' : ι → ZMod ℓ) : (∀ a, linkEnd ℓ b 1 a % ℓ = (r' a).val) ↔
      r' = Function.update b.1 b.2 (b.1 b.2 + 1) := by
    simp only [← val_update_add_one hb, natCast_val_emod]
    constructor
    · intro h; funext a; exact ZMod.val_injective _ (by exact_mod_cast (h a).symm)
    · rintro rfl a; rfl
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton,
    blockKernelSymbol_gradientStencil_apply, hc, hd, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp [dotInt]

/-- **The Poincaré inequality on the unit block, in the symbol**: at every coarse momentum `K`,
`‖c‖² ≤ max(d/2, 1) (ℓ² ‖∇̂(K) c‖² + ℓ^d |Q̂′(K) c|²)`; the right side is the quadratic form of
`(ℓ∇)*(ℓ∇) + ℓ^d Q′*Q′` (WB-5 of the averaging data, `U = 1`, uniformly in `ℓ`). -/
theorem sum_norm_sq_le_gradient_siteAverage (K : ι → ℝ) (c : (ι → ZMod ℓ) × Unit → ℂ) :
    ∑ x, ‖c x‖ ^ 2 ≤ max ((Fintype.card ι : ℝ) / 2) 1 *
      ((ℓ : ℝ) ^ 2 * ∑ b, ‖(blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ c) b‖ ^ 2 +
        (ℓ : ℝ) ^ Fintype.card ι *
          ‖(blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K *ᵥ c) ()‖ ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos ℓ)).symm⟩
  set f : (ι → Fin (k + 1)) → ℂ := fun r ↦ c (r, ())
  -- the block mean
  have hQ : (blockKernelSymbol (k + 1) (siteAverageStencil (ι := ι) (k + 1)) K *ᵥ c) () =
      ((Fintype.card (ι → Fin (k + 1)) : ℝ)⁻¹ • ∑ y, f y : ℂ) := by
    rw [blockKernelSymbol_siteAverageStencil]
    simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Fintype.univ_unit,
      Finset.sum_singleton, ← Finset.mul_sum, Fintype.card_fun, Fintype.card_fin, f]
    push_cast
    rw [Complex.real_smul]
    push_cast
    rfl
  -- the energy
  have hE : ∑ μ, boxEnergy μ f ≤ ∑ μ, ∑ x : ι → Fin (k + 1),
      ‖(blockKernelSymbol (k + 1) (gradientStencil (ι := ι) (k + 1)) K *ᵥ c) (x, μ)‖ ^ 2 := by
    refine Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs with h
    · rw [gradient_mulVec_of_interior K c (b := (x, μ)) h]
      have e : (⟨x μ + 1, h⟩ : Fin (k + 1)) = x μ + 1 := Fin.ext (Fin.val_add_one_of_lt' h).symm
      rw [e]
      exact le_rfl
    · positivity
  have hE' : ∑ μ, ∑ x : ι → Fin (k + 1),
      ‖(blockKernelSymbol (k + 1) (gradientStencil (ι := ι) (k + 1)) K *ᵥ c) (x, μ)‖ ^ 2 =
      ∑ b, ‖(blockKernelSymbol (k + 1) (gradientStencil (ι := ι) (k + 1)) K *ᵥ c) b‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have hP := sum_norm_sub_mean_sq_le_boxEnergy (ι := ι) f
  have hS := sum_norm_sq_eq_sum_norm_sub_sq_add f
  have hsum : ∑ x, ‖c x‖ ^ 2 = ∑ r, ‖f r‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.univ_unit, Finset.sum_singleton]
    rfl
  rw [hsum, hQ, ← hE']
  have hD0 : 0 ≤ ∑ μ, ∑ x : ι → Fin (k + 1),
      ‖(blockKernelSymbol (k + 1) (gradientStencil (ι := ι) (k + 1)) K *ᵥ c) (x, μ)‖ ^ 2 := by
    positivity
  generalize ((Fintype.card (ι → Fin (k + 1)) : ℝ)⁻¹ • ∑ y, f y : ℂ) = mv at hP hS ⊢
  generalize (∑ μ, ∑ x : ι → Fin (k + 1),
      ‖(blockKernelSymbol (k + 1) (gradientStencil (ι := ι) (k + 1)) K *ᵥ c) (x, μ)‖ ^ 2) = D
    at hE hD0 ⊢
  generalize ∑ μ, boxEnergy μ f = E at hE hP
  generalize ∑ r, ‖f r‖ ^ 2 = S at hS ⊢
  generalize ∑ x, ‖f x - mv‖ ^ 2 = V at hS hP
  rw [Fintype.card_fun, Fintype.card_fin] at hS
  have hL : (((k + 1) ^ Fintype.card ι : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ Fintype.card ι := by
    push_cast; ring
  rw [hL] at hS
  have hM1 : (1 : ℝ) ≤ max ((Fintype.card ι : ℝ) / 2) 1 := le_max_right _ _
  have hMd : (Fintype.card ι : ℝ) / 2 ≤ max ((Fintype.card ι : ℝ) / 2) 1 := le_max_left _ _
  have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hl : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ Fintype.card ι * ‖mv‖ ^ 2 := by positivity
  have hd : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / 2 := by positivity
  have h1 : V ≤ (Fintype.card ι : ℝ) / 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * D) := by
    rw [← mul_assoc]
    exact hP.trans (mul_le_mul_of_nonneg_left hE (mul_nonneg hd hk))
  have h2 : (Fintype.card ι : ℝ) / 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * D) ≤
      max ((Fintype.card ι : ℝ) / 2) 1 * (((k + 1 : ℕ) : ℝ) ^ 2 * D) :=
    mul_le_mul_of_nonneg_right hMd (mul_nonneg hk hD0)
  have h3 : ((k + 1 : ℕ) : ℝ) ^ Fintype.card ι * ‖mv‖ ^ 2 ≤
      max ((Fintype.card ι : ℝ) / 2) 1 * (((k + 1 : ℕ) : ℝ) ^ Fintype.card ι * ‖mv‖ ^ 2) :=
    le_mul_of_one_le_left hl hM1
  rw [hS, mul_add]
  push_cast at h1 h2 h3 ⊢
  linarith

/-- **WB-5 in the symbol**: `(ℓ∇)*(ℓ∇) + ℓ^d Q′*Q′ ≥ γ′ (1 + (ℓ∇)*(ℓ∇))` at every coarse momentum,
`γ′ = (2 max(d/2, 1))⁻¹`, uniformly in `ℓ`: the lower bound of `D† D + Q′† Q′` with the weight
`J_s² = 1 + D† D` of the gauge parameters, for `D = ℓ ∇̂(K)`, `Q′ = ℓ^{d/2} Q̂′(K)`. -/
theorem gradient_siteAverage_coercive (K : ι → ℝ) (c : (ι → ZMod ℓ) × Unit → ℂ) :
    (2 * max ((Fintype.card ι : ℝ) / 2) 1)⁻¹ * (∑ x, ‖c x‖ ^ 2 +
        (ℓ : ℝ) ^ 2 * ∑ b, ‖(blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ c) b‖ ^ 2) ≤
      (ℓ : ℝ) ^ 2 * ∑ b, ‖(blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ c) b‖ ^ 2 +
        (ℓ : ℝ) ^ Fintype.card ι *
          ‖(blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K *ᵥ c) ()‖ ^ 2 := by
  have h := sum_norm_sq_le_gradient_siteAverage K c
  have hD : 0 ≤ (ℓ : ℝ) ^ 2 *
      ∑ b, ‖(blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ c) b‖ ^ 2 := by positivity
  have hQ : 0 ≤ (ℓ : ℝ) ^ Fintype.card ι *
      ‖(blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K *ᵥ c) ()‖ ^ 2 := by positivity
  generalize ∑ x, ‖c x‖ ^ 2 = S at h ⊢
  generalize (ℓ : ℝ) ^ 2 * ∑ b, ‖(blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ c) b‖ ^ 2
    = D at h hD ⊢
  generalize (ℓ : ℝ) ^ Fintype.card ι *
      ‖(blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K *ᵥ c) ()‖ ^ 2 = Q at h hQ ⊢
  have hM1 : (1 : ℝ) ≤ max ((Fintype.card ι : ℝ) / 2) 1 := le_max_right _ _
  have hM0 : (0 : ℝ) < 2 * max ((Fintype.card ι : ℝ) / 2) 1 := by linarith
  rw [inv_mul_le_iff₀ hM0]
  nlinarith

end Explicit

/-! ### The block-mean propagator in the symbol (WB-2) -/

section BlockMean

variable [LinearOrder ι] {ℓ N : ℕ} [NeZero ℓ] [NeZero N]

variable (ℓ) in
/-- **The symbol of `B = (ℓ∇)*(ℓ∇) + a ℓ^d Q′*Q′`** (`blockMeanForm`) at the coarse momentum
`K`, on the fibre of the fine sites of a block. -/
noncomputable def blockMeanFormSymbol (a : ℝ) (K : ι → ℝ) :
    Matrix ((ι → ZMod ℓ) × Unit) ((ι → ZMod ℓ) × Unit) ℂ :=
  (((ℓ : ℝ) : ℂ) • blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K)ᴴ *
      (((ℓ : ℝ) : ℂ) • blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K) +
    ((a * (ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
      ((blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ *
        blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)

/-- The block-mean form on the block chart. -/
theorem chartMatrix_blockMeanForm (a : ℝ) :
    chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) (blockMeanForm ℓ N ι a) =
      (((ℓ : ℝ) : ℂ) • chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))))ᴴ *
        (((ℓ : ℝ) : ℂ) • chartMatrix (blockLinkChart ℓ N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))) +
      ((a * (ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
        ((chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)))ᴴ *
        chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))) := by
  rw [blockMeanForm, chartMatrix_add, chartMatrix_smul,
    chartMatrix_mul (blockSiteChart ℓ N ι) (blockLinkChart ℓ N ι),
    chartMatrix_mul (blockSiteChart ℓ N ι) (coarseSiteChart N ι), chartMatrix_transpose,
    chartMatrix_transpose, chartMatrix_smul]

/-- **The Bloch symbol of the block-mean form** is `blockMeanFormSymbol` at `2π p / N`. -/
theorem blochSymbol_chartBlockMeanForm (a : ℝ) (p : ι → ZMod N) :
    (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι)
      (blockMeanForm ℓ N ι a)).blochSymbol p =
      blockMeanFormSymbol ℓ a (fun b ↦ 2 * Real.pi * (p b).val / N) := by
  have hG := (isTorusInvariant_chartGradient (ℓ := ℓ) (N := N) (ι := ι)).smul (((ℓ : ℝ) : ℂ))
  have hQ := isTorusInvariant_chartSiteAverage (ℓ := ℓ) (N := N) (ι := ι)
  rw [chartMatrix_blockMeanForm, blochSymbol_add, blochSymbol_smul,
    hG.conjTranspose.blochSymbol_mul, hQ.conjTranspose.blochSymbol_mul,
    hG.blochSymbol_conjTranspose, hQ.blochSymbol_conjTranspose, blochSymbol_smul,
    blochSymbol_chartGradient, blochSymbol_chartSiteAverage]
  rfl

variable (ℓ) in
/-- **The symbol of the block-mean propagator** `ℓ^d Q′ B⁻² Q′*` at the coarse momentum `K`. -/
noncomputable def blockMeanPropagatorSymbol (a : ℝ) (K : ι → ℝ) : Matrix Unit Unit ℂ :=
  (((ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
    (blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K * (blockMeanFormSymbol ℓ a K)⁻¹ *
      (blockMeanFormSymbol ℓ a K)⁻¹ *
        (blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ)

/-- **WB-2 at the torus momenta**: `γ₄ |c|² ≤ Re ⟨c, ℓ^d Q̂′ B̂⁻² Q̂′* c⟩` at `K = 2π p / N`,
from the uniform bound of the block-mean propagator on the torus
(`blockMeanPropagatorConst_mul_le`). -/
theorem blockMeanPropagatorConst_mul_le_symbol {a : ℝ} (ha : 0 < a) (p : ι → ZMod N)
    (c : Unit → ℂ) :
    blockMeanPropagatorConst ι a * RCLike.re (star c ⬝ᵥ c) ≤
      RCLike.re (star c ⬝ᵥ (blockMeanPropagatorSymbol ℓ a
        (fun b ↦ 2 * Real.pi * (p b).val / N) *ᵥ c)) := by
  set B := blockMeanForm ℓ N ι a
  set Q := LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)
  set P : Matrix (ι → ZMod N) (ι → ZMod N) ℝ := ((ℓ : ℝ) ^ Fintype.card ι) • (Q * B⁻¹ * B⁻¹ * Qᵀ)
  have hdet : IsUnit B.det :=
    (posDef_blockMeanForm (ℓ := ℓ) (N := N) (ι := ι) ha).det_pos.ne'.isUnit
  -- the torus inequality on complex fields
  have hreal (x : (ι → ZMod N) → ℝ) :
      blockMeanPropagatorConst ι a * (x ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ x)) ≤ x ⬝ᵥ (P *ᵥ x) := by
    rw [one_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact blockMeanPropagatorConst_mul_le ha x
  have hcx := Matrix.mul_re_star_dotProduct_map_ofReal_mulVec_le hreal
  -- on the coarse chart
  have hT : ∀ v : (ι → ZMod N) × Unit → ℂ,
      blockMeanPropagatorConst ι a * RCLike.re (star v ⬝ᵥ ((1 : Matrix _ _ ℂ) *ᵥ v)) ≤
        RCLike.re (star v ⬝ᵥ
          (chartMatrix (coarseSiteChart N ι) (coarseSiteChart N ι) P *ᵥ v)) := by
    intro v
    have h := hcx (v ∘ coarseSiteChart N ι)
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at h
    rw [one_mulVec, chartMatrix, submatrix_mulVec_equiv, Equiv.symm_symm]
    have e1 : star v ⬝ᵥ v = star (v ∘ coarseSiteChart N ι) ⬝ᵥ (v ∘ coarseSiteChart N ι) := by
      simp only [dotProduct, Pi.star_apply, Function.comp_apply]
      exact ((coarseSiteChart N ι).sum_comp (fun x ↦ star (v x) * v x)).symm
    have e2 : star v ⬝ᵥ ((P.map Complex.ofRealHom *ᵥ (v ∘ coarseSiteChart N ι)) ∘
        (coarseSiteChart N ι).symm) = star (v ∘ coarseSiteChart N ι) ⬝ᵥ
          (P.map Complex.ofRealHom *ᵥ (v ∘ coarseSiteChart N ι)) := by
      simp only [dotProduct, Pi.star_apply, Function.comp_apply]
      rw [← (coarseSiteChart N ι).sum_comp]
      simp
    rw [e1, e2]
    exact h
  -- the Bloch symbols
  have hQi := isTorusInvariant_chartSiteAverage (ℓ := ℓ) (N := N) (ι := ι)
  have hBi : (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) B).IsTorusInvariant := by
    rw [chartMatrix_blockMeanForm]
    exact ((isTorusInvariant_chartGradient.smul _).conjTranspose.mul
      (isTorusInvariant_chartGradient.smul _)).add
      ((hQi.conjTranspose.mul hQi).smul _)
  have hBdet : IsUnit (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) B).det := by
    rw [det_chartMatrix]
    exact hdet.map Complex.ofRealHom
  have hP : chartMatrix (coarseSiteChart N ι) (coarseSiteChart N ι) P =
      (((ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
        (chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι) Q *
          (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) B)⁻¹ *
          (chartMatrix (blockSiteChart ℓ N ι) (blockSiteChart ℓ N ι) B)⁻¹ *
          (chartMatrix (coarseSiteChart N ι) (blockSiteChart ℓ N ι) Q)ᴴ) := by
    rw [chartMatrix_smul, chartMatrix_mul (coarseSiteChart N ι) (blockSiteChart ℓ N ι),
      chartMatrix_mul (coarseSiteChart N ι) (blockSiteChart ℓ N ι),
      chartMatrix_mul (coarseSiteChart N ι) (blockSiteChart ℓ N ι), chartMatrix_transpose,
      chartMatrix_inv _ _ hdet]
  have hPi : (chartMatrix (coarseSiteChart N ι) (coarseSiteChart N ι) P).IsTorusInvariant := by
    rw [hP]
    exact (((hQi.mul hBi.inv).mul hBi.inv).mul hQi.conjTranspose).smul _
  have h := isTorusInvariant_one.mul_re_dotProduct_blochSymbol_mulVec_le hPi hT p c
  rw [blochSymbol_one, one_mulVec, hP, blochSymbol_smul,
    ((hQi.mul hBi.inv).mul hBi.inv).blochSymbol_mul,
    (hQi.mul hBi.inv).blochSymbol_mul, hQi.blochSymbol_mul, hQi.blochSymbol_conjTranspose,
    hBi.blochSymbol_inv hBdet, blochSymbol_chartBlockMeanForm, blochSymbol_chartSiteAverage] at h
  exact h

/-- `Re ⟨c, B̂ c⟩ = ℓ² ‖∇̂ c‖² + a ℓ^d |Q̂′ c|²`. -/
theorem re_star_dotProduct_blockMeanFormSymbol_mulVec (a : ℝ) (K : ι → ℝ)
    (c : (ι → ZMod ℓ) × Unit → ℂ) :
    RCLike.re (star c ⬝ᵥ (blockMeanFormSymbol ℓ a K *ᵥ c)) =
      (ℓ : ℝ) ^ 2 * ∑ b, ‖(blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ c) b‖ ^ 2 +
        a * (ℓ : ℝ) ^ Fintype.card ι *
          ‖(blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K *ᵥ c) ()‖ ^ 2 := by
  have h1 : RCLike.re (star c ⬝ᵥ (((((ℓ : ℝ) : ℂ) •
      blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K)ᴴ * (((ℓ : ℝ) : ℂ) •
        blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K)) *ᵥ c)) =
      (ℓ : ℝ) ^ 2 * ∑ b, ‖(blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ c) b‖ ^ 2 := by
    rw [re_star_dotProduct_conjTranspose_mul_mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mulVec, Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have h2 : RCLike.re (star c ⬝ᵥ ((((a * (ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
      ((blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ *
        blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)) *ᵥ c)) =
      a * (ℓ : ℝ) ^ Fintype.card ι *
        ‖(blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K *ᵥ c) ()‖ ^ 2 := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, re_star_dotProduct_conjTranspose_mul_mulVec, Fintype.univ_unit,
      Finset.sum_singleton]
  rw [blockMeanFormSymbol, add_mulVec, dotProduct_add, map_add, h1, h2]

/-- **`B̂` is uniformly positive definite** at every coarse momentum, for `a > 0`. -/
theorem mul_norm_sq_le_re_blockMeanFormSymbol {a : ℝ} (ha : 0 < a) (K : ι → ℝ)
    (c : (ι → ZMod ℓ) × Unit → ℂ) :
    (min a 1 / max ((Fintype.card ι : ℝ) / 2) 1) * ∑ x, ‖c x‖ ^ 2 ≤
      RCLike.re (star c ⬝ᵥ (blockMeanFormSymbol ℓ a K *ᵥ c)) := by
  rw [re_star_dotProduct_blockMeanFormSymbol_mulVec]
  have h := sum_norm_sq_le_gradient_siteAverage K c
  have hM : 0 < max ((Fintype.card ι : ℝ) / 2) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hm : 0 < min a 1 := lt_min ha one_pos
  have hD : 0 ≤ (ℓ : ℝ) ^ 2 *
      ∑ b, ‖(blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ c) b‖ ^ 2 := by positivity
  have hQ : 0 ≤ (ℓ : ℝ) ^ Fintype.card ι *
      ‖(blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K *ᵥ c) ()‖ ^ 2 := by positivity
  generalize ∑ x, ‖c x‖ ^ 2 = S at h ⊢
  generalize (ℓ : ℝ) ^ 2 * ∑ b, ‖(blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ c) b‖ ^ 2
    = D at h hD ⊢
  have e : a * (ℓ : ℝ) ^ Fintype.card ι *
      ‖(blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K *ᵥ c) ()‖ ^ 2 =
      a * ((ℓ : ℝ) ^ Fintype.card ι *
        ‖(blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K *ᵥ c) ()‖ ^ 2) := by ring
  rw [e]
  generalize (ℓ : ℝ) ^ Fintype.card ι *
      ‖(blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K *ᵥ c) ()‖ ^ 2 = Q at h hQ ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  have h1 : min a 1 * (D + Q) ≤ D + a * Q := by
    have := min_le_left a 1
    have := min_le_right a 1
    nlinarith
  calc min a 1 * S ≤ min a 1 * (max ((Fintype.card ι : ℝ) / 2) 1 * (D + Q)) :=
        mul_le_mul_of_nonneg_left h hm.le
    _ = max ((Fintype.card ι : ℝ) / 2) 1 * (min a 1 * (D + Q)) := by ring
    _ ≤ max ((Fintype.card ι : ℝ) / 2) 1 * (D + a * Q) := mul_le_mul_of_nonneg_left h1 hM.le
    _ = (D + a * Q) * max ((Fintype.card ι : ℝ) / 2) 1 := by ring

theorem det_blockMeanFormSymbol_ne_zero {a : ℝ} (ha : 0 < a) (K : ι → ℝ) :
    (blockMeanFormSymbol ℓ a K).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hBc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h := mul_norm_sq_le_re_blockMeanFormSymbol (ℓ := ℓ) ha K c
  rw [hBc, dotProduct_zero, map_zero] at h
  have hpos : 0 < min a 1 / max ((Fintype.card ι : ℝ) / 2) 1 :=
    div_pos (lt_min ha one_pos) (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hs : ∑ x, ‖c x‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by rwa [mul_zero]) hpos
  apply hc
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg ‖c x‖).1
    (le_antisymm hs (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)) x (mem_univ x)
  simpa using this

theorem continuous_blockMeanFormSymbol (a : ℝ) :
    Continuous (blockMeanFormSymbol (ι := ι) ℓ a) := by
  have hG := continuous_blockKernelSymbol (ι := ι) (ℓ := ℓ) (gradientStencil (ι := ι) ℓ)
  have hQ := continuous_blockKernelSymbol (ι := ι) (ℓ := ℓ) (siteAverageStencil (ι := ι) ℓ)
  have h1 : Continuous fun K ↦ ((ℓ : ℝ) : ℂ) • blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K :=
    (continuous_const : Continuous fun _ : ι → ℝ ↦ ((ℓ : ℝ) : ℂ)).smul hG
  have h3 : Continuous fun K ↦ (blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ *
      blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K :=
    hQ.matrix_conjTranspose.matrix_mul hQ
  exact (h1.matrix_conjTranspose.matrix_mul h1).add
    ((continuous_const : Continuous fun _ : ι → ℝ ↦
      ((a * (ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ)).smul h3)

theorem continuous_inv_blockMeanFormSymbol {a : ℝ} (ha : 0 < a) :
    Continuous fun K ↦ (blockMeanFormSymbol (ι := ι) ℓ a K)⁻¹ := by
  refine continuous_iff_continuousAt.2 fun K ↦ ?_
  refine ContinuousAt.comp (g := Inv.inv) ?_ (continuous_blockMeanFormSymbol a).continuousAt
  refine continuousAt_matrix_inv _ ?_
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (det_blockMeanFormSymbol_ne_zero ha K)

theorem continuous_blockMeanPropagatorSymbol {a : ℝ} (ha : 0 < a) :
    Continuous (blockMeanPropagatorSymbol (ι := ι) ℓ a) := by
  have hQ := continuous_blockKernelSymbol (ι := ι) (ℓ := ℓ) (siteAverageStencil (ι := ι) ℓ)
  have hB := continuous_inv_blockMeanFormSymbol (ι := ι) (ℓ := ℓ) ha
  exact (continuous_const : Continuous fun _ : ι → ℝ ↦
    (((ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ)).smul
      (((hQ.matrix_mul hB).matrix_mul hB).matrix_mul hQ.matrix_conjTranspose)

theorem blockMeanFormSymbol_add_single_two_pi (a : ℝ) (b : ι) (K : ι → ℝ) :
    blockMeanFormSymbol ℓ a (K + Pi.single b (2 * Real.pi)) = blockMeanFormSymbol ℓ a K := by
  simp only [blockMeanFormSymbol, blockKernelSymbol_add_single_two_pi]

/-- **WB-2 in the symbol**: `ℓ^d Q̂′ B̂⁻² Q̂′* ≥ γ₄` at every coarse momentum, uniformly in `ℓ`,
`γ₄ = blockMeanPropagatorConst ι a` (T. Bałaban, CMP 95 (1984), (1.42)–(1.45), `U = 1`): from
the torus momenta (`blockMeanPropagatorConst_mul_le_symbol`) by density and continuity. -/
theorem blockMeanPropagatorConst_mul_le_symbol_of_forall {a : ℝ} (ha : 0 < a) (K : ι → ℝ)
    (c : Unit → ℂ) :
    blockMeanPropagatorConst ι a * RCLike.re (star c ⬝ᵥ c) ≤
      RCLike.re (star c ⬝ᵥ (blockMeanPropagatorSymbol ℓ a K *ᵥ c)) := by
  have hA := continuous_blockMeanPropagatorSymbol (ι := ι) (ℓ := ℓ) ha
  have h := Matrix.mul_re_dotProduct_mulVec_le_of_forall_torusMomentum
    (A := blockMeanPropagatorSymbol (ι := ι) ℓ a) (B := fun _ ↦ (1 : Matrix Unit Unit ℂ))
    (γ := blockMeanPropagatorConst ι a)
    (fun c ↦ by fun_prop) (fun c ↦ by fun_prop)
    (fun b K ↦ by simp only [blockMeanPropagatorSymbol, blockKernelSymbol_add_single_two_pi,
      blockMeanFormSymbol_add_single_two_pi])
    (fun _ _ ↦ rfl)
    (fun N _ p c ↦ by rw [one_mulVec]; exact blockMeanPropagatorConst_mul_le_symbol ha p c) K c
  rwa [one_mulVec] at h

end BlockMean

end LatticeGauge.Abelian
