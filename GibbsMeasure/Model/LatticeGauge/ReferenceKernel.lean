/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SectorSymmetry
public import GibbsMeasure.Model.LatticeGauge.HeatHessianUniform

/-!
# The Hessian kernel of the reference functional

The second variation at `U = 1`, in the abelian link field of a sector, of the proper-time
reference functional `-½ log det_□ (D²_W + m) + log det_□ (Δ₀ + m)`.

* `zeroKernel_feynmanFamily_herm`, `zeroKernel_ghostFamily`: at `B = 0` both sector operators are
  the lattice Laplacian; `LinkFamily.zeroNorm_addScalar_le`, `zeroNorm_feynman_le`,
  `zeroNorm_ghost_le`: **diagonal dominance** `zeroNorm (F - 2d) ≤ 2d`.
* `LinkFamily.IsCovariant.cfCoeffD_properTimeKernel_eq_quarter`: isotropy of the proper-time
  kernel of a covariant family from the invariance of its coefficient along the constant
  curvature fields.
* `referenceKernel q c m = -½ K^gl_m + q² K^gh_m`; `exists_abs_referenceKernel_le`: **it decays
  exponentially**; `sectorReference_eq_cfCoeffD_referenceKernel`: **`sectorReference q c f η =
  cf(K^ref_{η²}, f)`**; `sectorReference_eq_quarter_incrementCoeffD`: **`sectorReference q c f η =
  ¼ (∑_u Π^ref_{μν}(u) u_μ u_ν) ∑ f²`**, unconditionally.
-/

@[expose] public section

open Complex Finset MagneticKernel MagneticSymbol
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Diagonal dominance of the sector operators at `B = 0` -/

section Dominance

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

omit [Fintype ι] [DecidableEq ι] [Fintype n] in
theorem LinkFamily.zeroKernel_addScalar (z : ℂ) :
    (F.addScalar z).zeroKernel = F.zeroKernel + Finsupp.single 0 (z • 1) := by
  simp [LinkFamily.zeroKernel, LinkFamily.addScalar, Fintype.sum_option, add_comm]

/-- **Diagonal dominance**: if the operator of a family at `B = 0` is the lattice Laplacian, the
operator shifted by `2d` has `ℓ¹` norm at most `2d`. -/
theorem LinkFamily.zeroNorm_addScalar_le (hF : F.zeroKernel = laplaceKernel ι n) :
    (F.addScalar (-(((2 * Fintype.card ι : ℕ) : ℝ) : ℂ))).zeroNorm ≤
      ((2 * Fintype.card ι : ℕ) : ℝ) := by
  rw [LinkFamily.zeroNorm_eq_l1, LinkFamily.zeroKernel_addScalar, hF]
  have e : laplaceKernel ι n + Finsupp.single 0 (-(((2 * Fintype.card ι : ℕ) : ℝ) : ℂ) •
      (1 : Matrix n n ℂ)) = laplaceKernel ι n -
        (((2 * Fintype.card ι : ℕ) : ℝ) : ℂ) • Finsupp.single 0 1 := by
    rw [Finsupp.smul_single, neg_smul, Finsupp.single_neg, ← sub_eq_add_neg]
  rw [e]
  exact (l1_laplaceKernel_sub_le (ι := ι) (n := n)).trans (by push_cast; rfl)

end Dominance

theorem zeroKernel_feynmanFamily_herm [LinearOrder ι] (q c : ℝ) :
    (feynmanFamily (ι := ι) q c).herm.zeroKernel = laplaceKernel ι ι := by
  have h0 : ∀ a b : ι, (0 : ι → ι → ℝ) b a = -(0 : ι → ι → ℝ) a b := fun _ _ ↦ by simp
  rw [LinkFamily.zeroKernel_eq_affineFamily _ (affineField 0),
    affineFamily_herm_feynmanFamily q c h0 0]
  refine eq_of_symb_eq fun κ ↦ ?_
  rw [symb_hermK_feynmanRKernel q c (smul_antisymm h0 0), smul_zero, gluonSymbol_zero,
    symb_laplaceKernel]

theorem zeroKernel_ghostFamily : (ghostFamily ι).zeroKernel = laplaceKernel ι Unit := by
  have h0 : ∀ a b : ι, (0 : ι → ι → ℝ) b a = -(0 : ι → ι → ℝ) a b := fun _ _ ↦ by simp
  rw [LinkFamily.zeroKernel_eq_affineFamily _ (affineField ((1 : ℝ) • 0)),
    affineFamily_ghostFamily 1 h0 0]
  refine eq_of_symb_eq fun κ ↦ ?_
  rw [symb_ghostRKernel, ghostKernelSymbol_chargePhase 1 (smul_antisymm h0 0),
    symb_laplaceKernel]

/-! ### The proper-time kernel of a covariant family -/

section ProperTime

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] {F : LinkFamily K ι n}

omit [DecidableEq ι] in
theorem LinkFamily.properTimeKernel_comm (m : ℝ) (b b' : LatticeLink (ι → ℤ) ι) :
    F.properTimeKernel m b b' = F.properTimeKernel m b' b := by
  simp only [LinkFamily.properTimeKernel]
  congr 2
  funext σ
  rw [hessHeat, hessHeat, tsum_congr fun N ↦ by rw [hessN_comm]]

/-- **Isotropy of the proper-time kernel**: for a covariant family with diagonal dominance at
`B = 0`, if the coefficient of `K_m` along the constant curvature fields is invariant under the
signed permutations, then `cf(K_m, f) = ¼ (∑_u Π_{μν}(u) u_μ u_ν) ∑ f²`. -/
theorem LinkFamily.IsCovariant.cfCoeffD_properTimeKernel_eq_quarter {q : ℝ}
    (hF : F.IsCovariant q) {lam : ℝ} (hμ : (F.addScalar (-(lam : ℂ))).zeroNorm ≤ lam) {m : ℝ}
    (hm : 0 < m) (hcf : ∀ (r : SignedPerm ι) (f : ι → ι → ℝ), (∀ a b, f b a = -f a b) →
      cfCoeffD (F.properTimeKernel m) (signedConj r f) = cfCoeffD (F.properTimeKernel m) f)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) {μ ν : ι} (hμν : μ ≠ ν) :
    cfCoeffD (F.properTimeKernel m) f =
      1 / 4 * incrementCoeffD (F.properTimeKernel m) μ ν * ∑ κ, ∑ l, f κ l ^ 2 := by
  obtain ⟨δ, hδ, C, hC, hK⟩ := F.exists_abs_properTimeKernel_le hμ hm
  have hMS : MomentSummable (F.properTimeKernel m) :=
    MomentSummable.of_abs_le_exp (C := C) hδ fun b b' ↦ by
      rw [neg_mul]
      exact hK b b'
  have h₁ (b : LatticeLink (ι → ℤ) ι) (ν' : ι) :
      ∑' b', (if b'.dir = ν' then F.properTimeKernel m b b' else 0) = 0 := by
    have := (LinkFamily.IsCovariant.tsum_properTimeKernel_mul_linkGrad F hF hμ hm (A := 1)
      (fun x ↦ (x ν' : ℝ))
      (fun l ↦ by
        rw [linkGrad_coord, one_mul]
        have : (1 : ℝ) ≤ (1 + oneNorm l.site) ^ 2 :=
          one_le_pow₀ (by linarith [oneNorm_nonneg l.site])
        split_ifs
        · rw [abs_one]
          exact this
        · rw [abs_zero]
          positivity) b).2
    refine (tsum_congr fun b' ↦ ?_).trans this
    rw [linkGrad_coord]
    split_ifs <;> simp
  have hq (b : LatticeLink (ι → ℤ) ι) (ν' l : ι) :
      ∑' b', F.properTimeKernel m b b' * linkGrad (fun x : ι → ℤ ↦ (x ν' : ℝ) * x l) b' = 0 := by
    refine (LinkFamily.IsCovariant.tsum_properTimeKernel_mul_linkGrad F hF hμ hm (A := 2) _
      (fun b' ↦ ?_) b).2
    rw [linkGrad_quadratic]
    have h1 := abs_le_oneNorm b'.site l
    have h2 := abs_le_oneNorm b'.site ν'
    have n0 := oneNorm_nonneg b'.site
    refine (abs_add_three _ _ _).trans ?_
    have e1 : |(if b'.dir = ν' then (b'.site l : ℝ) else 0)| ≤ oneNorm b'.site := by
      split_ifs <;> simp [h1, oneNorm_nonneg]
    have e2 : |(if b'.dir = l then (b'.site ν' : ℝ) else 0)| ≤ oneNorm b'.site := by
      split_ifs <;> simp [h2, oneNorm_nonneg]
    have e3 : |(if b'.dir = ν' ∧ b'.dir = l then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> simp
    nlinarith
  have hsymm := LinkFamily.properTimeKernel_comm (F := F) m
  exact cfCoeffD_eq_quarter_incrementCoeffD_mul_of_invariant hMS hf hsymm h₁ hq
    (secondMomentD_perm hMS hsymm h₁ hq hcf) (secondMomentD_reflect hMS hsymm h₁ hq hcf) hμν

end ProperTime

/-! ### Linear combinations of moment-summable kernels -/

section Linear

variable {K₁ K₂ : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}

omit [DecidableEq ι] in
theorem MomentSummable.linear_comb (h₁ : MomentSummable K₁) (h₂ : MomentSummable K₂)
    (a c : ℝ) : MomentSummable fun b b' ↦ a * K₁ b b' + c * K₂ b b' := by
  unfold MomentSummable at *
  refine ((h₁.mul_left |a|).add (h₂.mul_left |c|)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun p ↦ ?_
  have h := abs_add_le (a * K₁ p.1 p.2) (c * K₂ p.1 p.2)
  rw [abs_mul, abs_mul] at h
  have hw : 0 ≤ (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 := sq_nonneg _
  nlinarith

omit [DecidableEq ι] in
theorem cfCoeffD_linear_comb (h₁ : MomentSummable K₁) (h₂ : MomentSummable K₂) (a c : ℝ)
    (f : ι → ι → ℝ) :
    cfCoeffD (fun b b' ↦ a * K₁ b b' + c * K₂ b b') f = a * cfCoeffD K₁ f + c * cfCoeffD K₂ f := by
  simp only [cfCoeffD]
  rw [show (fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      (a * K₁ p.1 p.2 + c * K₂ p.1 p.2) * affineField f p.1 * affineField f p.2) =
      fun p ↦ a * (K₁ p.1 p.2 * affineField f p.1 * affineField f p.2) +
        c * (K₂ p.1 p.2 * affineField f p.1 * affineField f p.2) from funext fun p ↦ by ring,
    ((summable_mul_affineField h₁ f).mul_left a).tsum_add
      ((summable_mul_affineField h₂ f).mul_left c), tsum_mul_left, tsum_mul_left]
  ring

theorem incrementCoeffD_linear_comb (h₁ : MomentSummable K₁) (h₂ : MomentSummable K₂)
    (a c : ℝ) (μ ν : ι) :
    incrementCoeffD (fun b b' ↦ a * K₁ b b' + c * K₂ b b') μ ν =
      a * incrementCoeffD K₁ μ ν + c * incrementCoeffD K₂ μ ν := by
  rw [incrementCoeffD_eq (h₁.linear_comb h₂ a c), incrementCoeffD_eq h₁, incrementCoeffD_eq h₂]
  have s₁ := h₁.summable_ite_mul_mul μ ν (a := fun p ↦ (p.2.site μ : ℝ) - p.1.site μ)
    (b := fun p ↦ (p.2.site ν : ℝ) - p.1.site ν) (fun p ↦ abs_site_sub_le p μ)
    (fun p ↦ abs_site_sub_le p ν)
  have s₂ := h₂.summable_ite_mul_mul μ ν (a := fun p ↦ (p.2.site μ : ℝ) - p.1.site μ)
    (b := fun p ↦ (p.2.site ν : ℝ) - p.1.site ν) (fun p ↦ abs_site_sub_le p μ)
    (fun p ↦ abs_site_sub_le p ν)
  rw [← tsum_mul_left, ← tsum_mul_left, ← (s₁.mul_left a).tsum_add (s₂.mul_left c)]
  refine tsum_congr fun p ↦ ?_
  split_ifs <;> ring

end Linear

/-! ### The gluon and ghost proper-time kernels and the reference kernel -/

section Reference

variable [LinearOrder ι]

/-- The shift `2d`, `d` the number of directions. -/
abbrev latticeShift (ι : Type*) [Fintype ι] : ℝ := ((2 * Fintype.card ι : ℕ) : ℝ)

theorem zeroNorm_feynman_le (q c : ℝ) :
    ((feynmanFamily (ι := ι) q c).herm.addScalar (-(latticeShift ι : ℂ))).zeroNorm ≤
      latticeShift ι :=
  LinkFamily.zeroNorm_addScalar_le _ (zeroKernel_feynmanFamily_herm q c)

omit [LinearOrder ι] in
theorem zeroNorm_ghost_le :
    ((ghostFamily ι).addScalar (-(latticeShift ι : ℂ))).zeroNorm ≤ latticeShift ι :=
  LinkFamily.zeroNorm_addScalar_le _ zeroKernel_ghostFamily

/-- The gluon proper-time kernel `K^gl_m` of the sector `(q, c)`. -/
noncomputable abbrev gluonProperTimeKernel (q c m : ℝ) :
    LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ :=
  (feynmanFamily q c).herm.properTimeKernel m

/-- The ghost proper-time kernel `K^gh_m`. -/
noncomputable abbrev ghostProperTimeKernel (m : ℝ) :
    LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ :=
  (ghostFamily ι).properTimeKernel m

/-- **The Hessian kernel of the reference functional of a sector at `U = 1`**:
`K^ref_m = -½ K^gl_m + q² K^gh_m`, the second variation of
`-½ log det_□ (D²_W + m) + log det_□ (Δ₀ + m)` in the abelian link field of the sector. -/
noncomputable def referenceKernel (q c m : ℝ) :
    LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ :=
  fun b b' ↦ -(1 / 2) * gluonProperTimeKernel q c m b b' + q ^ 2 * ghostProperTimeKernel m b b'

theorem momentSummable_gluonProperTimeKernel (q c : ℝ) {m : ℝ} (hm : 0 < m) :
    MomentSummable (gluonProperTimeKernel (ι := ι) q c m) := by
  obtain ⟨δ, hδ, C, -, hK⟩ := (feynmanFamily (ι := ι) q c).herm.exists_abs_properTimeKernel_le
    (zeroNorm_feynman_le q c) hm
  exact MomentSummable.of_abs_le_exp (C := C) hδ fun b b' ↦ by rw [neg_mul]; exact hK b b'

omit [LinearOrder ι] in
theorem momentSummable_ghostProperTimeKernel {m : ℝ} (hm : 0 < m) :
    MomentSummable (ghostProperTimeKernel (ι := ι) m) := by
  obtain ⟨δ, hδ, C, -, hK⟩ := (ghostFamily ι).exists_abs_properTimeKernel_le zeroNorm_ghost_le hm
  exact MomentSummable.of_abs_le_exp (C := C) hδ fun b b' ↦ by rw [neg_mul]; exact hK b b'

/-- **The reference kernel decays exponentially.** -/
theorem exists_abs_referenceKernel_le (q c : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ b b' : LatticeLink (ι → ℤ) ι,
      |referenceKernel q c m b b'| ≤
        C * Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) := by
  obtain ⟨δ₁, hδ₁, C₁, hC₁, h₁⟩ := (feynmanFamily (ι := ι) q c).herm.exists_abs_properTimeKernel_le
    (zeroNorm_feynman_le q c) hm
  obtain ⟨δ₂, hδ₂, C₂, hC₂, h₂⟩ := (ghostFamily ι).exists_abs_properTimeKernel_le
    zeroNorm_ghost_le hm
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, 1 / 2 * C₁ + q ^ 2 * C₂, by positivity, fun b b' ↦ ?_⟩
  set t := oneNorm b.site + oneNorm b'.site
  have ht : 0 ≤ t := add_nonneg (oneNorm_nonneg _) (oneNorm_nonneg _)
  have e₁ : Real.exp (-(δ₁ * t)) ≤ Real.exp (-(min δ₁ δ₂ * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) ht))
  have e₂ : Real.exp (-(δ₂ * t)) ≤ Real.exp (-(min δ₁ δ₂ * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) ht))
  have a₁ := (h₁ b b').trans (mul_le_mul_of_nonneg_left e₁ hC₁)
  have a₂ := (h₂ b b').trans (mul_le_mul_of_nonneg_left e₂ hC₂)
  simp only [referenceKernel]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (sq_nonneg q)]
  nlinarith [sq_nonneg q]

/-- **The coefficient along the constant curvature field of the gluon proper-time kernel is
invariant under the signed permutations.** -/
theorem cfCoeffD_gluonProperTimeKernel_signedConj (q c : ℝ) {m : ℝ} (hm : 0 < m)
    (r : SignedPerm ι)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) :
    cfCoeffD (gluonProperTimeKernel q c m) (signedConj r f) =
      cfCoeffD (gluonProperTimeKernel q c m) f := by
  simp only [gluonProperTimeKernel]
  rw [← LinkFamily.integral_cfCoeffD_hessHeat _ (zeroNorm_feynman_le q c) hm,
    ← LinkFamily.integral_cfCoeffD_hessHeat _ (zeroNorm_feynman_le q c) hm]
  congr 2
  funext σ
  rw [cfCoeffD_feynman_signedConj q c σ r hf]

omit [LinearOrder ι] in
theorem cfCoeffD_ghostProperTimeKernel_signedConj {m : ℝ} (hm : 0 < m) (r : SignedPerm ι)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) :
    cfCoeffD (ghostProperTimeKernel m) (signedConj r f) = cfCoeffD (ghostProperTimeKernel m) f := by
  simp only [ghostProperTimeKernel]
  rw [← LinkFamily.integral_cfCoeffD_hessHeat _ zeroNorm_ghost_le hm,
    ← LinkFamily.integral_cfCoeffD_hessHeat _ zeroNorm_ghost_le hm]
  congr 2
  funext σ
  rw [cfCoeffD_ghost_signedConj σ r hf]

/-- **The reference coefficient of a sector is the coefficient along the constant curvature field
of the Hessian kernel of the reference functional**: `sectorReference q c f η = cf(K^ref_{η²}, f)`.
-/
theorem sectorReference_eq_cfCoeffD_referenceKernel (q c : ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) {η : ℝ} (hη : 0 < η) :
    sectorReference q c f η = cfCoeffD (referenceKernel q c (η ^ 2)) f := by
  have hm : 0 < η ^ 2 := by positivity
  unfold referenceKernel
  rw [sectorReference_eq_hessHeat q c hf hη,
    cfCoeffD_linear_comb (momentSummable_gluonProperTimeKernel q c hm)
      (momentSummable_ghostProperTimeKernel hm),
    ← LinkFamily.integral_cfCoeffD_hessHeat _ (zeroNorm_feynman_le q c) hm,
    ← LinkFamily.integral_cfCoeffD_hessHeat _ zeroNorm_ghost_le hm]
  ring

/-- **The reference coefficient of a sector is `¼` of the coupling-increment coefficient of the
Hessian kernel of the reference functional times `∑ f²`**: `K^ref_{η²}` decays exponentially
(`exists_abs_referenceKernel_le`), annihilates the gradients and has isotropic second moments,
so `sectorReference q c f η = ¼ (∑_u Π^ref_{μν}(u) u_μ u_ν) ∑_{κ,λ} f_{κλ}²` for `μ ≠ ν`. -/
theorem sectorReference_eq_quarter_incrementCoeffD (q c : ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) {η : ℝ} (hη : 0 < η) {μ ν : ι} (hμν : μ ≠ ν) :
    sectorReference q c f η =
      1 / 4 * incrementCoeffD (referenceKernel q c (η ^ 2)) μ ν * ∑ κ, ∑ l, f κ l ^ 2 := by
  have hm : 0 < η ^ 2 := by positivity
  have hgl := (isCovariant_feynmanFamily (ι := ι) q c).herm.cfCoeffD_properTimeKernel_eq_quarter
    (zeroNorm_feynman_le q c) hm
    (fun r _ hf ↦ cfCoeffD_gluonProperTimeKernel_signedConj q c hm r hf) hf hμν
  have hgh := (isCovariant_ghostFamily (ι := ι)).cfCoeffD_properTimeKernel_eq_quarter
    zeroNorm_ghost_le hm (fun r _ hf ↦ cfCoeffD_ghostProperTimeKernel_signedConj hm r hf) hf hμν
  rw [sectorReference_eq_cfCoeffD_referenceKernel q c hf hη]
  unfold referenceKernel
  rw [cfCoeffD_linear_comb (momentSummable_gluonProperTimeKernel q c hm)
      (momentSummable_ghostProperTimeKernel hm),
    incrementCoeffD_linear_comb (momentSummable_gluonProperTimeKernel q c hm)
      (momentSummable_ghostProperTimeKernel hm)]
  simp only [gluonProperTimeKernel, ghostProperTimeKernel] at hgl hgh ⊢
  rw [hgl, hgh]
  ring

end Reference

end LatticeGauge
