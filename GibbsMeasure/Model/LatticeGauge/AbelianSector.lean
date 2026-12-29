/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.PointedHessian
public import GibbsMeasure.Model.LatticeGauge.OneLoopOperator

/-!
# The sector operators at an abelian background

At an abelian background `U_B(l) = exp (i B(l) t₀)`, `t₀ = diag τ` (`abelianField`), the
sector `(j, k)` of a field is a field of charge `τ_j - τ_k` in the link field `B`; the constant
curvature background is the abelian background of the symmetric gauge
(`curvatureField_eq_abelianField`).

* `linkMono`, `pairing_linkMono_linkMono`, `pairing_sum_linkMono`: monomials with the phase
  `e^{i⟨γ(· - x), B⟩}` of a chain of links, and the adjoint of a link monomial;
  `LinkFamily.siteOp_eq_sum_linkMono`.
* `ghostFamily`, `isCovariant_ghostFamily`: **the Faddeev–Popov family**, covariant with unit
  charge; `ghostForm_abelianField`: **the Faddeev–Popov form at an abelian background is the sum
  over the sectors of the quadratic forms of the Faddeev–Popov family at the fields
  `(τ_j - τ_k) B`**; `affineFamily_ghostFamily`: in the symmetric gauge of `q f` its affine
  family is the Faddeev–Popov operator `ghostRKernel (chargePhase q (s f))`.
* `exists_ghost_hessHeat`: **for the Faddeev–Popov operator, the real part of the heat coefficient
  of order two is the coefficient along the constant curvature field `q f` of the heat Hessian
  kernel `K_σ` of the family at abelian backgrounds, and the ghost logarithmic determinant
  coefficient is `-∫_0^∞ σ⁻¹ e^{-mσ} cf(K_σ, q f) dσ`.**
-/

@[expose] public section

open Complex Finset MagneticKernel
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Link monomials -/

section LinkMono

variable {m m' m'' : Type*} [Fintype m] [Fintype m'] [Fintype m'']

/-- **A link monomial**: `(linkMono v γ A B c)(x) = e^{i⟨γ(· - x), B⟩} A c(x - v)`. -/
noncomputable def linkMono (v : ι → ℤ) (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (A : Matrix m m' ℂ)
    (B : LatticeLink (ι → ℤ) ι → ℝ) (c : (ι → ℤ) → m' → ℂ) : (ι → ℤ) → m → ℂ :=
  fun x ↦ exp (I * chainPair (γ.mapDomain (linkTranslate x)) B) • (A *ᵥ c (x - v))

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomain_linkTranslate_mapDomain_linkTranslate (γ : LatticeLink (ι → ℤ) ι →₀ ℝ)
    (y z : ι → ℤ) :
    (γ.mapDomain (linkTranslate z)).mapDomain (linkTranslate y) =
      γ.mapDomain (linkTranslate (z + y)) := by
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext l
  exact linkTranslate_linkTranslate y z l

omit [Fintype ι] [DecidableEq ι] in
theorem chainPair_sub_left (γ δ : LatticeLink (ι → ℤ) ι →₀ ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ) :
    chainPair (γ - δ) B = chainPair γ B - chainPair δ B := by
  have h := chainPair_add_left (γ - δ) δ B
  rw [sub_add_cancel] at h
  linarith

omit [DecidableEq ι] [Fintype ι] in
/-- **The adjoint of a link monomial**: `⟪linkMono v γ A c, linkMono w δ A' d⟫ =
⟪c, linkMono (w - v) ((δ - γ)(· - v)) (Aᴴ A') d⟫`. -/
theorem pairing_linkMono_linkMono (v w : ι → ℤ) (γ δ : LatticeLink (ι → ℤ) ι →₀ ℝ)
    (A : Matrix m m' ℂ) (A' : Matrix m m'' ℂ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    (c : (ι → ℤ) → m' → ℂ) (d : (ι → ℤ) → m'' → ℂ) :
    pairing (linkMono v γ A B c) (linkMono w δ A' B d) =
      pairing c (linkMono (w - v) ((δ - γ).mapDomain (linkTranslate v)) (Aᴴ * A') B d) := by
  unfold pairing
  rw [← (Equiv.addRight v).tsum_eq]
  refine tsum_congr fun y ↦ ?_
  simp only [Equiv.coe_addRight, linkMono, add_sub_cancel_right]
  rw [show y + v - w = y - (w - v) by abel]
  simp only [Matrix.star_mulVec, star_smul, smul_dotProduct, dotProduct_smul, smul_smul]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [mapDomain_linkTranslate_mapDomain_linkTranslate, Finsupp.mapDomain_sub, chainPair_sub_left,
    show star (exp (I * (chainPair (γ.mapDomain (linkTranslate (y + v))) B : ℂ))) =
      exp (-(I * (chainPair (γ.mapDomain (linkTranslate (y + v))) B : ℂ))) by
        rw [show star (exp (I * (chainPair (γ.mapDomain (linkTranslate (y + v))) B : ℂ))) =
          conj (exp (I * (chainPair (γ.mapDomain (linkTranslate (y + v))) B : ℂ))) from rfl,
          ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul],
    ← Complex.exp_add, add_comm v y]
  congr 1
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype m] in
theorem finite_support_linkMono {c : (ι → ℤ) → m' → ℂ} (hc : (Function.support c).Finite)
    (v : ι → ℤ) (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (A : Matrix m m' ℂ)
    (B : LatticeLink (ι → ℤ) ι → ℝ) : (Function.support (linkMono v γ A B c)).Finite := by
  refine (hc.image (· + v)).subset fun x hx ↦ ?_
  refine ⟨x - v, ?_, by simp⟩
  intro h
  apply hx
  simp only [linkMono, h, Matrix.mulVec_zero, smul_zero]

omit [DecidableEq ι] [Fintype ι] in
/-- **The pairing of two sums of link monomials** of a finitely supported field. -/
theorem pairing_sum_linkMono {β : Type*} (s : Finset β) (v : β → ι → ℤ)
    (γ : β → LatticeLink (ι → ℤ) ι →₀ ℝ) (A : β → Matrix m m' ℂ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    {c : (ι → ℤ) → m' → ℂ} (hc : (Function.support c).Finite) :
    pairing (∑ a ∈ s, linkMono (v a) (γ a) (A a) B c) (∑ b ∈ s, linkMono (v b) (γ b) (A b) B c) =
      ∑ a ∈ s, ∑ b ∈ s, pairing c (linkMono (v b - v a)
        ((γ b - γ a).mapDomain (linkTranslate (v a))) ((A a)ᴴ * A b) B c) := by
  rw [pairing_sum_left s fun a _ ↦ finite_support_linkMono hc (v a) (γ a) (A a) B]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [pairing_sum (finite_support_linkMono hc (v a) (γ a) (A a) B)]
  exact Finset.sum_congr rfl fun b _ ↦ pairing_linkMono_linkMono _ _ _ _ _ _ _ _ _

end LinkMono

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
/-- **The operator of a local family is a sum of link monomials.** -/
theorem siteOp_eq_sum_linkMono (F : LinkFamily K ι n) (B : LatticeLink (ι → ℤ) ι → ℝ)
    (c : (ι → ℤ) → n → ℂ) : F.siteOp B c = ∑ m, linkMono (F.v m) (F.γ m) (F.M m) B c := by
  funext y
  simp only [siteOp, linkMono, Finset.sum_apply]

end LinkFamily

/-! ### Abelian backgrounds -/

section Abelian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The abelian background** `U_B(l) = exp (i B(l) t₀) = diag (e^{i B(l) τ_k})` of a real link
field `B`, for the diagonal generator `t₀ = diag τ`. -/
noncomputable def abelianField (τ : n → ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ) :
    LatticeLink (ι → ℤ) ι → unitary (Matrix n n ℂ) :=
  fun l ↦ diagPhase fun k ↦ B l * τ k

/-- The constant curvature background is the abelian background of the symmetric gauge. -/
theorem curvatureField_eq_abelianField (τ : n → ℝ) (f : ι → ι → ℝ) :
    curvatureField τ f = abelianField τ (symGauge f) :=
  rfl

/-- The chains `δ_{(0,μ)}` and `0` of the two terms of the difference in the direction `μ`. -/
noncomputable def ghostChain (μ : ι) (b : Bool) : LatticeLink (ι → ℤ) ι →₀ ℝ :=
  if b then Finsupp.single ⟨0, μ⟩ 1 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem chainPair_single_mapDomain_linkTranslate (x : ι → ℤ) (l : LatticeLink (ι → ℤ) ι)
    (B : LatticeLink (ι → ℤ) ι → ℝ) :
    chainPair ((Finsupp.single l (1 : ℝ)).mapDomain (linkTranslate x)) B =
      B (linkTranslate x l) := by
  rw [Finsupp.mapDomain_single, chainPair, Finsupp.sum_single_index (by simp), one_mul]

omit [Fintype ι] in
/-- **The sector entries of the difference at an abelian background are sums of link
monomials** of the sector scalar field, for the field `(τ_j - τ_k) B`. -/
theorem backgroundDifference_abelianField_apply (τ : n → ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    (C : (ι → ℤ) → selfAdjoint (Matrix n n ℂ)) (x : ι → ℤ) (μ : ι) (j k : n) :
    (backgroundDifference unitVec (abelianField τ B) C x μ : Matrix n n ℂ) j k =
      (∑ b, linkMono (ghostShift μ b) (ghostChain μ b) (ghostRow b) ((τ j - τ k) • B)
        (sectorScalar C j k)) x () := by
  simp only [backgroundDifference_apply, Matrix.sub_apply, abelianField,
    unitaryConj_diagPhase_apply, Finset.sum_apply, Fintype.sum_bool, ghostShift, ghostRow,
    ghostChain, ↓reduceIte, Bool.false_eq_true, linkMono, Pi.smul_apply, smul_eq_mul, sub_zero,
    sub_neg_eq_add, sectorScalar, Finsupp.mapDomain_zero, chainPair_zero_left,
    chainPair_single_mapDomain_linkTranslate, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Finset.sum_singleton, linkTranslate_eq_mk, zero_add]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, unitVec]
  push_cast
  ring_nf

/-- **The Faddeev–Popov family**: the monomials `(μ, a, b)` with displacement `v_b - v_a`,
matrix `A_aᴴ A_b` (`ghostShift`, `ghostRow`) and chain `(γ_b - γ_a)(· - v_a)` (`ghostChain`). -/
noncomputable def ghostFamily (ι : Type*) [Fintype ι] [DecidableEq ι] :
    LinkFamily (ι × Bool × Bool) ι Unit where
  v p := ghostShift p.1 p.2.2 - ghostShift p.1 p.2.1
  M p := (ghostRow p.2.1)ᴴ * ghostRow p.2.2
  γ p := (ghostChain p.1 p.2.2 - ghostChain p.1 p.2.1).mapDomain
    (linkTranslate (ghostShift p.1 p.2.1))

/-- **The Faddeev–Popov form at an abelian background is a sum over the charged sectors of the
quadratic forms of the Faddeev–Popov family** at the fields `(τ_j - τ_k) B`, for a finitely
supported `C` and `S` containing the support of the differences. -/
theorem ghostForm_abelianField (τ : n → ℝ)
    (B : LatticeLink (ι → ℤ) ι → ℝ) {C : (ι → ℤ) → selfAdjoint (Matrix n n ℂ)}
    (hC : (Function.support C).Finite) (S : Finset (ι → ℤ))
    (hS : ∀ x ∉ S, ∀ μ, backgroundDifference unitVec (abelianField τ B) C x μ = 0) :
    ghostForm unitVec (abelianField τ B) (reTrace n) S C =
      ∑ j, ∑ k, (pairing (sectorScalar C j k)
        ((ghostFamily ι).siteOp ((τ j - τ k) • B) (sectorScalar C j k))).re := by
  set D : (ι → ℤ) → ι → Matrix n n ℂ := backgroundDifference unitVec (abelianField τ B) C
  have hc (j k : n) : (Function.support (sectorScalar C j k)).Finite := by
    refine hC.subset fun x hx ↦ ?_
    intro h
    apply hx
    funext u
    simp [sectorScalar, h]
  have hpair (j k : n) : pairing (sectorScalar C j k)
      ((ghostFamily ι).siteOp ((τ j - τ k) • B) (sectorScalar C j k)) =
        ∑ x ∈ S, ∑ μ, star (D x μ j k) * D x μ j k := by
    rw [LinkFamily.siteOp_eq_sum_linkMono, Fintype.sum_prod_type, pairing_sum (hc j k)]
    simp_rw [Fintype.sum_prod_type, pairing_sum (hc j k)]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [ghostFamily]
    rw [← pairing_sum_linkMono _ (fun b ↦ ghostShift μ b) (fun b ↦ ghostChain μ b)
      (fun b ↦ ghostRow b) ((τ j - τ k) • B) (hc j k), pairing, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [D, backgroundDifference_abelianField_apply τ B, dotProduct,
        Finset.univ_unique, Finset.sum_singleton, Pi.star_apply]
    · intro x hx
      have h := backgroundDifference_abelianField_apply τ B C x μ j k
      have h0 : (backgroundDifference unitVec (abelianField τ B) C x μ : Matrix n n ℂ) = 0 :=
        hS x hx μ
      rw [h0] at h
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.star_apply, ← h,
        Matrix.zero_apply, star_zero, zero_mul]
  have hsa (x : ι → ℤ) (μ : ι) : IsSelfAdjoint (D x μ) :=
    isSelfAdjoint_backgroundDifference (A := Matrix n n ℂ) unitVec (abelianField τ B) C x μ
  have hre (x : ι → ℤ) (μ : ι) : reTrace n (D x μ * D x μ) =
      ∑ j, ∑ k, (star (D x μ j k) * D x μ j k).re :=
    reTrace_mul_self_of_isSelfAdjoint (hsa x μ)
  have hcomm (g : (ι → ℤ) → ι → n → n → ℝ) :
      ∑ x ∈ S, ∑ μ, ∑ j, ∑ k, g x μ j k = ∑ j, ∑ k, ∑ x ∈ S, ∑ μ, g x μ j k :=
    calc ∑ x ∈ S, ∑ μ, ∑ j, ∑ k, g x μ j k = ∑ x ∈ S, ∑ j, ∑ μ, ∑ k, g x μ j k :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ x ∈ S, ∑ j, ∑ k, ∑ μ, g x μ j k :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ x ∈ S, ∑ k, ∑ μ, g x μ j k := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ x ∈ S, ∑ μ, g x μ j k := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [ghostForm]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ hre x μ]
  simp only [hpair, re_sum]
  exact hcomm fun x μ j k ↦ (star (D x μ j k) * D x μ j k).re

/-- **The Faddeev–Popov family is covariant with unit charge** (the charge is carried by the
field `(τ_j - τ_k) B`). -/
theorem isCovariant_ghostFamily : (ghostFamily ι).IsCovariant 1 := by
  rintro ⟨μ, a, b⟩ lam
  simp only [ghostFamily, chainPair_mapDomain_linkTranslate, chainPair_sub_left, one_mul]
  cases a <;> cases b <;>
    simp [ghostChain, ghostShift, chainPair, linkGrad_apply, linkTranslate_eq_mk, unitVec,
      Finsupp.sum_single_index]

omit [DecidableEq ι] in
theorem affineField_zero_dir (f : ι → ι → ℝ) (μ : ι) :
    affineField f ⟨0, μ⟩ = 0 := by
  simp [affineField]

theorem affineField_neg_unitVec (f : ι → ι → ℝ) (hf : ∀ a b, f b a = -f a b) (μ : ι) :
    affineField f ⟨-unitVec μ, μ⟩ = 0 := by
  have hμ : f μ μ = 0 := by linarith [hf μ μ]
  simp only [affineField, unitVec, Pi.neg_apply, Pi.single_apply, Int.cast_neg, Int.cast_ite,
    Int.cast_one, Int.cast_zero]
  rw [Finset.sum_eq_single μ (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp [hμ]

/-- **The magnetic restriction of the Faddeev–Popov family**: its affine family in the symmetric
gauge of `q f` is the Faddeev–Popov operator of charge `q` at the curvature `s f`. -/
theorem affineFamily_ghostFamily (q : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (s : ℝ) :
    LinkFamily.affineFamily (ghostFamily ι) (affineField (q • f)) s =
      ghostRKernel (chargePhase q (s • f)) := by
  have hqf : ∀ a b, (q • f) b a = -(q • f) a b := fun a b ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hf a b, mul_neg]
  have hθ (μ : ι) : chargePhase q (s • f) (unitVec μ) (-unitVec μ) = 0 := by
    rw [map_neg, chargePhase_unitVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    have : f μ μ = 0 := by linarith [hf μ μ]
    simp [this]
  rw [LinkFamily.affineFamily, ghostRKernel, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [ghostFamily]
  congr 1
  rw [chainPair_mapDomain_linkTranslate, chainPair_sub_left]
  cases a <;> cases b <;>
    simp [ghostChain, ghostShift, chainPair, linkTranslate_eq_mk, Finsupp.sum_single_index,
      affineField_zero_dir, affineField_neg_unitVec _ hqf, MagneticKernel.phase, hθ]

theorem oneNorm_unitVec_le (μ : ι) : oneNorm (unitVec μ) ≤ 1 := by
  classical
  rw [oneNorm, Finset.sum_eq_single μ (fun b _ hb ↦ by simp [unitVec, hb]) (by simp)]
  simp [unitVec]

theorem oneNorm_ghostShift_le (μ : ι) (b : Bool) : oneNorm (ghostShift μ b) ≤ 1 := by
  cases b
  · simp [ghostShift, oneNorm]
  · simp only [ghostShift, ↓reduceIte]
    have : oneNorm (-unitVec μ) = oneNorm (unitVec μ) := by simp [oneNorm]
    rw [this]
    exact oneNorm_unitVec_le μ

theorem ghostFamily_bounds :
    (∀ m, oneNorm ((ghostFamily ι).v m) ≤ 2) ∧
      (∀ m, ∀ l ∈ ((ghostFamily ι).γ m).support, oneNorm l.site ≤ 2) ∧
        ∀ m, chainL1 ((ghostFamily ι).γ m) ≤ 2 := by
  classical
  refine ⟨fun ⟨μ, a, b⟩ ↦ ?_, fun ⟨μ, a, b⟩ l hl ↦ ?_, fun ⟨μ, a, b⟩ ↦ ?_⟩
  · simp only [ghostFamily]
    have := oneNorm_sub_le' (ghostShift μ b) (ghostShift μ a)
    linarith [oneNorm_ghostShift_le μ a, oneNorm_ghostShift_le μ b]
  · simp only [ghostFamily] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hl)
    have hl₀' : l₀ = ⟨0, μ⟩ := by
      rcases Finset.mem_union.1 (Finsupp.support_sub hl₀) with h | h <;>
        · simp only [ghostChain] at h
          split_ifs at h
          · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h)
          · simp at h
    subst hl₀'
    simp only [linkTranslate_eq_mk, zero_add]
    linarith [oneNorm_ghostShift_le μ a]
  · simp only [ghostFamily, chainL1_mapDomain_linkTranslate]
    refine (chainL1_eq_sum_of_subset (S := {⟨0, μ⟩}) fun l hl ↦ ?_).trans_le ?_
    · rcases Finset.mem_union.1 (Finsupp.support_sub hl) with h | h <;>
        · simp only [ghostChain] at h
          split_ifs at h
          · exact Finsupp.support_single_subset h
          · simp at h
    · simp only [Finset.sum_singleton, Finsupp.sub_apply, ghostChain]
      cases a <;> cases b <;> simp

/-- **The Faddeev–Popov heat Hessian kernel**: there is a kernel jet `J` of the Faddeev–Popov
operator of charge `q` at the curvature `s f` (symbols `ε, 0, 0`) such that for every `σ` the real
part of its heat coefficient of order two is the coefficient along the constant curvature field
`q f` of the heat Hessian kernel `K_σ = Re hessHeat (ghostFamily ι) σ` of the Faddeev–Popov
family at abelian backgrounds, and the ghost logarithmic determinant coefficient is
`-∫_0^∞ σ⁻¹ e^{-mσ} cf(K_σ, q f) dσ`. -/
theorem exists_ghost_hessHeat (q : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) :
    ∃ J : KJet ι Unit, (∀ κ, symb J.k₀ κ = (latticeLaplaceSymbol κ : ℂ) • 1) ∧
      (∃ r : ℕ, ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) ∧
      (∀ κ, symb J.k₁ κ = 0) ∧ (∀ κ, symb J.k₂ κ = 0) ∧
      (∀ σ : ℝ, (heatCoeff (fun a b ↦ q / 2 * f a b) J σ 2).re =
        cfCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) (q • f)) ∧
      ∀ m : ℝ, 0 < m → MagneticSymbol.logDetCoeff (n := Unit) (fun a b ↦ q / 2 * f a b)
        (fun _ ↦ 0) (fun _ ↦ 0) m = -∫ σ in Set.Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) *
          cfCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) (q • f) := by
  have hΘ : ∀ a b, (fun a b ↦ q / 2 * f a b) b a = -(fun a b ↦ q / 2 * f a b) a b :=
    fun a b ↦ by simp only [hf a b, mul_neg]
  obtain ⟨J, r, M, B, D, hJ, hsupp, -, hB, h0, hD, hD0, hD2⟩ := (isExpFamily_ghost q f).exists_jet
  have hsymb (s : ℝ) (κ : ι → ℝ) : symb (ghostRKernel (chargePhase q (s • f))) κ =
      (latticeLaplaceSymbol κ : ℂ) • 1 := by
    rw [symb_ghostRKernel, ghostKernelSymbol_chargePhase q (smul_antisymm hf s)]
  have hDeq (s : ℝ) (κ : ι → ℝ) : D s κ = 0 := by
    have h1 := hD s κ
    have e : (fun t ↦ symb (ghostRKernel (chargePhase q (t • f))) κ) =
        fun _ ↦ (latticeLaplaceSymbol κ : ℂ) • (1 : Matrix Unit Unit ℂ) :=
      funext fun t ↦ by rw [hsymb]
    rw [e] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have hJ1 (κ : ι → ℝ) : symb J.k₁ κ = 0 := by rw [← hD0 κ, hDeq 0 κ]
  have hJ2 (κ : ι → ℝ) : symb J.k₂ κ = 0 := by
    have h1 := hD2 κ
    have e : (fun t ↦ D t κ) = fun _ ↦ (0 : Matrix Unit Unit ℂ) := funext fun t ↦ hDeq t κ
    rw [e] at h1
    have h2 := h1.unique (hasDerivAt_const _ _)
    have : (2 : ℂ) ≠ 0 := two_ne_zero
    exact (smul_eq_zero.1 h2).resolve_left this
  have heq (s : ℝ) := affineFamily_ghostFamily (ι := ι) q hf s
  have hTheta : (fun a b ↦ q / 2 * f a b) = fun a b ↦ 1 * ((q • f) a b / 2) := by
    funext a b
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hv, hγ, hΓ⟩ := ghostFamily_bounds (ι := ι)
  have hcf (σ : ℝ) : (heatCoeff (fun a b ↦ q / 2 * f a b) J σ 2).re =
      cfCoeffD (fun b b' ↦ (hessHeat (ghostFamily ι) σ b b').re) (q • f) := by
    rw [hTheta]
    refine re_heatCoeff_two_eq_cfCoeffD isCovariant_ghostFamily (q • f) J hJ
      (fun s _ ↦ by rw [heq s]; exact hsupp s) (fun s hs ↦ by rw [heq s]; exact hB s hs)
      (by norm_num) hv hγ (by norm_num) hΓ σ
  have h₀ (κ : ι → ℝ) : symb J.k₀ κ = (latticeLaplaceSymbol κ : ℂ) • 1 := by
    rw [h0, hsymb 0]
  refine ⟨J, h₀, ⟨r, hJ⟩, hJ1, hJ2, hcf, fun m hm ↦ ?_⟩
  have := logDetCoeff_eq_properTime_heatCoeff _ hΘ J h₀ hJ hm
  rw [show symb J.k₁ = fun _ ↦ 0 from funext hJ1, show symb J.k₂ = fun _ ↦ 0 from funext hJ2]
    at this
  rw [this]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
  simp only [hcf]

end Abelian

end LatticeGauge
