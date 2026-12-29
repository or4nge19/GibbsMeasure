/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AbelianSector

/-!
# The Feynman-gauge operator at an abelian background

The second variation of the Wilson action plus the Feynman gauge-fixing term at an abelian
background `U_B(l) = exp (i B(l) t₀)`, sector by sector, as the quadratic form of a local family
of link monomials covariant in the link field `B`.

* Operations on local families: `LinkFamily.add`, `smul`, `adjoint`, the Hermitian part `herm`
  and `indexed`, with their operators (`siteOp_add`, …), affine families (`affineFamily_add`,
  `affineFamily_herm`: the affine family of `F.herm` is `hermK` of that of `F`) and covariance
  (`IsCovariant.add`, `.adjoint`, `.herm`, `.indexed`); `re_pairing_siteOp_herm`: a family and
  its Hermitian part have the same real quadratic form.
* `pairFamily`: the family of a sesquilinear form `∑_x (∑_j z_j e^{iζ_j}) ∑_{a,b} C_{ab}
  conj (w_b) w_a` of link amplitudes (`pairing_siteOp_pairFamily`), covariant when the amplitude
  chains run from `0` to `-v_a` and the multiplier chains are closed (`isCovariant_pairFamily`).
* `gaugeFamily`, `isCovariant_gaugeFamily`, `gaugeFixingForm_abelianField`: the gauge-fixing
  form at an abelian background is the sum over the sectors of the quadratic forms of the
  gauge-fixing family of charge `τ_j - τ_k`.
* `loopChain`, `planeChain`, `planeRow`, `planeFamily`: the plaquette amplitudes of a plane;
  `backgroundHessian_abelianField`: **the plaquette Hessian at an abelian background is the sum
  over the sectors and the planes of the quadratic forms of the plane families** of charge
  `τ_j - τ_k` and mean charge `(τ_j + τ_k)/2`.
* `feynmanFamily`, `isCovariant_feynmanFamily`, `feynmanForm_abelianField`: **the Feynman-gauge
  form at an abelian background is the sum over the sectors of the quadratic forms of the
  Hermitian Feynman-gauge families.**
-/

@[expose] public section

open Complex Finset MagneticKernel
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace LinkFamily

variable {K K' n : Type*} [Fintype K] [Fintype K'] [Fintype n] [DecidableEq n]

/-! ### Operations on local families -/

/-- The sum of two local families. -/
def add (F : LinkFamily K ι n) (G : LinkFamily K' ι n) : LinkFamily (K ⊕ K') ι n where
  v := Sum.elim F.v G.v
  M := Sum.elim F.M G.M
  γ := Sum.elim F.γ G.γ

/-- A local family with its matrices multiplied by `z`. -/
def smul (z : ℂ) (F : LinkFamily K ι n) : LinkFamily K ι n where
  v := F.v
  M m := z • F.M m
  γ := F.γ

/-- **The adjoint family**: the monomials `(-v_m, M_mᴴ, -γ_m(· - v_m))`. -/
noncomputable def adjoint (F : LinkFamily K ι n) : LinkFamily K ι n where
  v m := -F.v m
  M m := (F.M m)ᴴ
  γ m := -(F.γ m).mapDomain (linkTranslate (F.v m))

/-- **The Hermitian family** `½ F + ½ F*`. -/
noncomputable def herm (F : LinkFamily K ι n) : LinkFamily (K ⊕ K) ι n :=
  (F.smul (1 / 2)).add (F.adjoint.smul (1 / 2))

variable (F : LinkFamily K ι n) (G : LinkFamily K' ι n)

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem siteOp_add (B : LatticeLink (ι → ℤ) ι → ℝ) (c : (ι → ℤ) → n → ℂ) :
    (F.add G).siteOp B c = F.siteOp B c + G.siteOp B c := by
  funext y
  simp [siteOp, add, Fintype.sum_sum_type]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem siteOp_smul (z : ℂ) (B : LatticeLink (ι → ℤ) ι → ℝ) (c : (ι → ℤ) → n → ℂ) :
    (F.smul z).siteOp B c = z • F.siteOp B c := by
  funext y
  simp only [siteOp, smul, Pi.smul_apply, Finset.smul_sum, Matrix.smul_mulVec, smul_comm z]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem affineFamily_add (a : LatticeLink (ι → ℤ) ι → ℝ) (s : ℝ) :
    affineFamily (F.add G) a s = affineFamily F a s + affineFamily G a s := by
  simp [affineFamily, add, Fintype.sum_sum_type]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem affineFamily_smul (z : ℂ) (a : LatticeLink (ι → ℤ) ι → ℝ) (s : ℝ) :
    affineFamily (F.smul z) a s = z • affineFamily F a s := by
  simp only [affineFamily, smul, Finset.smul_sum, Finsupp.smul_single, smul_comm z]

variable {F G}

omit [Fintype ι] [Fintype K] [Fintype K'] [Fintype n] [DecidableEq n] in
theorem IsCovariant.add {q : ℝ} (hF : F.IsCovariant q) (hG : G.IsCovariant q) :
    (F.add G).IsCovariant q := by
  rintro (m | m) lam
  · exact hF m lam
  · exact hG m lam

omit [Fintype ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem IsCovariant.smul {q : ℝ} (hF : F.IsCovariant q) (z : ℂ) : (F.smul z).IsCovariant q :=
  fun m lam ↦ hF m lam

omit [Fintype ι] in
theorem linkGrad_linkTranslate (lam : (ι → ℤ) → ℝ) (v : ι → ℤ) :
    (fun l ↦ linkGrad lam (linkTranslate v l)) = linkGrad fun x ↦ lam (x + v) := by
  funext l
  simp only [linkGrad_apply, linkTranslate_eq_mk]
  congr 2
  abel

omit [Fintype ι] [DecidableEq ι] in
theorem chainPair_neg_left (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ) :
    chainPair (-γ) B = -chainPair γ B := by
  rw [← zero_sub, chainPair_sub_left, chainPair_zero_left, zero_sub]

omit [Fintype K] [Fintype n] [DecidableEq n] [Fintype ι] in
theorem IsCovariant.adjoint {q : ℝ} (hF : F.IsCovariant q) : F.adjoint.IsCovariant q := by
  intro m lam
  simp only [LinkFamily.adjoint]
  rw [chainPair_neg_left, chainPair_mapDomain_linkTranslate, linkGrad_linkTranslate,
    hF m fun x ↦ lam (x + F.v m), neg_neg, neg_add_cancel, zero_add]
  ring

omit [Fintype K] [Fintype n] [DecidableEq n] [Fintype ι] in
theorem IsCovariant.herm {q : ℝ} (hF : F.IsCovariant q) : F.herm.IsCovariant q :=
  (hF.smul _).add (hF.adjoint.smul _)

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- The adjoint of a link monomial, read against `c`:
`⟪c, linkMono (-v) (-γ(· - v)) Mᴴ c⟫ = conj ⟪c, linkMono v γ M c⟫`. -/
theorem pairing_linkMono_adjoint (v : ι → ℤ) (γ : LatticeLink (ι → ℤ) ι →₀ ℝ)
    (M : Matrix n n ℂ) (B : LatticeLink (ι → ℤ) ι → ℝ) (c : (ι → ℤ) → n → ℂ) :
    pairing c (linkMono (-v) (-γ.mapDomain (linkTranslate v)) Mᴴ B c) =
      conj (pairing c (linkMono v γ M B c)) := by
  unfold pairing
  rw [Complex.conj_tsum]
  conv_rhs => rw [← (Equiv.addRight v).tsum_eq]
  refine tsum_congr fun y ↦ ?_
  simp only [Equiv.coe_addRight, linkMono, sub_neg_eq_add, add_sub_cancel_right]
  have hneg : (-γ.mapDomain (linkTranslate v)).mapDomain (linkTranslate y) =
      -(γ.mapDomain (linkTranslate v)).mapDomain (linkTranslate y) := by
    rw [← zero_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_zero, zero_sub]
  rw [hneg, chainPair_neg_left, mapDomain_linkTranslate_mapDomain_linkTranslate]
  have e : conj (star (c (y + v)) ⬝ᵥ
      exp (I * (chainPair (γ.mapDomain (linkTranslate (y + v))) B : ℂ))
      • (M *ᵥ c y)) = exp (-(I * (chainPair (γ.mapDomain (linkTranslate (y + v))) B : ℂ))) *
        (star (c y) ⬝ᵥ (Mᴴ *ᵥ c (y + v))) := by
    rw [dotProduct_smul, smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
    congr 1
    rw [show conj (star (c (y + v)) ⬝ᵥ (M *ᵥ c y)) = star (star (c (y + v)) ⬝ᵥ (M *ᵥ c y)) from rfl,
      ← Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  rw [e, dotProduct_smul, smul_eq_mul, add_comm v y]
  congr 2
  push_cast
  ring

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- **The quadratic form of the Hermitian family is the real part of the quadratic form.** -/
theorem re_pairing_siteOp_herm (F : LinkFamily K ι n) (B : LatticeLink (ι → ℤ) ι → ℝ)
    {c : (ι → ℤ) → n → ℂ} (hc : (Function.support c).Finite) :
    (pairing c (F.herm.siteOp B c)).re = (pairing c (F.siteOp B c)).re := by
  have hadj : pairing c (F.adjoint.siteOp B c) = conj (pairing c (F.siteOp B c)) := by
    rw [siteOp_eq_sum_linkMono, siteOp_eq_sum_linkMono, pairing_sum hc, pairing_sum hc,
      map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ pairing_linkMono_adjoint _ _ _ _ _
  rw [LinkFamily.herm, siteOp_add, siteOp_smul, siteOp_smul, pairing_add hc, pairing_smul,
    pairing_smul, hadj, Complex.add_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re]
  ring

omit [Fintype n] [DecidableEq n] in
/-- **The magnetic restriction of the adjoint family is the adjoint kernel** of the affine
family, for an alternating phase. -/
theorem affineFamily_adjoint {q : ℝ} (hF : F.IsCovariant q) (Θ : ι → ι → ℝ)
    (hΘ : ∀ x, intPhase Θ x x = 0) {a : LatticeLink (ι → ℤ) ι → ℝ}
    (ha : ∀ y l, a (linkTranslate y l) = a l + linkGrad (fun x ↦ intPhase Θ y x) l) (s : ℝ) :
    affineFamily F.adjoint a s = adjK (affineFamily F a s) := by
  rw [affineFamily, affineFamily, adjK_finset_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [adjK_single]
  simp only [LinkFamily.adjoint]
  have hα : chainPair (-(F.γ m).mapDomain (linkTranslate (F.v m))) a = -chainPair (F.γ m) a := by
    rw [chainPair_neg_left, chainPair_mapDomain_linkTranslate]
    have hshift : (fun l ↦ a (linkTranslate (F.v m) l)) =
        a + linkGrad (fun x ↦ intPhase Θ (F.v m) x) :=
      funext fun l ↦ ha (F.v m) l
    rw [hshift, chainPair_add_right, hF m, map_neg, hΘ, map_zero]
    ring
  rw [hα, Matrix.conjTranspose_smul]
  congr 2
  rw [show star (exp (I * ((s : ℂ) * (chainPair (F.γ m) a : ℂ)))) =
      conj (exp (I * ((s : ℂ) * (chainPair (F.γ m) a : ℂ)))) from rfl, ← Complex.exp_conj, map_mul,
    Complex.conj_I, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast
  ring_nf

omit [Fintype n] [DecidableEq n] in
/-- **The magnetic restriction of the Hermitian family is the Hermitian part** of the affine
family. -/
theorem affineFamily_herm {q : ℝ} (hF : F.IsCovariant q) (Θ : ι → ι → ℝ)
    (hΘ : ∀ x, intPhase Θ x x = 0) {a : LatticeLink (ι → ℤ) ι → ℝ}
    (ha : ∀ y l, a (linkTranslate y l) = a l + linkGrad (fun x ↦ intPhase Θ y x) l) (s : ℝ) :
    affineFamily F.herm a s = hermK (affineFamily F a s) := by
  rw [LinkFamily.herm, affineFamily_add, affineFamily_smul, affineFamily_smul,
    affineFamily_adjoint hF Θ hΘ ha, hermK, smul_add]

/-- An indexed family of local families on the same monomials, as one local family. -/
def indexed {I : Type*} (F : I → LinkFamily K ι n) : LinkFamily (I × K) ι n where
  v p := (F p.1).v p.2
  M p := (F p.1).M p.2
  γ p := (F p.1).γ p.2

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem siteOp_indexed {I : Type*} [Fintype I] (F : I → LinkFamily K ι n)
    (B : LatticeLink (ι → ℤ) ι → ℝ) (c : (ι → ℤ) → n → ℂ) :
    (indexed F).siteOp B c = ∑ i, (F i).siteOp B c := by
  funext y
  simp only [siteOp, indexed, Fintype.sum_prod_type, Finset.sum_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem affineFamily_indexed {I : Type*} [Fintype I] (F : I → LinkFamily K ι n)
    (a : LatticeLink (ι → ℤ) ι → ℝ) (s : ℝ) :
    affineFamily (indexed F) a s = ∑ i, affineFamily (F i) a s := by
  simp only [affineFamily, indexed, Fintype.sum_prod_type]

omit [Fintype ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem IsCovariant.indexed {I : Type*} {F : I → LinkFamily K ι n} {q : ℝ}
    (hF : ∀ i, (F i).IsCovariant q) : (LinkFamily.indexed F).IsCovariant q :=
  fun p lam ↦ hF p.1 p.2 lam

end LinkFamily

/-! ### Families of sesquilinear forms of link amplitudes -/

section PairFamily

variable {n α β : Type*} [Fintype n] [DecidableEq n] [Fintype α] [Fintype β]

/-- **The family of a sesquilinear form of link amplitudes**: for the amplitudes
`w_a = linkMono (v a) (γ a) (A a)`, the multiplier `∑_j z_j e^{i⟨ζ_j(· - x), B⟩}` and the
coefficients `C_{ab}`, the monomials `(a, b, j)` of the operator of
`∑_x (∑_j z_j e^{iζ_j(x)}) ∑_{a,b} C_{ab} conj (w_b(x)) w_a(x)`
(`pairing_siteOp_pairFamily`). -/
noncomputable def pairFamily (v : α → ι → ℤ) (γ : α → LatticeLink (ι → ℤ) ι →₀ ℝ)
    (A : α → Matrix Unit n ℂ) (z : β → ℂ) (ζ : β → LatticeLink (ι → ℤ) ι →₀ ℝ)
    (C : α → α → ℂ) : LinkFamily (α × α × β) ι n where
  v p := v p.1 - v p.2.1
  M p := (z p.2.2 * C p.1 p.2.1) • ((A p.2.1)ᴴ * A p.1)
  γ p := (γ p.1 + ζ p.2.2 - γ p.2.1).mapDomain (linkTranslate (v p.2.1))

omit [Fintype ι] [DecidableEq ι] in
theorem linkMono_smul {m m' : Type*} [Fintype m'] (v : ι → ℤ)
    (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (z : ℂ) (M : Matrix m m' ℂ)
    (B : LatticeLink (ι → ℤ) ι → ℝ) (c : (ι → ℤ) → m' → ℂ) :
    linkMono v γ (z • M) B c = z • linkMono v γ M B c := by
  funext x
  simp only [linkMono, Matrix.smul_mulVec, Pi.smul_apply, smul_comm z]

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- **The quadratic form of a sesquilinear family**:
`⟪c, H c⟫ = ∑_{a,b,j} z_j C_{ab} ⟪w_b, e^{iζ_j} w_a⟫`. -/
theorem pairing_siteOp_pairFamily (v : α → ι → ℤ) (γ : α → LatticeLink (ι → ℤ) ι →₀ ℝ)
    (A : α → Matrix Unit n ℂ) (z : β → ℂ) (ζ : β → LatticeLink (ι → ℤ) ι →₀ ℝ)
    (C : α → α → ℂ) (B : LatticeLink (ι → ℤ) ι → ℝ) {c : (ι → ℤ) → n → ℂ}
    (hc : (Function.support c).Finite) :
    pairing c ((pairFamily v γ A z ζ C).siteOp B c) = ∑ a, ∑ b, ∑ j, z j * C a b *
      pairing (linkMono (v b) (γ b) (A b) B c) (linkMono (v a) (γ a + ζ j) (A a) B c) := by
  rw [LinkFamily.siteOp_eq_sum_linkMono, pairing_sum hc, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [pairFamily]
  rw [linkMono_smul, pairing_smul, pairing_linkMono_linkMono]

omit [Fintype n] [DecidableEq n] [Fintype α] [Fintype β] [Fintype ι] in
/-- **Covariance of a sesquilinear family**: if every amplitude chain runs from `0` to `-v_a`
with charge `q` and the multiplier chains are closed, the family is covariant with charge `q`. -/
theorem isCovariant_pairFamily {q : ℝ} {v : α → ι → ℤ} {γ : α → LatticeLink (ι → ℤ) ι →₀ ℝ}
    (hγ : ∀ a (lam : (ι → ℤ) → ℝ), chainPair (γ a) (linkGrad lam) = q * (lam (-v a) - lam 0))
    (A : α → Matrix Unit n ℂ) (z : β → ℂ) {ζ : β → LatticeLink (ι → ℤ) ι →₀ ℝ}
    (hζ : ∀ j (lam : (ι → ℤ) → ℝ), chainPair (ζ j) (linkGrad lam) = 0) (C : α → α → ℂ) :
    (pairFamily v γ A z ζ C).IsCovariant q := by
  rintro ⟨a, b, j⟩ lam
  simp only [pairFamily]
  rw [chainPair_mapDomain_linkTranslate, LinkFamily.linkGrad_linkTranslate, chainPair_sub_left,
    chainPair_add_left, hγ, hγ, hζ]
  simp only [zero_add, neg_add_cancel]
  rw [show -v a + v b = -(v a - v b) by abel]
  ring

end PairFamily


/-! ### The gauge-fixing form at an abelian background -/

section Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] [DecidableEq ι] in
theorem chainPair_smul_left (q : ℝ) (γ : LatticeLink (ι → ℤ) ι →₀ ℝ)
    (B : LatticeLink (ι → ℤ) ι → ℝ) : chainPair (q • γ) B = q * chainPair γ B := by
  unfold chainPair
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ by rw [smul_eq_mul, mul_assoc]

/-- The chains `0` and `-δ_{(-e_μ, μ)}` of the two terms of the divergence in the direction `μ`:
the second is transported back along the link `(x - e_μ, μ)`. -/
noncomputable def gaugeChain (a : ι × Bool) : LatticeLink (ι → ℤ) ι →₀ ℝ :=
  if a.2 then -Finsupp.single ⟨-unitVec a.1, a.1⟩ 1 else 0

omit [Fintype ι] in
theorem chainPair_gaugeChain_mapDomain (a : ι × Bool) (x : ι → ℤ)
    (B : LatticeLink (ι → ℤ) ι → ℝ) :
    chainPair ((gaugeChain a).mapDomain (linkTranslate x)) B =
      if a.2 then -B ⟨x - unitVec a.1, a.1⟩ else 0 := by
  obtain ⟨μ, b⟩ := a
  cases b
  · simp [gaugeChain]
  · have hneg : (-Finsupp.single (⟨-unitVec μ, μ⟩ : LatticeLink (ι → ℤ) ι) (1 : ℝ)).mapDomain
        (linkTranslate x) =
          -(Finsupp.single (⟨-unitVec μ, μ⟩ : LatticeLink (ι → ℤ) ι) (1 : ℝ)).mapDomain
            (linkTranslate x) := by
      rw [← zero_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_zero, zero_sub]
    simp only [gaugeChain, ↓reduceIte]
    rw [hneg, LinkFamily.chainPair_neg_left, chainPair_single_mapDomain_linkTranslate]
    simp [linkTranslate_eq_mk, sub_eq_add_neg, add_comm]

/-- The incoming adjoint at an abelian background is the negative of the link-monomial sum
with rows `gaugeRow` and chains `(τ_j - τ_k) gaugeChain`. -/
theorem backgroundDivergence_abelianField_apply (τ : n → ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    (Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)) (x : ι → ℤ) (j k : n) :
    (backgroundDivergence unitVec (abelianField τ B) Y x : Matrix n n ℂ) j k =
      -((∑ a, linkMono (gaugeShift a) ((τ j - τ k) • gaugeChain a) (gaugeRow a) B
        (sectorField Y j k)) x ()) := by
  have hc (a : ι × Bool) : chainPair (((τ j - τ k) • gaugeChain a).mapDomain (linkTranslate x)) B =
      (τ j - τ k) * (if a.2 then -B ⟨x - unitVec a.1, a.1⟩ else 0) := by
    rw [Finsupp.mapDomain_smul, chainPair_smul_left, chainPair_gaugeChain_mapDomain]
  simp only [backgroundDivergence_apply, Matrix.sum_apply, Matrix.sub_apply, abelianField,
    diagPhase_inv, unitaryConj_diagPhase_apply, Finset.sum_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, linkMono, hc, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [gaugeShift, gaugeRow, ↓reduceIte, Bool.false_eq_true, rowVec_mulVec, sub_zero,
    sectorField, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  push_cast
  ring_nf

/-- The gauge-fixing family of charge `q`, formed from the amplitudes of the negative adjoint.
The common sign cancels in its sesquilinear form. -/
noncomputable def gaugeFamily (q : ℝ) : LinkFamily ((ι × Bool) × (ι × Bool) × Unit) ι ι :=
  pairFamily gaugeShift (fun a ↦ q • gaugeChain a) gaugeRow (fun _ ↦ 1) (fun _ ↦ 0) fun _ _ ↦ 1

omit [Fintype ι] in
theorem isCovariant_gaugeFamily (q : ℝ) : (gaugeFamily (ι := ι) q).IsCovariant q := by
  refine isCovariant_pairFamily (fun a lam ↦ ?_) _ _ (fun _ _ ↦ by simp) _
  obtain ⟨μ, b⟩ := a
  rw [chainPair_smul_left]
  cases b
  · simp [gaugeChain, gaugeShift]
  · simp only [gaugeChain, gaugeShift, ↓reduceIte]
    rw [LinkFamily.chainPair_neg_left, chainPair, Finsupp.sum_single_index (by simp)]
    simp only [one_mul, linkGrad_apply, unitVec, neg_add_cancel]
    ring

/-- **The gauge-fixing form at an abelian background is a sum over the charged sectors of the
quadratic forms of the gauge-fixing families**, for a finitely supported `Y` and `S` containing
the support of the divergence. -/
theorem gaugeFixingForm_abelianField (τ : n → ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    {Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)} (hY : (Function.support Y).Finite)
    (S : Finset (ι → ℤ)) (hS : ∀ x ∉ S, backgroundDivergence unitVec (abelianField τ B) Y x = 0) :
    gaugeFixingForm unitVec (abelianField τ B) (reTrace n) S Y =
      ∑ j, ∑ k, (pairing (sectorField Y j k)
        ((gaugeFamily (τ j - τ k)).siteOp B (sectorField Y j k))).re := by
  set D : (ι → ℤ) → Matrix n n ℂ := backgroundDivergence unitVec (abelianField τ B) Y
  have hpair (j k : n) : pairing (sectorField Y j k)
      ((gaugeFamily (τ j - τ k)).siteOp B (sectorField Y j k)) =
        ∑ x ∈ S, star (D x j k) * D x j k := by
    have hc := finite_support_sectorField hY j k
    set w : ι × Bool → (ι → ℤ) → Unit → ℂ := fun a ↦
      linkMono (gaugeShift a) ((τ j - τ k) • gaugeChain a) (gaugeRow a) B (sectorField Y j k)
    have hw (a : ι × Bool) : (Function.support (w a)).Finite :=
      finite_support_linkMono hc _ _ _ _
    rw [gaugeFamily, pairing_siteOp_pairFamily _ _ _ _ _ _ _ hc]
    simp only [Fintype.sum_unique, one_mul, add_zero]
    have h1 : ∑ a, ∑ b, pairing (w b) (w a) = pairing (∑ b, w b) (∑ a, w a) := by
      rw [Finset.sum_comm, pairing_sum_left _ fun b _ ↦ hw b]
      exact Finset.sum_congr rfl fun b _ ↦ (pairing_sum (hw b) _ _).symm
    change ∑ a, ∑ b, pairing (w b) (w a) = _
    rw [h1, pairing, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [D, backgroundDivergence_abelianField_apply τ B, w, dotProduct,
        Finset.univ_unique, Finset.sum_singleton, Pi.star_apply, Finset.sum_apply,
        star_neg, neg_mul_neg]
    · intro x hx
      have h := backgroundDivergence_abelianField_apply τ B Y x j k
      have h0 : (backgroundDivergence unitVec (abelianField τ B) Y x : Matrix n n ℂ) = 0 :=
        hS x hx
      rw [h0] at h
      have hz := congrArg Neg.neg h
      simp only [Matrix.zero_apply, neg_zero, neg_neg] at hz
      simp only [w, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.star_apply,
        Finset.sum_apply, ← hz, mul_zero]
  have hsa (x : ι → ℤ) : IsSelfAdjoint (D x) :=
    isSelfAdjoint_backgroundDivergence (A := Matrix n n ℂ) unitVec (abelianField τ B) Y x
  rw [gaugeFixingForm, Finset.sum_congr rfl fun x _ ↦ reTrace_mul_self_of_isSelfAdjoint (hsa x)]
  simp only [hpair, re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

end Gauge

/-! ### The plaquette Hessian at an abelian background -/

section Plane

variable [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- The loop chain `δ_{(0,μ)} + δ_{(e_μ,ν)} - δ_{(e_ν,μ)} - δ_{(0,ν)}` of the boundary of the
plaquette at `0` in the plane `(μ, ν)`. -/
noncomputable def loopChain (μ ν : ι) : LatticeLink (ι → ℤ) ι →₀ ℝ :=
  Finsupp.single ⟨0, μ⟩ 1 + Finsupp.single ⟨unitVec μ, ν⟩ 1 - Finsupp.single ⟨unitVec ν, μ⟩ 1 -
    Finsupp.single ⟨0, ν⟩ 1

/-- The chains of the four amplitudes of a plaquette: the transports from the corner `0` to the
links `(0,μ)`, `(e_μ,ν)`, `(e_ν,μ)`, `(0,ν)` of the boundary. -/
noncomputable def planeChain (μ ν : ι) : Fin 4 → LatticeLink (ι → ℤ) ι →₀ ℝ :=
  ![0, Finsupp.single ⟨0, μ⟩ 1,
    Finsupp.single ⟨0, μ⟩ 1 + Finsupp.single ⟨unitVec μ, ν⟩ 1 - Finsupp.single ⟨unitVec ν, μ⟩ 1,
    loopChain μ ν]

/-- The rows `e_μ, e_ν, -e_μ, -e_ν` of the four amplitudes of a plaquette. -/
noncomputable def planeRow (μ ν : ι) : Fin 4 → Matrix Unit ι ℂ :=
  ![rowVec μ 1, rowVec ν 1, rowVec μ (-1), rowVec ν (-1)]

/-- The flux `B(x,μ) + B(x+e_μ,ν) - B(x+e_ν,μ) - B(x,ν)` of a plaquette. -/
def plaquetteFlux (B : LatticeLink (ι → ℤ) ι → ℝ) (p : LatticePlaquette (ι → ℤ) ι) : ℝ :=
  B ⟨p.site, p.dir1⟩ + B ⟨p.site + unitVec p.dir1, p.dir2⟩ - B ⟨p.site + unitVec p.dir2, p.dir1⟩ -
    B ⟨p.site, p.dir2⟩

omit [LinearOrder ι] [Fintype ι] [DecidableEq ι] in
theorem chainPair_single_one_mapDomain (x : ι → ℤ) (l : LatticeLink (ι → ℤ) ι)
    (B : LatticeLink (ι → ℤ) ι → ℝ) :
    chainPair ((Finsupp.single l (1 : ℝ)).mapDomain (linkTranslate x)) B = B ⟨l.site + x, l.dir⟩ :=
  chainPair_single_mapDomain_linkTranslate x l B

omit [LinearOrder ι] [Fintype ι] [DecidableEq ι] in
theorem chainPair_single_left (l : LatticeLink (ι → ℤ) ι) (t : ℝ)
    (B : LatticeLink (ι → ℤ) ι → ℝ) : chainPair (Finsupp.single l t) B = t * B l := by
  rw [chainPair, Finsupp.sum_single_index (by simp)]

omit [LinearOrder ι] [Fintype ι] in
theorem chainPair_loopChain (μ ν : ι) (x : ι → ℤ) (B : LatticeLink (ι → ℤ) ι → ℝ) :
    chainPair ((loopChain μ ν).mapDomain (linkTranslate x)) B =
      B ⟨x, μ⟩ + B ⟨x + unitVec μ, ν⟩ - B ⟨x + unitVec ν, μ⟩ - B ⟨x, ν⟩ := by
  simp only [loopChain, Finsupp.mapDomain_sub, Finsupp.mapDomain_add, chainPair_sub_left,
    chainPair_add_left, chainPair_single_one_mapDomain, zero_add, add_comm (unitVec _) x]

omit [LinearOrder ι] [Fintype ι] in
theorem chainPair_planeChain (μ ν : ι) (x : ι → ℤ) (B : LatticeLink (ι → ℤ) ι → ℝ) :
    (fun a ↦ chainPair ((planeChain μ ν a).mapDomain (linkTranslate x)) B) =
      ![0, B ⟨x, μ⟩, B ⟨x, μ⟩ + B ⟨x + unitVec μ, ν⟩ - B ⟨x + unitVec ν, μ⟩,
        B ⟨x, μ⟩ + B ⟨x + unitVec μ, ν⟩ - B ⟨x + unitVec ν, μ⟩ - B ⟨x, ν⟩] := by
  funext a
  fin_cases a <;> simp [planeChain, Finsupp.mapDomain_sub, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, chainPair_sub_left, chainPair_add_left, chainPair_single_left,
    chainPair_loopChain, linkTranslate_eq_mk, add_comm (unitVec _) x]

omit [Fintype ι] in
/-- **The plaquette holonomy at an abelian background** is `exp (i F_p t₀)`, `F_p` the flux. -/
theorem plaquetteHolonomy_abelianField (τ : n → ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    (p : LatticePlaquette (ι → ℤ) ι) :
    plaquetteHolonomy unitVec (abelianField τ B) p =
      diagPhase fun k ↦ plaquetteFlux B p * τ k := by
  rw [plaquetteHolonomy, squareHolonomy]
  simp only [abelianField, diagPhase_inv, diagPhase_mul]
  congr 1
  funext k
  simp only [Pi.add_apply, Pi.neg_apply, plaquetteFlux]
  ring

omit [LinearOrder ι] in
theorem linkMono_planeChain_apply (μ ν : ι) (q : ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    (c : (ι → ℤ) → ι → ℂ) (x : ι → ℤ) (a : Fin 4) :
    linkMono (plaquetteShift μ ν a) (q • planeChain μ ν a) (planeRow μ ν a) B c x () =
      exp (I * ((q * chainPair ((planeChain μ ν a).mapDomain (linkTranslate x)) B : ℝ) : ℂ)) *
        (planeRow μ ν a *ᵥ c (x - plaquetteShift μ ν a)) () := by
  simp only [linkMono, Finsupp.mapDomain_smul, chainPair_smul_left, Pi.smul_apply, smul_eq_mul]

/-- **The Hessian of a plaquette at an abelian background splits into charged sectors**:
`-re tr (f''_p(0) U_B(∂p)) = ∑_{j,k} sectorForm ρ_{jk} w^{jk}`,
`ρ_{jk} = (e^{iτ_j F_p} + e^{-iτ_k F_p})/2`, `w^{jk}_a` the link monomials of the amplitudes of
the plaquette at the field `B` with the chains `(τ_j - τ_k) planeChain`. -/
theorem neg_reTrace_plaquette_abelianField (τ : n → ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    (Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)) (p : LatticePlaquette (ι → ℤ) ι) :
    -reTrace n (List.expProdDeriv₂ (backgroundGenerators unitVec (abelianField τ B) Y p.site
        (squareWord p)) * ((plaquetteHolonomy unitVec (abelianField τ B) p : unitary _) :
          Matrix n n ℂ)) =
      ∑ j, ∑ k, sectorForm ((exp (I * ((τ j * plaquetteFlux B p : ℝ) : ℂ)) +
        exp (-(I * ((τ k * plaquetteFlux B p : ℝ) : ℂ)))) / 2)
          (fun a ↦ linkMono (plaquetteShift p.dir1 p.dir2 a)
            ((τ j - τ k) • planeChain p.dir1 p.dir2 a)
            (planeRow p.dir1 p.dir2 a) B (sectorField Y j k) p.site ()) := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  have hl₃ : x + unitVec μ + unitVec ν - unitVec μ = x + unitVec ν := by abel
  set W := abelianField τ B
  set X : Fin 4 → Matrix n n ℂ := ![(Y ⟨x, μ⟩ : Matrix n n ℂ),
    unitaryConj (W ⟨x, μ⟩) (Y ⟨x + unitVec μ, ν⟩ : Matrix n n ℂ),
    -unitaryConj (W ⟨x, μ⟩) (unitaryConj (W ⟨x + unitVec μ, ν⟩)
      (unitaryConj (W ⟨x + unitVec ν, μ⟩)⁻¹ (Y ⟨x + unitVec ν, μ⟩ : Matrix n n ℂ))),
    -unitaryConj (W ⟨x, μ⟩) (unitaryConj (W ⟨x + unitVec μ, ν⟩)
      (unitaryConj (W ⟨x + unitVec ν, μ⟩)⁻¹
        (unitaryConj (W ⟨x, ν⟩)⁻¹ (Y ⟨x, ν⟩ : Matrix n n ℂ))))] with hX
  have hsa (a : Fin 4) : (X a)ᴴ = X a := by
    refine conjTranspose_eq_of_isSelfAdjoint ?_
    have hY (l : LatticeLink (ι → ℤ) ι) : IsSelfAdjoint (Y l : Matrix n n ℂ) := (Y l).2
    fin_cases a <;> simp only [hX, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
    · exact hY _
    · exact isSelfAdjoint_unitaryConj _ (hY _)
    · exact (isSelfAdjoint_unitaryConj _ (isSelfAdjoint_unitaryConj _
        (isSelfAdjoint_unitaryConj _ (hY _)))).neg
    · exact (isSelfAdjoint_unitaryConj _ (isSelfAdjoint_unitaryConj _
        (isSelfAdjoint_unitaryConj _ (isSelfAdjoint_unitaryConj _ (hY _))))).neg
  have hgen : backgroundGenerators unitVec W Y x (squareWord ⟨x, μ, ν, hμν⟩) =
      [I • X 0, I • X 1, I • X 2, I • X 3] := by
    rw [squareWord, backgroundGenerators_squareWord]
    simp only [hl₃, add_sub_cancel_right, hX]
    rfl
  rw [hgen, plaquetteHolonomy_abelianField τ B, coe_diagPhase, neg_reTrace_expProdDeriv₂ X hsa,
    sum_sector_symm X hsa]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hρ : (exp (((plaquetteFlux B ⟨x, μ, ν, hμν⟩ * τ j : ℝ) : ℂ) * I) +
      conj (exp (((plaquetteFlux B ⟨x, μ, ν, hμν⟩ * τ k : ℝ) : ℂ) * I))) / 2 =
      (exp (I * ((τ j * plaquetteFlux B ⟨x, μ, ν, hμν⟩ : ℝ) : ℂ)) +
        exp (-(I * ((τ k * plaquetteFlux B ⟨x, μ, ν, hμν⟩ : ℝ) : ℂ)))) / 2 := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 3
    · ring_nf
    · ring_nf
  have hw : (fun a ↦ X a j k) = fun a ↦ linkMono (plaquetteShift μ ν a)
      ((τ j - τ k) • planeChain μ ν a) (planeRow μ ν a) B (sectorField Y j k) x () := by
    funext a
    have hcp : chainPair ((planeChain μ ν a).mapDomain (linkTranslate x)) B =
        ![0, B ⟨x, μ⟩, B ⟨x, μ⟩ + B ⟨x + unitVec μ, ν⟩ - B ⟨x + unitVec ν, μ⟩,
          B ⟨x, μ⟩ + B ⟨x + unitVec μ, ν⟩ - B ⟨x + unitVec ν, μ⟩ - B ⟨x, ν⟩] a :=
      congrFun (chainPair_planeChain μ ν x B) a
    rw [linkMono_planeChain_apply, hcp]
    fin_cases a <;> simp only [hX, planeRow, plaquetteShift, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.neg_apply, W, abelianField, diagPhase_inv, unitaryConj_diagPhase_apply,
      Pi.neg_apply, rowVec_mulVec, sub_zero, sub_neg_eq_add, sectorField]
    · simp
    · rw [mul_comm I, one_mul]
      congr 2
      push_cast
      ring
    · rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      push_cast
      ring_nf
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      push_cast
      ring_nf
  rw [hρ, hw]

/-- **The plane family** of charge `q` and mean charge `c` in the plane `(μ, ν)`: the sesquilinear
family of the amplitudes of the plaquettes of the plane, with the multiplier
`ρ = (e^{i(c + q/2)F} + e^{-i(c - q/2)F})/2` of the flux and the coefficients `pairCoeff`;
zero unless `μ < ν`. -/
noncomputable def planeFamily (q c : ℝ) (μ ν : ι) : LinkFamily (Fin 4 × Fin 4 × Bool) ι ι :=
  pairFamily (plaquetteShift μ ν) (fun a ↦ q • planeChain μ ν a) (planeRow μ ν)
    (fun _ ↦ if μ < ν then 1 / 2 else 0)
    (fun b ↦ (if b then c + q / 2 else -(c - q / 2)) • loopChain μ ν) fun a b ↦ pairCoeff a b

omit [LinearOrder ι] [Fintype ι] [DecidableEq ι] in
theorem linkMono_add_chain {m m' : Type*} [Fintype m'] (v : ι → ℤ)
    (γ ζ : LatticeLink (ι → ℤ) ι →₀ ℝ) (A : Matrix m m' ℂ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    (c : (ι → ℤ) → m' → ℂ) (x : ι → ℤ) :
    linkMono v (γ + ζ) A B c x =
      exp (I * (chainPair (ζ.mapDomain (linkTranslate x)) B : ℂ)) • linkMono v γ A B c x := by
  simp only [linkMono, Finsupp.mapDomain_add, chainPair_add_left, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The sum over the sites of the sector forms of the plaquettes of a plane is the quadratic
form of the plane family.** -/
theorem tsum_sectorForm_planeFamily (q c : ℝ) {μ ν : ι} (h : μ < ν)
    (B : LatticeLink (ι → ℤ) ι → ℝ) {cc : (ι → ℤ) → ι → ℂ}
    (hcc : (Function.support cc).Finite) :
    ∑' x, sectorForm ((exp (I * (((c + q / 2) * plaquetteFlux B ⟨x, μ, ν, h⟩ : ℝ) : ℂ)) +
        exp (-(I * (((c - q / 2) * plaquetteFlux B ⟨x, μ, ν, h⟩ : ℝ) : ℂ)))) / 2)
      (fun a ↦ linkMono (plaquetteShift μ ν a) (q • planeChain μ ν a) (planeRow μ ν a) B cc
        x ()) = (pairing cc ((planeFamily q c μ ν).siteOp B cc)).re := by
  classical
  set w : Fin 4 → (ι → ℤ) → Unit → ℂ := fun a ↦
    linkMono (plaquetteShift μ ν a) (q • planeChain μ ν a) (planeRow μ ν a) B cc
  have hw (a : Fin 4) : (Function.support (w a)).Finite := finite_support_linkMono hcc _ _ _ _
  set S : Finset (ι → ℤ) := Finset.univ.biUnion fun a ↦ (hw a).toFinset
  have hS (a : Fin 4) {x : ι → ℤ} (hx : x ∉ S) : w a x () = 0 := by
    by_contra h0
    refine hx (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, ?_⟩)
    rw [Set.Finite.mem_toFinset]
    intro h1
    exact h0 (by rw [h1]; rfl)
  set F : (ι → ℤ) → ℝ := fun x ↦ plaquetteFlux B ⟨x, μ, ν, h⟩
  have hF (x : ι → ℤ) : F x = chainPair ((loopChain μ ν).mapDomain (linkTranslate x)) B := by
    simp only [F, plaquetteFlux, chainPair_loopChain]
  -- the multiplier as a sum of two phases
  have hρ (x : ι → ℤ) : (exp (I * (((c + q / 2) * F x : ℝ) : ℂ)) +
      exp (-(I * (((c - q / 2) * F x : ℝ) : ℂ)))) / 2 = ∑ b : Bool,
        (if μ < ν then 1 / 2 else 0) * exp (I * (chainPair (((if b then c + q / 2
          else -(c - q / 2)) • loopChain μ ν).mapDomain (linkTranslate x)) B : ℂ)) := by
    simp only [h, ↓reduceIte, Fintype.sum_bool, Finsupp.mapDomain_smul, chainPair_smul_left,
      ← hF]
    push_cast
    ring_nf
  -- the left side as a finite sum
  have hL : ∑' x, sectorForm ((exp (I * (((c + q / 2) * F x : ℝ) : ℂ)) +
      exp (-(I * (((c - q / 2) * F x : ℝ) : ℂ)))) / 2) (fun a ↦ w a x ()) =
      ∑ x ∈ S, sectorForm ((exp (I * (((c + q / 2) * F x : ℝ) : ℂ)) +
        exp (-(I * (((c - q / 2) * F x : ℝ) : ℂ)))) / 2) (fun a ↦ w a x ()) := by
    refine tsum_eq_sum fun x hx ↦ ?_
    simp [sectorForm, hS _ hx]
  -- the pairings as finite sums
  have hP (a b : Fin 4) (j : Bool) : pairing (linkMono (plaquetteShift μ ν b)
      (q • planeChain μ ν b) (planeRow μ ν b) B cc) (linkMono (plaquetteShift μ ν a)
        (q • planeChain μ ν a + (if j then c + q / 2 else -(c - q / 2)) • loopChain μ ν)
          (planeRow μ ν a) B cc) = ∑ x ∈ S, conj (w b x ()) *
            (exp (I * (chainPair (((if j then c + q / 2 else -(c - q / 2)) •
              loopChain μ ν).mapDomain (linkTranslate x)) B : ℂ)) * w a x ()) := by
    rw [pairing, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [linkMono_add_chain]
      simp only [w, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.star_apply,
        Pi.smul_apply, smul_eq_mul]
      rfl
    · intro x hx
      have := hS b hx
      simp only [w] at this
      simp [dotProduct, this]
  set e : Bool → (ι → ℤ) → ℂ := fun j x ↦ exp (I * (chainPair (((if j then c + q / 2
    else -(c - q / 2)) • loopChain μ ν).mapDomain (linkTranslate x)) B : ℂ))
  set z : Bool → ℂ := fun _ ↦ if μ < ν then 1 / 2 else 0
  have key (x : ι → ℤ) : (exp (I * (((c + q / 2) * F x : ℝ) : ℂ)) +
      exp (-(I * (((c - q / 2) * F x : ℝ) : ℂ)))) / 2 *
        ∑ a, ∑ b, (pairCoeff a b : ℂ) * (w a x () * conj (w b x ())) =
      ∑ a, ∑ b, ∑ j, z j * (pairCoeff a b : ℂ) * (conj (w b x ()) * (e j x * w a x ())) := by
    rw [hρ x]
    simp only [Fintype.sum_bool, Fin.sum_univ_four, z, e]
    ring
  have hcomm (g : Fin 4 → Fin 4 → Bool → (ι → ℤ) → ℂ) :
      ∑ x ∈ S, ∑ a, ∑ b, ∑ j, g a b j x = ∑ a, ∑ b, ∑ j, ∑ x ∈ S, g a b j x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hL, planeFamily, pairing_siteOp_pairFamily _ _ _ _ _ _ _ hcc]
  simp_rw [hP]
  simp only [sectorForm, ← Complex.re_sum]
  congr 1
  rw [Finset.sum_congr rfl fun x _ ↦ key x, hcomm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]

theorem siteOp_planeFamily_of_not_lt (q c : ℝ) {μ ν : ι} (h : ¬μ < ν)
    (B : LatticeLink (ι → ℤ) ι → ℝ) (cc : (ι → ℤ) → ι → ℂ) :
    (planeFamily q c μ ν).siteOp B cc = 0 := by
  funext y
  simp [LinkFamily.siteOp, planeFamily, pairFamily, h]

/-- **The Hessian of the plaquette action at an abelian background is a sum over the charged
sectors and the planes of the quadratic forms of the plane families**, for a finitely supported
`Y` and `P` containing every plaquette with a link in the support of `Y`. -/
theorem backgroundHessian_abelianField (τ : n → ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    {Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)} (hY : (Function.support Y).Finite)
    (P : Finset (LatticePlaquette (ι → ℤ) ι))
    (hP : ∀ p ∉ P, Y ⟨p.site, p.dir1⟩ = 0 ∧ Y ⟨p.site + unitVec p.dir1, p.dir2⟩ = 0 ∧
      Y ⟨p.site + unitVec p.dir2, p.dir1⟩ = 0 ∧ Y ⟨p.site, p.dir2⟩ = 0) :
    backgroundHessian unitVec (abelianField τ B) (reTrace n) P Y =
      ∑ j, ∑ k, ∑ μ, ∑ ν, (pairing (sectorField Y j k)
        ((planeFamily (τ j - τ k) ((τ j + τ k) / 2) μ ν).siteOp B (sectorField Y j k))).re := by
  rw [backgroundHessian_eq]
  simp_rw [neg_reTrace_plaquette_abelianField τ B Y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc := finite_support_sectorField hY j k
  rw [sum_eq_sum_tsum_plane P _ fun p hp ↦ ?_]
  · refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    split_ifs with h
    · rw [← tsum_sectorForm_planeFamily _ _ h B hc]
      refine tsum_congr fun x ↦ ?_
      have e1 : τ j * plaquetteFlux B ⟨x, μ, ν, h⟩ =
          ((τ j + τ k) / 2 + (τ j - τ k) / 2) * plaquetteFlux B ⟨x, μ, ν, h⟩ := by ring
      have e2 : τ k * plaquetteFlux B ⟨x, μ, ν, h⟩ =
          ((τ j + τ k) / 2 - (τ j - τ k) / 2) * plaquetteFlux B ⟨x, μ, ν, h⟩ := by ring
      rw [e1, e2]
    · rw [siteOp_planeFamily_of_not_lt _ _ h, pairing]
      simp
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hP p hp
    have hw : (fun a ↦ linkMono (plaquetteShift p.dir1 p.dir2 a)
        ((τ j - τ k) • planeChain p.dir1 p.dir2 a) (planeRow p.dir1 p.dir2 a) B
          (sectorField Y j k) p.site ()) = 0 := by
      funext a
      fin_cases a <;> simp [linkMono, planeRow, plaquetteShift, rowVec_mulVec, sectorField, h₁,
        h₂, h₃, h₄]
    rw [hw]
    simp [sectorForm]

end Plane

/-! ### The Feynman-gauge family -/

section Feynman

variable [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Feynman-gauge family** of charge `q` and mean charge `c`: the plane families of the
ordered pairs of directions and the gauge-fixing family. -/
noncomputable def feynmanFamily (q c : ℝ) :
    LinkFamily ((ι × ι) × (Fin 4 × Fin 4 × Bool) ⊕ (ι × Bool) × (ι × Bool) × Unit) ι ι :=
  (LinkFamily.indexed fun p : ι × ι ↦ planeFamily q c p.1 p.2).add (gaugeFamily q)

omit [LinearOrder ι] [Fintype ι] in
theorem chainPair_linkGrad_single (l : LatticeLink (ι → ℤ) ι) (lam : (ι → ℤ) → ℝ) :
    chainPair (Finsupp.single l 1) (linkGrad lam) =
      lam (l.site + Pi.single l.dir 1) - lam l.site := by
  rw [chainPair_single_left, one_mul, linkGrad_apply]

omit [LinearOrder ι] [Fintype ι] in
theorem chainPair_loopChain_linkGrad (μ ν : ι) (lam : (ι → ℤ) → ℝ) :
    chainPair (loopChain μ ν) (linkGrad lam) = 0 := by
  simp only [loopChain, chainPair_sub_left, chainPair_add_left, chainPair_linkGrad_single,
    zero_add, unitVec]
  have h := congrArg lam (add_comm (Pi.single ν (1 : ℤ) : ι → ℤ) (Pi.single μ 1))
  linarith

omit [Fintype ι] in
theorem isCovariant_planeFamily (q c : ℝ) (μ ν : ι) : (planeFamily q c μ ν).IsCovariant q := by
  refine isCovariant_pairFamily (fun a lam ↦ ?_) _ _ (fun b lam ↦ ?_) _
  · rw [chainPair_smul_left]
    fin_cases a <;> simp only [planeChain, plaquetteShift, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val,
      chainPair_zero_left, neg_zero, sub_self, mul_zero, chainPair_sub_left, chainPair_add_left,
      chainPair_linkGrad_single, chainPair_loopChain_linkGrad, zero_add, neg_neg, unitVec]
    · rw [add_comm (Pi.single ν (1 : ℤ) : ι → ℤ) (Pi.single μ 1)]
      ring
  · rw [chainPair_smul_left, chainPair_loopChain_linkGrad, mul_zero]

omit [Fintype ι] in
theorem isCovariant_feynmanFamily (q c : ℝ) : (feynmanFamily (ι := ι) q c).IsCovariant q := by
  unfold feynmanFamily
  exact LinkFamily.IsCovariant.add
    (LinkFamily.IsCovariant.indexed fun p : ι × ι ↦ isCovariant_planeFamily q c p.1 p.2)
    (isCovariant_gaugeFamily q)

theorem pairing_siteOp_feynmanFamily (q c : ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    {cc : (ι → ℤ) → ι → ℂ} (hcc : (Function.support cc).Finite) :
    pairing cc ((feynmanFamily q c).siteOp B cc) =
      ∑ μ, ∑ ν, pairing cc ((planeFamily q c μ ν).siteOp B cc) +
        pairing cc ((gaugeFamily q).siteOp B cc) := by
  rw [feynmanFamily, LinkFamily.siteOp_add, LinkFamily.siteOp_indexed, pairing_add hcc,
    pairing_sum hcc, Fintype.sum_prod_type]

/-- **The Feynman-gauge form at an abelian background is a sum over the charged sectors of the
quadratic forms of the Hermitian Feynman-gauge families** at the field `B`, for a finitely
supported `Y`, `P` containing every plaquette with a link in the support of `Y` and `S`
containing the support of the divergence. -/
theorem feynmanForm_abelianField (τ : n → ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ)
    {Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)} (hY : (Function.support Y).Finite)
    (P : Finset (LatticePlaquette (ι → ℤ) ι))
    (hP : ∀ p ∉ P, Y ⟨p.site, p.dir1⟩ = 0 ∧ Y ⟨p.site + unitVec p.dir1, p.dir2⟩ = 0 ∧
      Y ⟨p.site + unitVec p.dir2, p.dir1⟩ = 0 ∧ Y ⟨p.site, p.dir2⟩ = 0)
    (S : Finset (ι → ℤ))
    (hS : ∀ x ∉ S, backgroundDivergence unitVec (abelianField τ B) Y x = 0) :
    feynmanForm unitVec (abelianField τ B) (reTrace n) P S Y =
      ∑ j, ∑ k, (pairing (sectorField Y j k)
        ((feynmanFamily (τ j - τ k) ((τ j + τ k) / 2)).herm.siteOp B (sectorField Y j k))).re := by
  rw [feynmanForm, backgroundHessian_abelianField τ B hY P hP,
    gaugeFixingForm_abelianField τ B hY S hS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc := finite_support_sectorField hY j k
  rw [LinkFamily.re_pairing_siteOp_herm _ _ hc, pairing_siteOp_feynmanFamily _ _ _ hc,
    Complex.add_re, Complex.re_sum]
  simp only [Complex.re_sum]

end Feynman

end LatticeGauge
