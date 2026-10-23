/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusLogDet
public import GibbsMeasure.Model.LatticeGauge.VacuumPolarization
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Decay
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The vacuum polarisation of a torus determinant

For a local family `F` on the torus `(ℤ/M)^ι`, constants `c`, `u` and the holomorphic functional
`torusLogDet F c u Z = log (u det (c + T_Z))` of the complex link fields `Z`
(`LinkFamily.torusLogDet`, `T_Z = LinkFamily.torusOp`):

* `LinkFamily.analyticAt_torusLogDet`: it is analytic at `0` when `u det (c + T_0)` lies in the
  slit plane.
* `LinkFamily.IsSelfAdjoint`: a relabelling of the monomials onto their adjoints
  (`LinkFamily.adjoint`); `LinkFamily.IsSelfAdjoint.conjTranspose_torusOpW`: **the weighted torus
  operators are then Hermitian** at real fields, for weights with `g (-γ) = conj (g γ)`. Instances:
  `LinkFamily.isSelfAdjoint_herm` (every Hermitian part) and `isSelfAdjoint_ghostFamily`.
* `LinkFamily.HasRealMatrices`: real monomial matrices; instances
  `hasRealMatrices_feynmanFamily_herm` and `hasRealMatrices_ghostFamily`.
* `LinkFamily.fderiv_torusLogDet_eq_zero`: **for a self-adjoint family with real matrices and real
  `c`, the first derivative vanishes at `0`**: `tr (A⁻¹ X₁)` pairs the symmetric `A⁻¹`,
  `A = c + T_0`, with the antisymmetric `X₁ = ∂_l T`.
* `LinkFamily.fderiv_fderiv_torusLogDet_single`: **the second derivative at `0` in the directions
  `δ_b`, `δ_{b'}` is the resolvent kernel** `torusResolventKernel F c b b'`.
* `IsBackgroundFieldChart.polarization_torusLogDet`: **the polarisation tensor of the torus
  determinant read through the background field** (`A = ℂ`, `τ = id`) is
  `∑_{l,l'} h₁(l) R(l, l') h₂(l')`, `h_i` the abelian background field of `δ_{c_i}`
  (`IsBackgroundFieldChart.fderiv_eq_abelianBackground`) and `R` the resolvent kernel;
  `IsBackgroundFieldChart.polarization_sector`: the same for the one-loop sector functional
  `Z ↦ -½ E_gl(Z) + E_gh(q Z)` of the Hermitian Feynman-gauge and Faddeev–Popov families, with
  the kernel `-½ R_gl + q² R_gh`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Matrix ComplexConjugate

/-- The transpose is the conjugate transpose of the entrywise conjugate. -/
theorem Matrix.transpose_eq_conjTranspose_map_star {p α : Type*} [InvolutiveStar α]
    (X : Matrix p p α) : Xᵀ = (X.map star)ᴴ := by
  ext i j
  simp

theorem Complex.conj_one_div_two : conj (1 / 2 : ℂ) = 1 / 2 := by
  rw [(by push_cast; ring : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ)), Complex.conj_ofReal]

/-- For real `P`, `star (e^{iP}) = e^{-iP}`. -/
theorem Complex.star_exp_I_mul {P : ℂ} (hP : conj P = P) :
    star (exp (I * P)) = exp (I * -P) := by
  change conj (exp (I * P)) = _
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, hP, neg_mul, mul_neg]

/-- `Finsupp.mapDomain` commutes with negation. -/
theorem Finsupp.mapDomain_neg {α β G : Type*} [AddCommGroup G] (f : α → β) (v : α →₀ G) :
    (-v).mapDomain f = -v.mapDomain f := by
  rw [← zero_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_zero, zero_sub]

/-- The derivative along the line `z ↦ z v` of a function differentiable at `0`. -/
theorem DifferentiableAt.hasDerivAt_comp_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} (hf : DifferentiableAt ℂ f 0) (v : E) :
    HasDerivAt (fun z : ℂ ↦ f (z • v)) (fderiv ℂ f 0 v) 0 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have h2 : HasFDerivAt f (fderiv ℂ f 0) ((fun z : ℂ ↦ z • v) 0) := by
    simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

/-- **The mixed second derivative along two lines** of a function analytic at `0`:
`∂_{z'} ∂_z f (z x + z' y) |_{0} = f″(0) y x`. -/
theorem AnalyticAt.hasDerivAt_deriv_comp_smul_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} (hf : AnalyticAt ℂ f 0) (x y : E) :
    HasDerivAt (fun z' : ℂ ↦ deriv (fun z : ℂ ↦ f (z • x + z' • y)) 0)
      (fderiv ℂ (fderiv ℂ f) 0 y x) 0 := by
  have hy : HasDerivAt (fun z' : ℂ ↦ z' • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  have ht : Tendsto (fun z' : ℂ ↦ z' • y) (𝓝 0) (𝓝 0) := by
    simpa using hy.continuousAt.tendsto
  have heq : (fun z' : ℂ ↦ deriv (fun z : ℂ ↦ f (z • x + z' • y)) 0) =ᶠ[𝓝 0]
      fun z' ↦ fderiv ℂ f (z' • y) x := by
    filter_upwards [ht.eventually hf.eventually_analyticAt] with z' hz'
    have h1 : HasDerivAt (fun z : ℂ ↦ z • x + z' • y) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const x).add_const (z' • y)
    have h2 : HasFDerivAt f (fderiv ℂ f (z' • y)) ((fun z : ℂ ↦ z • x + z' • y) 0) := by
      simpa using hz'.differentiableAt.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) 0) ((fun z' : ℂ ↦ z' • y) 0) := by
    simpa using hf.fderiv.differentiableAt.hasFDerivAt
  have hc := hd.comp_hasDerivAt 0 hy
  exact (ContinuousLinearMap.apply ℂ ℂ x).hasFDerivAt.comp_hasDerivAt 0 hc

/-- **A bilinear form on `Λ → ℂ` in coordinates**:
`Φ h h' = ∑_{l,l'} h(l) Φ(δ_l, δ_{l'}) h'(l')`. -/
theorem ContinuousLinearMap.apply_apply_eq_sum_single {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (Φ : (Λ → ℂ) →L[ℂ] (Λ → ℂ) →L[ℂ] ℂ) (h h' : Λ → ℂ) :
    Φ h h' = ∑ l, ∑ l', h l * Φ (Pi.single l 1) (Pi.single l' 1) * h' l' := by
  have e (g : Λ → ℂ) : g = ∑ l, g l • Pi.single l 1 := by
    conv_lhs => rw [← Finset.univ_sum_single g]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  conv_lhs => rw [e h, e h']
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
  ring

section Sector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `Z ↦ a f(Z) + g(q Z)` is analytic at `0` if `f` and `g` are. -/
theorem AnalyticAt.const_mul_add_comp_smul {f g : E → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (a q : ℂ) : AnalyticAt ℂ (fun Z ↦ a * f Z + g (q • Z)) 0 := by
  have hS : AnalyticAt ℂ (fun Z : E ↦ q • Z) 0 := analyticAt_const.smul analyticAt_id
  exact (analyticAt_const.mul hf).add (hg.comp_of_eq hS (smul_zero q))

/-- `Z ↦ a f(Z) + g(q Z)` is critical at `0` if `f` and `g` are. -/
theorem fderiv_const_mul_add_comp_smul_eq_zero {f g : E → ℂ} (hf : DifferentiableAt ℂ f 0)
    (hg : DifferentiableAt ℂ g 0) (hf' : fderiv ℂ f 0 = 0) (hg' : fderiv ℂ g 0 = 0) (a q : ℂ) :
    fderiv ℂ (fun Z ↦ a * f Z + g (q • Z)) 0 = 0 := by
  set S : E →L[ℂ] E := q • ContinuousLinearMap.id ℂ E
  have h1 : HasFDerivAt f (0 : E →L[ℂ] ℂ) 0 := hf' ▸ hf.hasFDerivAt
  have h2 : HasFDerivAt g (0 : E →L[ℂ] ℂ) (S 0) := by
    rw [map_zero]
    exact hg' ▸ hg.hasFDerivAt
  have h4 : HasFDerivAt (fun Z ↦ a * f Z + g (q • Z))
      (a • (0 : E →L[ℂ] ℂ) + (0 : E →L[ℂ] ℂ).comp S) 0 :=
    (h1.const_mul a).add (h2.comp 0 S.hasFDerivAt)
  rw [h4.fderiv]
  ext Z
  simp

/-- **The second derivative of `Z ↦ a f(Z) + g(q Z)`** at `0`:
`a f″(0) (u, v) + q² g″(0) (u, v)`. -/
theorem fderiv_fderiv_const_mul_add_comp_smul_apply [CompleteSpace E] {f g : E → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (a q : ℂ) (u v : E) :
    fderiv ℂ (fderiv ℂ (fun Z ↦ a * f Z + g (q • Z))) 0 u v =
      a * fderiv ℂ (fderiv ℂ f) 0 u v + q ^ 2 * fderiv ℂ (fderiv ℂ g) 0 u v := by
  set S : E →L[ℂ] E := q • ContinuousLinearMap.id ℂ E
  have hS0 : S 0 = 0 := map_zero S
  have hgS : AnalyticAt ℂ (g ∘ S) 0 := hg.comp_of_eq (S.analyticAt 0) hS0
  have hcomp : fderiv ℂ (fderiv ℂ (g ∘ S)) 0 u v = q ^ 2 * fderiv ℂ (fderiv ℂ g) 0 u v := by
    have h := fderiv_fderiv_comp_apply (f := g) (g := ⇑S) (by rw [hS0]; exact hg)
      (S.analyticAt 0) u v
    have h2 : fderiv ℂ (fderiv ℂ ⇑S) 0 = 0 := by
      have e : fderiv ℂ ⇑S = fun _ ↦ S := funext fun _ ↦ S.fderiv
      rw [e, fderiv_const_apply]
    rw [h, h2, S.fderiv, hS0]
    simp [S, pow_two, mul_assoc]
  have hfun : (fun Z ↦ a * f Z + g (q • Z)) = fun Z ↦ a * f Z + (g ∘ S) Z := by
    funext Z
    simp [S]
  have heq : fderiv ℂ (fun Z ↦ a * f Z + (g ∘ S) Z) =ᶠ[𝓝 0]
      fun Z ↦ a • fderiv ℂ f Z + fderiv ℂ (g ∘ S) Z := by
    filter_upwards [hf.eventually_analyticAt, hgS.eventually_analyticAt] with Z hfZ hgZ
    rw [fderiv_fun_add (hfZ.differentiableAt.const_mul a) hgZ.differentiableAt,
      fderiv_const_mul hfZ.differentiableAt a]
  have hd : DifferentiableAt ℂ (fun Z ↦ a • fderiv ℂ f Z) 0 :=
    hf.fderiv.differentiableAt.const_smul a
  rw [hfun, heq.fderiv_eq, fderiv_fun_add hd hgS.fderiv.differentiableAt,
    fderiv_fun_const_smul hf.fderiv.differentiableAt a]
  simp only [add_apply, smul_apply, smul_eq_mul, hcomp]

end Sector

namespace LatticeGauge

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

/-! ### Analyticity -/

/-- The pairing with a chain is analytic in the complex link field. -/
theorem analyticAt_torusPair (γ : LatticeLink (ι → ZMod M) ι →₀ ℝ)
    (Z₀ : LatticeLink (ι → ZMod M) ι → ℂ) : AnalyticAt ℂ (fun Z ↦ torusPair γ Z) Z₀ := by
  unfold torusPair
  refine Finset.analyticAt_fun_sum _ fun l _ ↦ analyticAt_const.mul ?_
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ ℂ)
    l).analyticAt Z₀

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

/-- **The torus determinant functional** `Z ↦ log (u det (c + T_Z))` of the complex link
fields of the torus. -/
noncomputable def torusLogDet (c u : ℂ) (Z : LatticeLink (ι → ZMod M) ι → ℂ) : ℂ :=
  Complex.log (u * (c • 1 + F.torusOp Z).det)

omit [Fintype n] in
/-- The entries of `c + T_Z` are analytic in `Z`. -/
theorem analyticAt_add_torusOp_apply (c : ℂ) (p p' : (ι → ZMod M) × n)
    (Z₀ : LatticeLink (ι → ZMod M) ι → ℂ) :
    AnalyticAt ℂ (fun Z ↦ (c • 1 + F.torusOp Z) p p') Z₀ := by
  simp only [Matrix.add_apply, torusOp_apply]
  refine analyticAt_const.add (Finset.analyticAt_fun_sum _ fun m _ ↦ ?_)
  split_ifs
  · exact ((analyticAt_const.mul (analyticAt_torusPair _ Z₀)).cexp').mul analyticAt_const
  · exact analyticAt_const

/-- The determinant of `c + T_Z` is analytic in `Z`. -/
theorem analyticAt_det_add_torusOp (c : ℂ) (Z₀ : LatticeLink (ι → ZMod M) ι → ℂ) :
    AnalyticAt ℂ (fun Z ↦ (c • 1 + F.torusOp Z).det) Z₀ := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ ↦ F.analyticAt_add_torusOp_apply c _ _ Z₀)

/-- **The torus determinant functional is analytic at `0`** when `u det (c + T_0)` lies in the
slit plane. -/
theorem analyticAt_torusLogDet {c u : ℂ}
    (h : u * (c • 1 + F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ)).det ∈ Complex.slitPlane) :
    AnalyticAt ℂ (F.torusLogDet (M := M) c u) 0 := by
  have hd : AnalyticAt ℂ (fun Z ↦ u * (c • 1 + F.torusOp Z).det)
      (0 : LatticeLink (ι → ZMod M) ι → ℂ) :=
    analyticAt_const.mul (F.analyticAt_det_add_torusOp c 0)
  exact hd.clog h

end LinkFamily

/-! ### Self-adjoint families -/

omit [Fintype ι] [DecidableEq ι] [NeZero M] in
theorem torusPush_neg (y : ι → ZMod M) (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) :
    torusPush M y (-γ) = -torusPush M y γ :=
  Finsupp.mapDomain_neg _ _

theorem torusPair_neg_left (γ : LatticeLink (ι → ZMod M) ι →₀ ℝ)
    (B : LatticeLink (ι → ZMod M) ι → ℂ) : torusPair (-γ) B = -torusPair γ B := by
  simp [torusPair, Finset.sum_neg_distrib]

/-- The pairing with a real field is real. -/
theorem conj_torusPair_ofReal (γ : LatticeLink (ι → ZMod M) ι →₀ ℝ)
    (B : LatticeLink (ι → ZMod M) ι → ℝ) :
    conj (torusPair γ fun l ↦ (B l : ℂ)) = torusPair γ fun l ↦ (B l : ℂ) := by
  simp [torusPair, map_sum]

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

/-- **A self-adjoint local family**: a relabelling `σ` of the monomials sending each monomial to
its adjoint `(-v_m, M_mᴴ, -γ_m(· - v_m))` (`LinkFamily.adjoint`). -/
def IsSelfAdjoint : Prop :=
  ∃ σ : K ≃ K, ∀ m, F.v (σ m) = -F.v m ∧ F.M (σ m) = (F.M m)ᴴ ∧
    F.γ (σ m) = -(F.γ m).mapDomain (linkTranslate (F.v m))

variable {F}

omit [Fintype n] [DecidableEq n] in
/-- **The weighted torus operators of a self-adjoint family are Hermitian** at real fields, for
weights `g` of the placed chains with `g (-γ) = conj (g γ)`. -/
theorem IsSelfAdjoint.conjTranspose_torusOpW (hF : F.IsSelfAdjoint)
    (g : (LatticeLink (ι → ZMod M) ι →₀ ℝ) → ℂ) (hg : ∀ γ, g (-γ) = conj (g γ))
    (B : LatticeLink (ι → ZMod M) ι → ℝ) :
    (F.torusOpW (fun y m ↦ g (torusPush M y (F.γ m))) (fun l ↦ (B l : ℂ)))ᴴ =
      F.torusOpW (fun y m ↦ g (torusPush M y (F.γ m))) (fun l ↦ (B l : ℂ)) := by
  obtain ⟨σ, hσ⟩ := hF
  ext p p'
  rw [Matrix.conjTranspose_apply]
  simp only [torusOpW, Matrix.of_apply]
  conv_rhs => rw [← σ.sum_comp]
  rw [star_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  obtain ⟨hv, hM, hγ⟩ := hσ m
  by_cases h : p.1 = p'.1 - torusProj M (F.v m)
  · have hp : p.1 + torusProj M (F.v m) = p'.1 := by rw [h, sub_add_cancel]
    have h' : p'.1 = p.1 - torusProj M (F.v (σ m)) := by
      rw [hv, torusProj_neg, sub_neg_eq_add, hp]
    rw [ite_eq_left h, ite_eq_left h', hγ, hM, torusPush_neg, torusPush_mapDomain_linkTranslate,
      hp, hg, torusPair_neg_left, Matrix.conjTranspose_apply, star_mul', star_mul',
      Complex.star_exp_I_mul (conj_torusPair_ofReal _ _), starRingEnd_apply]
  · have h' : ¬p'.1 = p.1 - torusProj M (F.v (σ m)) := by
      rw [hv, torusProj_neg, sub_neg_eq_add]
      exact fun h'' ↦ h (by rw [h'', add_sub_cancel_right])
    rw [ite_eq_right h, ite_eq_right h', star_zero]

omit [Fintype n] [DecidableEq n] in
/-- The weighted torus operators of a self-adjoint family at `B = 0` are Hermitian. -/
theorem IsSelfAdjoint.conjTranspose_torusOpW_zero (hF : F.IsSelfAdjoint)
    (g : (LatticeLink (ι → ZMod M) ι →₀ ℝ) → ℂ) (hg : ∀ γ, g (-γ) = conj (g γ)) :
    (F.torusOpW (fun y m ↦ g (torusPush M y (F.γ m))) 0)ᴴ =
      F.torusOpW (fun y m ↦ g (torusPush M y (F.γ m))) 0 := by
  have h := hF.conjTranspose_torusOpW g hg 0
  have e0 : (fun l ↦ (((0 : LatticeLink (ι → ZMod M) ι → ℝ) l : ℝ) : ℂ)) = 0 := by
    funext l
    simp
  rwa [e0] at h

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem neg_mapDomain_neg_mapDomain_linkTranslate (γ : LatticeLink (ι → ℤ) ι →₀ ℝ)
    (v : ι → ℤ) : -(-γ.mapDomain (linkTranslate v)).mapDomain (linkTranslate (-v)) = γ := by
  have h0 : ⇑(linkTranslate (0 : ι → ℤ)) = id := funext linkTranslate_zero
  rw [Finsupp.mapDomain_neg, neg_neg, mapDomain_linkTranslate_mapDomain_linkTranslate,
    add_neg_cancel, h0, Finsupp.mapDomain_id]

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
/-- **The Hermitian part of a family is self-adjoint.** -/
theorem isSelfAdjoint_herm (F : LinkFamily K ι n) : F.herm.IsSelfAdjoint := by
  refine ⟨Equiv.sumComm K K, ?_⟩
  rintro (m | m)
  · refine ⟨rfl, ?_, rfl⟩
    simp [herm, add, smul, adjoint, Matrix.conjTranspose_smul]
  · refine ⟨(neg_neg _).symm, ?_, ?_⟩
    · simp [herm, add, smul, adjoint, Matrix.conjTranspose_smul]
    · simp only [herm, add, smul, adjoint, Equiv.sumComm_apply, Sum.swap_inr, Sum.elim_inl,
        Sum.elim_inr]
      exact (neg_mapDomain_neg_mapDomain_linkTranslate _ _).symm

end LinkFamily

/-- **The Faddeev–Popov family is self-adjoint**: `(μ, a, b) ↦ (μ, b, a)`. -/
theorem isSelfAdjoint_ghostFamily : (ghostFamily ι).IsSelfAdjoint := by
  refine ⟨Equiv.prodCongr (Equiv.refl ι) (Equiv.prodComm Bool Bool), ?_⟩
  rintro ⟨μ, a, b⟩
  simp only [ghostFamily, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.prodComm_apply,
    Prod.map_apply, id_eq, Prod.swap_prod_mk]
  refine ⟨(neg_sub _ _).symm, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [mapDomain_linkTranslate_mapDomain_linkTranslate, ← Finsupp.mapDomain_neg, neg_sub,
      add_sub_cancel]

/-! ### Families with real matrices -/

namespace LinkFamily

variable {K K' n : Type*} [Fintype K] [Fintype n] [DecidableEq n]

/-- **A family with real matrices**: every entry of every `M_m` is real. -/
def HasRealMatrices (F : LinkFamily K ι n) : Prop :=
  ∀ m i j, (starRingEnd ℂ) (F.M m i j) = F.M m i j

variable {F : LinkFamily K ι n} {G : LinkFamily K' ι n}

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem HasRealMatrices.add (hF : F.HasRealMatrices) (hG : G.HasRealMatrices) :
    (F.add G).HasRealMatrices := by
  rintro (m | m) i j
  · exact hF m i j
  · exact hG m i j

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem HasRealMatrices.smul (hF : F.HasRealMatrices) {z : ℂ} (hz : conj z = z) :
    (F.smul z).HasRealMatrices := fun m i j ↦ by
  change conj ((z • F.M m) i j) = (z • F.M m) i j
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, hz, hF m i j]

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem HasRealMatrices.adjoint (hF : F.HasRealMatrices) : F.adjoint.HasRealMatrices :=
  fun m i j ↦ by
    simp only [LinkFamily.adjoint, Matrix.conjTranspose_apply, starRingEnd_apply, star_star]
    exact (hF m j i).symm

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
/-- **The Hermitian part of a family with real matrices has real matrices.** -/
theorem HasRealMatrices.herm (hF : F.HasRealMatrices) : F.herm.HasRealMatrices :=
  (hF.smul Complex.conj_one_div_two).add (hF.adjoint.smul Complex.conj_one_div_two)

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem HasRealMatrices.indexed {I : Type*} {F : I → LinkFamily K ι n}
    (hF : ∀ i, (F i).HasRealMatrices) : (LinkFamily.indexed F).HasRealMatrices :=
  fun p i j ↦ hF p.1 p.2 i j

end LinkFamily

section RealFamilies

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- **A sesquilinear family of real data has real matrices.** -/
theorem hasRealMatrices_pairFamily {α β : Type*} (v : α → ι → ℤ)
    (γ : α → LatticeLink (ι → ℤ) ι →₀ ℝ) {A : α → Matrix Unit n ℂ} {z : β → ℂ}
    (ζ : β → LatticeLink (ι → ℤ) ι →₀ ℝ) {C : α → α → ℂ} (hA : ∀ a i j, conj (A a i j) = A a i j)
    (hz : ∀ j, conj (z j) = z j) (hC : ∀ a b, conj (C a b) = C a b) :
    (pairFamily v γ A z ζ C).HasRealMatrices := by
  rintro ⟨a, b, j⟩ i i'
  have hA' : ∀ a i j, star (A a i j) = A a i j := hA
  simp only [pairFamily, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, map_mul, map_sum, hz, hC, starRingEnd_apply, hA']

omit [Fintype ι] in
theorem conj_rowVec_apply (μ : ι) {α : ℂ} (hα : conj α = α) (i : Unit) (j : ι) :
    conj (rowVec μ α i j) = rowVec μ α i j := by
  simp only [rowVec]
  split_ifs
  · exact hα
  · exact map_zero _

omit [Fintype ι] in
theorem hasRealMatrices_gaugeFamily (q : ℝ) : (gaugeFamily (ι := ι) q).HasRealMatrices :=
  hasRealMatrices_pairFamily _ _ _ (fun a i j ↦ conj_rowVec_apply _ (by
    split_ifs <;> simp) i j) (fun _ ↦ map_one _) (fun _ _ ↦ map_one _)

variable [LinearOrder ι]

omit [Fintype ι] in
theorem hasRealMatrices_planeFamily (q c : ℝ) (μ ν : ι) :
    (planeFamily q c μ ν).HasRealMatrices := by
  refine hasRealMatrices_pairFamily _ _ _ (fun a i j ↦ ?_) (fun _ ↦ ?_) (fun _ _ ↦ ?_)
  · fin_cases a <;> exact conj_rowVec_apply _ (by simp) i j
  · split_ifs
    · exact Complex.conj_one_div_two
    · exact map_zero _
  · exact Complex.conj_ofReal _

omit [Fintype ι] in
/-- **The Hermitian Feynman-gauge family has real matrices.** -/
theorem hasRealMatrices_feynmanFamily_herm (q c : ℝ) :
    (feynmanFamily (ι := ι) q c).herm.HasRealMatrices :=
  LinkFamily.HasRealMatrices.herm (LinkFamily.HasRealMatrices.add
    (LinkFamily.HasRealMatrices.indexed fun p ↦ hasRealMatrices_planeFamily q c p.1 p.2)
    (hasRealMatrices_gaugeFamily q))

end RealFamilies

/-- **The Faddeev–Popov family has real matrices.** -/
theorem hasRealMatrices_ghostFamily : (ghostFamily ι).HasRealMatrices := by
  rintro ⟨μ, a, b⟩ i j
  cases a <;> cases b <;> simp [ghostFamily, ghostRow, Matrix.mul_apply]

/-! ### The first derivative vanishes -/

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] {F : LinkFamily K ι n}

omit [Fintype n] [DecidableEq n] in
theorem torusOpW_neg (F : LinkFamily K ι n) (f : (ι → ZMod M) → K → ℂ)
    (B : LatticeLink (ι → ZMod M) ι → ℂ) :
    F.torusOpW (fun y m ↦ -f y m) B = -F.torusOpW f B := by
  ext p p'
  simp only [torusOpW, Matrix.of_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> ring

omit [Fintype n] [DecidableEq n] in
/-- For a family with real matrices, the entrywise conjugate of a weighted torus operator at
`B = 0` is the operator with the conjugate weights. -/
theorem HasRealMatrices.map_star_torusOpW_zero (hF : F.HasRealMatrices)
    (f : (ι → ZMod M) → K → ℂ) :
    (F.torusOpW f 0).map star = F.torusOpW (fun y m ↦ star (f y m)) 0 := by
  ext p p'
  simp only [Matrix.map_apply, torusOpW, Matrix.of_apply, torusPair_zero_right, mul_zero,
    Complex.exp_zero, mul_one, star_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs
  · rw [star_mul', ← starRingEnd_apply (F.M m p.2 p'.2), hF m p.2 p'.2]
  · exact star_zero _

/-- **The first derivative of the torus determinant functional vanishes** at `0` for a
self-adjoint family with real matrices and a real constant `c`: the trace `tr (A⁻¹ X₁)`,
`A = c + T_0`, is that of a symmetric matrix against an antisymmetric one. -/
theorem fderiv_torusLogDet_eq_zero (hF : F.IsSelfAdjoint) (hR : F.HasRealMatrices) {c : ℝ}
    {u : ℂ} (h : u * ((c : ℂ) • 1 + F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ)).det ∈
      Complex.slitPlane) :
    fderiv ℂ (F.torusLogDet (M := M) (c : ℂ) u) 0 = 0 := by
  set A := (c : ℂ) • (1 : Matrix ((ι → ZMod M) × n) ((ι → ZMod M) × n) ℂ) +
    F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ) with hA
  have hT0H : (F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ))ᴴ = F.torusOp 0 := by
    rw [torusOp_eq_torusOpW]
    exact hF.conjTranspose_torusOpW_zero (fun _ ↦ 1) fun _ ↦ (map_one _).symm
  have hT0R : (F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ)).map star = F.torusOp 0 := by
    rw [torusOp_eq_torusOpW, hR.map_star_torusOpW_zero]
    simp only [star_one]
  have hT0T : (F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ))ᵀ = F.torusOp 0 := by
    rw [Matrix.transpose_eq_conjTranspose_map_star, hT0R, hT0H]
  have hAT : Aᵀ = A := by
    rw [hA, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hT0T]
  have hAinvT : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAT]
  have hdir (l : LatticeLink (ι → ZMod M) ι) :
      fderiv ℂ (F.torusLogDet (c : ℂ) u) 0 (Pi.single l 1) = 0 := by
    set X₁ := F.torusOpW (fun y m ↦ I * torusPush M y (F.γ m) l) 0 with hX₁
    have hX₁H : X₁ᴴ = X₁ := hF.conjTranspose_torusOpW_zero (fun γ ↦ I * (γ l : ℂ))
      fun γ ↦ by simp
    have hs (r : ℝ) : star (I * (r : ℂ)) = -(I * r) := by
      change conj (I * (r : ℂ)) = _
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    have hX₁R : X₁.map star = -X₁ := by
      rw [hX₁, hR.map_star_torusOpW_zero]
      simp only [hs]
      exact F.torusOpW_neg _ 0
    have hX₁T : X₁ᵀ = -X₁ := by
      rw [Matrix.transpose_eq_conjTranspose_map_star, hX₁R, Matrix.conjTranspose_neg, hX₁H]
    obtain ⟨h1, -, -⟩ := F.torusOp_derivs l l
    have hz : u * ((c : ℂ) • 1 + F.torusOp (Pi.single l (0 : ℂ) + Pi.single l 0)).det ∈
        Complex.slitPlane := by
      rwa [single_add_single_zero]
    have hd := ((h1 0).matrix_const_add ((c : ℂ) • 1)).log_mul_matrix_det hz
    rw [single_add_single_zero] at hd
    have e : (fun z : ℂ ↦ F.torusLogDet (c : ℂ) u (z • Pi.single l 1)) =
        fun w : ℂ ↦ Complex.log (u * ((c : ℂ) • 1 +
          F.torusOp (Pi.single l w + Pi.single l (0 : ℂ))).det) := by
      funext z
      rw [torusLogDet, Pi.single_zero, add_zero, ← Pi.single_smul', smul_eq_mul, mul_one]
    rw [← e] at hd
    have hd' := (F.analyticAt_torusLogDet h).differentiableAt.hasDerivAt_comp_smul
      (Pi.single l (1 : ℂ))
    rw [hd'.unique hd]
    have ht := Matrix.trace_transpose (A⁻¹ * X₁)
    rw [Matrix.transpose_mul, hX₁T, hAinvT, Matrix.neg_mul, Matrix.trace_neg,
      Matrix.trace_mul_comm X₁] at ht
    linear_combination (-1 / 2 : ℂ) * ht
  ext v
  rw [zero_apply, ← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have e1 : (Pi.single l (v l) : LatticeLink (ι → ZMod M) ι → ℂ) = v l • Pi.single l 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [e1, map_smul, hdir, smul_zero]

end LinkFamily

/-! ### The second derivative is the resolvent kernel -/

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

/-- **The Hessian of the torus determinant functional is the resolvent kernel**:
`(torusLogDet F c u)″(0) (δ_b, δ_{b'}) = torusResolventKernel F c b b'`, whenever
`u det (c + T_0)` lies in the slit plane. -/
theorem fderiv_fderiv_torusLogDet_single {c u : ℂ}
    (h : u * (c • 1 + F.torusOp (0 : LatticeLink (ι → ZMod M) ι → ℂ)).det ∈ Complex.slitPlane)
    (b b' : LatticeLink (ι → ZMod M) ι) :
    fderiv ℂ (fderiv ℂ (F.torusLogDet c u)) 0 (Pi.single b 1) (Pi.single b' 1) =
      F.torusResolventKernel c b b' := by
  have hE := F.analyticAt_torusLogDet h
  obtain ⟨h1, h2, h3⟩ := F.torusOp_derivs b b'
  set X : ℂ → ℂ → Matrix ((ι → ZMod M) × n) ((ι → ZMod M) × n) ℂ :=
    fun z z' ↦ F.torusOp (Pi.single b z + Pi.single b' z')
  have hX0 : X 0 0 = F.torusOp 0 := by simp [X]
  have hud : u * (c • 1 + X 0 0).det ∈ Complex.slitPlane := by rwa [hX0]
  have hH := hasDerivAt_deriv_log_det (X := X) h1 h2 h3 hud
  have hG := hE.hasDerivAt_deriv_comp_smul_add_smul (Pi.single b 1) (Pi.single b' 1)
  have e : (fun z' : ℂ ↦ deriv (fun z : ℂ ↦
      F.torusLogDet c u (z • Pi.single b 1 + z' • Pi.single b' 1)) 0) =
      fun z' ↦ deriv (fun z ↦ Complex.log (u * (c • 1 + X z z').det)) 0 := by
    funext z'
    congr 1
    funext z
    rw [torusLogDet, ← Pi.single_smul', ← Pi.single_smul', smul_eq_mul, smul_eq_mul, mul_one,
      mul_one]
  rw [e] at hG
  rw [fderiv_fderiv_apply_comm_of_analyticAt hE, hG.unique hH, hX0, single_add_single_zero,
    torusResolventKernel]

end LinkFamily

end Torus

/-! ### The polarisation tensor through the background field -/

section Chart

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
  {ψ : (LatticeLink (ι → ZMod N) ι → ℂ) →
    axialFields ℂ L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → ℂ)}

namespace IsBackgroundFieldChart

/-- **The polarisation tensor of a critical functional through the abelian background field**:
for `A = ℂ`, `τ = id` and a functional `E` of the fine field, analytic at `0` with `E′(0) = 0`,
`Π(c₁, 1; c₂, 1) = ∑_{l,l'} h₁(l) E″(0)(δ_l, δ_{l'}) h₂(l')`, `h_i` the abelian background field
of `δ_{c_i}` (`abelianBackground`). -/
theorem polarization_eq_sum_of_fderiv_eq_zero
    (hψ : IsBackgroundFieldChart ℂ L N o (ContinuousLinearMap.id ℂ ℂ) ψ) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {E : (LatticeLink (ι → ZMod (L * N)) ι → ℂ) → ℂ}
    (hE : AnalyticAt ℂ E 0) (hE' : fderiv ℂ E 0 = 0) (c₁ c₂ : LatticeLink (ι → ZMod N) ι) :
    polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → ℂ)) c₁ 1 c₂ 1 =
      ∑ l, ∑ l', abelianBackground L N o (Pi.single c₁ (1 : ℂ)) l *
        fderiv ℂ (fderiv ℂ E) 0 (Pi.single l 1) (Pi.single l' 1) *
          abelianBackground L N o (Pi.single c₂ (1 : ℂ)) l' := by
  have hτ : ∀ a b : ℂ, ContinuousLinearMap.id ℂ ℂ (a * b) = ContinuousLinearMap.id ℂ ℂ (b * a) :=
    fun a b ↦ by rw [mul_comm]
  have hpos : ∀ a : ℂ, 0 ≤ ContinuousLinearMap.id ℂ ℂ (a * star a) := fun a ↦ by
    rw [ContinuousLinearMap.id_apply, ← starRingEnd_apply, Complex.mul_conj]
    exact Complex.zero_le_real.2 (Complex.normSq_nonneg a)
  have hfaith : ∀ a : ℂ, ContinuousLinearMap.id ℂ ℂ (a * star a) = 0 → a = 0 := fun a ha ↦ by
    rw [ContinuousLinearMap.id_apply] at ha
    rcases mul_eq_zero.1 ha with h | h
    · exact h
    · exact star_eq_zero.1 h
  rw [hψ.polarization_eq_add hE, hE', zero_apply, add_zero,
    hψ.fderiv_eq_abelianBackground ho ho' hτ hpos hfaith,
    hψ.fderiv_eq_abelianBackground ho ho' hτ hpos hfaith]
  exact ContinuousLinearMap.apply_apply_eq_sum_single _ _ _

/-- **The polarisation tensor of a torus determinant through the background field**: for a
self-adjoint family with real matrices on the fine torus `(ℤ/LN)^ι`, a real constant `c` and `u`
with `u det (c + T_0)` in the slit plane,
`Π(c₁, 1; c₂, 1) = ∑_{l,l'} h₁(l) R(l, l') h₂(l')`, `R = torusResolventKernel F c` the resolvent
form of the Hessian and `h_i` the abelian background field of `δ_{c_i}`. -/
theorem polarization_torusLogDet
    (hψ : IsBackgroundFieldChart ℂ L N o (ContinuousLinearMap.id ℂ ℂ) ψ) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]
    {F : LinkFamily K ι n} (hF : F.IsSelfAdjoint) (hR : F.HasRealMatrices) {c : ℝ} {u : ℂ}
    (h : u * ((c : ℂ) • 1 + F.torusOp (0 : LatticeLink (ι → ZMod (L * N)) ι → ℂ)).det ∈
      Complex.slitPlane) (c₁ c₂ : LatticeLink (ι → ZMod N) ι) :
    polarization (fun b ↦ F.torusLogDet (c : ℂ) u
        ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → ℂ)) c₁ 1 c₂ 1 =
      ∑ l, ∑ l', abelianBackground L N o (Pi.single c₁ (1 : ℂ)) l *
        F.torusResolventKernel (c : ℂ) l l' *
          abelianBackground L N o (Pi.single c₂ (1 : ℂ)) l' := by
  rw [hψ.polarization_eq_sum_of_fderiv_eq_zero ho ho' (F.analyticAt_torusLogDet h)
    (LinkFamily.fderiv_torusLogDet_eq_zero hF hR h)]
  simp only [F.fderiv_fderiv_torusLogDet_single h]

/-- **The polarisation tensor of the one-loop sector functional through the background field**:
for `Z ↦ -½ E_gl(Z) + E_gh(q Z)`, `E_gl` the torus determinant functional of the Hermitian
Feynman-gauge family of charge `q` and mean charge `c'` and `E_gh` that of the Faddeev–Popov
family, `Π(c₁, 1; c₂, 1) = ∑_{l,l'} h₁(l) (-½ R_gl(l, l') + q² R_gh(l, l')) h₂(l')`. -/
theorem polarization_sector
    (hψ : IsBackgroundFieldChart ℂ L N o (ContinuousLinearMap.id ℂ ℂ) ψ) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (q c' : ℝ) {a₁ a₂ : ℝ} {u₁ u₂ : ℂ}
    (h₁ : u₁ * ((a₁ : ℂ) • 1 + (feynmanFamily q c').herm.torusOp
      (0 : LatticeLink (ι → ZMod (L * N)) ι → ℂ)).det ∈ Complex.slitPlane)
    (h₂ : u₂ * ((a₂ : ℂ) • 1 + (ghostFamily ι).torusOp
      (0 : LatticeLink (ι → ZMod (L * N)) ι → ℂ)).det ∈ Complex.slitPlane)
    (c₁ c₂ : LatticeLink (ι → ZMod N) ι) :
    polarization (fun b ↦ -(1 / 2) * (feynmanFamily q c').herm.torusLogDet (a₁ : ℂ) u₁
        ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → ℂ) +
      (ghostFamily ι).torusLogDet (a₂ : ℂ) u₂
        ((q : ℂ) • ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → ℂ))) c₁ 1 c₂ 1 =
      ∑ l, ∑ l', abelianBackground L N o (Pi.single c₁ (1 : ℂ)) l *
        (-(1 / 2) * (feynmanFamily q c').herm.torusResolventKernel (a₁ : ℂ) l l' +
          (q : ℂ) ^ 2 * (ghostFamily ι).torusResolventKernel (a₂ : ℂ) l l') *
        abelianBackground L N o (Pi.single c₂ (1 : ℂ)) l' := by
  have hgl := (feynmanFamily q c').herm.analyticAt_torusLogDet h₁
  have hgh := (ghostFamily ι).analyticAt_torusLogDet h₂
  have hE := hgl.const_mul_add_comp_smul hgh (-(1 / 2)) (q : ℂ)
  have hE' := fderiv_const_mul_add_comp_smul_eq_zero hgl.differentiableAt hgh.differentiableAt
    (LinkFamily.fderiv_torusLogDet_eq_zero (LinkFamily.isSelfAdjoint_herm _)
      (hasRealMatrices_feynmanFamily_herm q c') h₁)
    (LinkFamily.fderiv_torusLogDet_eq_zero isSelfAdjoint_ghostFamily hasRealMatrices_ghostFamily
      h₂) (-(1 / 2)) (q : ℂ)
  refine (hψ.polarization_eq_sum_of_fderiv_eq_zero ho ho' hE hE' c₁ c₂).trans ?_
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [fderiv_fderiv_const_mul_add_comp_smul_apply hgl hgh,
    LinkFamily.fderiv_fderiv_torusLogDet_single _ h₁,
    LinkFamily.fderiv_fderiv_torusLogDet_single _ h₂]

end IsBackgroundFieldChart

end Chart

end LatticeGauge
