/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerGradientVectorised
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionVariationStar

/-!
# The chart of the flat critical statement: the real derivative over every complex direction

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), the extract `balaban1985-3/sections` (not a scan),
F.md:145–149, (165). The `A₁` term of the carrier's form of (165)–(167)
(`exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour`, `LargeField.FlatCriticalColour`)
reads the action through a chart `Ψ` of the vectors on `BondOn univ (n × n)` (the matrix entries as
colours) and needs the REAL derivative of `c S ∘ Ψ` over every complex direction `δ`, of the form
`δ ↦ Re (star δ ⬝ᵥ (Δ₁ A + f))`. The derivative of the functional `V` of the step is complex-linear
and represented in the trace pairing by a field `f` of matrices (`ℓ δ = ∑_b tr (δ(b) f(b))`). This
file supplies the chart and the passage:

* `re_trace_hermitianPart_mul_eq`: for Hermitian `f`,
  `Re tr (½ (X + X⋆) f) = Re ∑ conj (X a c) f a c`;
* `re_star_dotProduct_vec_eq_re_trace_hermitianPart`: hence, for a Hermitian-valued `f` and every
  complex direction `δ`, `Re (star δ ⬝ᵥ n f) = Re (n ∑_b tr (½ (X_b + X_b⋆) f_b))`, `X_b` the matrix
  of the entries of `δ` on the link `b`;
* `exists_hermitianPartCLM`: the chart `χ`, the Hermitian part of the matrix of the entries, as a
  continuous real-linear map into the layered space (`layerCurlScaling`);
  `star_toFun_hermitianPartCLM`, `hermitianPartCLM_vec_eq`: its values are Hermitian, and it maps
  the vector of the entries of a Hermitian field back to that field;
* `exists_hasFDerivAt_re_card_mul_comp_hermitianPart`: a complex derivative represented by a
  Hermitian `f` gives the real derivative of `Re (n F ∘ χ)` over every complex direction, equal to
  `δ ↦ Re (star δ ⬝ᵥ n f)`;
* `exists_hasFDerivAt_re_comp_hermitianPart_towerFlatLinearizingMap`: at the (0.4) chart (the
  real layered chart of `TowerLayeredChart`), uniformly in the volume, the depth and the domains,
  at every point of the ball the derivative of `Re (n V ∘ χ)` has that form with a Hermitian `f`.

WEAKER THAN THE CONSUMER'S HYPOTHESES, said first: the chart reads the functional `V` (the action
minus the quadratic part `½ ∑ n⁻¹ tr (curl A′)²`); the quadratic part with its `Δ₁ A` term and the
identity of `c S ∘ Ψ` with the action of the configurations (CMP 102b (157), F.md:87–91) are not
here; the chart `Ψ` into the configurations with `Ψ A = U` is not built; the corollary is at the
(0.4) chart, not at a step with the bundle (the bundle has no reality field, StepChartLayeredChart).
-/

@[expose] public section

open Finset Matrix Metric

namespace LatticeGauge

section Algebra

/-- **The real part of the trace pairing with a Hermitian matrix sees only the Hermitian part**:
for `f` Hermitian, `Re tr (½ (X + X⋆) f) = Re ∑_{a,c} conj (X a c) f a c`. At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem re_trace_hermitianPart_mul_eq {n : Type*} [Fintype n] (X f : Matrix n n ℂ)
    (hf : f.IsHermitian) :
    (((2 : ℂ)⁻¹ • (X + star X)) * f).trace.re = (∑ a, ∑ c, star (X a c) * f a c).re := by
  have hhalf (z : ℂ) : ((2 : ℂ)⁻¹ * z).re = z.re / 2 := by
    rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    ring
  have e1 (a c : n) : (X a c * f c a).re = (star (X a c) * f a c).re := by
    rw [← hf.apply c a]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have e2 : ∑ a, ∑ c, (star (X c a) * f c a).re = ∑ a, ∑ c, (star (X a c) * f a c).re :=
    Finset.sum_comm
  have e3 (a c : n) : (((2 : ℂ)⁻¹ • (X + star X)) a c * f c a).re =
      (X a c * f c a).re / 2 + (star (X c a) * f c a).re / 2 := by
    rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, hhalf, Matrix.add_apply, add_mul,
      Complex.add_re, Matrix.star_apply]
    ring
  have lhs : (((2 : ℂ)⁻¹ • (X + star X)) * f).trace.re =
      ∑ a, ∑ c, ((X a c * f c a).re / 2 + (star (X c a) * f c a).re / 2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, e3]
  rw [lhs, Complex.re_sum]
  simp only [Complex.re_sum, Finset.sum_add_distrib, ← Finset.sum_div, e1, e2]
  ring

/-- **The vectorised pairing over every complex direction** (CMP 102b F.md:145–149, the extract):
for a field `f` of Hermitian matrices on the links and every complex vector `δ` on
`BondOn univ (n × n)`, with `X_b` the matrix of the entries of `δ` on the link `b`,
`Re (star δ ⬝ᵥ n f) = Re (n ∑_b tr (½ (X_b + X_b⋆) f_b))`. At the flat background (U₀ = 1), the §F
use of CMP 102b; the regular-background form is owed. -/
theorem re_star_dotProduct_vec_eq_re_trace_hermitianPart {ι : Type*} [Fintype ι] [LinearOrder ι]
    {T : ℕ} [NeZero T] {n : Type*} [Fintype n]
    (f : LatticeLink (ι → ZMod T) ι → Matrix n n ℂ) (hf : ∀ b, (f b).IsHermitian)
    (δ : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (n × n) → ℂ) :
    (star δ ⬝ᵥ fun y ↦ (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2).re =
      ((Fintype.card n : ℂ) * ∑ b, (((2 : ℂ)⁻¹ •
        (Matrix.of (fun a c ↦ δ ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
          star (Matrix.of fun a c ↦ δ ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩))) *
        f b).trace).re := by
  obtain ⟨G, hG⟩ : ∃ G : LatticeLink (ι → ZMod T) ι → n × n → ℂ, ∀ b a c,
      G b (a, c) = star (δ ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) *
        ((Fintype.card n : ℂ) * f b a c) :=
    ⟨fun b i ↦ star (δ ⟨((b.site, b.dir), i), Or.inl (mem_univ _)⟩) *
      ((Fintype.card n : ℂ) * f b i.1 i.2), fun _ _ _ ↦ rfl⟩
  have h1 : (star δ ⬝ᵥ fun y ↦ (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) =
      ∑ y : Multiscale.BondOn (univ : Finset (ι → ZMod T)) (n × n), G ⟨y.1.1.1, y.1.1.2⟩ y.1.2 :=
    Finset.sum_congr rfl fun y _ ↦ (hG ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2).symm
  have h2 (b : LatticeLink (ι → ZMod T) ι) : ∑ i : n × n, G b i = (Fintype.card n : ℂ) *
      ∑ a, ∑ c, star (δ ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) * f b a c := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hG]
    ring
  rw [h1, sum_bondOn_univ_eq_sum_link G]
  simp only [h2]
  rw [← Finset.mul_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact (re_trace_hermitianPart_mul_eq _ (f b) (hf b)).symm

end Algebra

section Chart

open scoped Matrix.Norms.L2Operator

/-- **The chart of the consumer: the Hermitian part of the matrix of the entries** (CMP 102b
F.md:145–149, the extract): a continuous real-linear map `χ` from the complex vectors on
`BondOn univ (n × n)` to the layered space of `n × n` matrix fields, `χ(x)(b) = ½ (X_b + X_b⋆)`,
`X_b` the matrix of the entries of `x` on the link `b`. At the flat background (U₀ = 1), the §F use
of CMP 102b; the regular-background form is owed. -/
theorem exists_hermitianPartCLM {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
    {n : Type*} [Fintype n] [DecidableEq n] {N K : ℕ} [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    ∃ χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
        ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω),
      ∀ x b, ScaledSup.toFun (χ x) b = (2 : ℂ)⁻¹ •
        (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
          star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩)) := by
  let χl : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →ₗ[ℝ]
      ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) :=
    { toFun := fun x ↦ ScaledSup.ofFun _ fun b ↦ (2 : ℂ)⁻¹ •
        (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
          star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩))
      map_add' := fun x y ↦ by
        apply (ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).injective
        simp only [ScaledSup.equiv_apply, ScaledSup.toFun_add, ScaledSup.toFun_ofFun]
        funext b
        ext a c
        simp only [Pi.add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.star_apply,
          Matrix.of_apply, smul_eq_mul, star_add]
        ring
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply,
          ← Complex.coe_smul (E := ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))]
        apply (ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).injective
        simp only [ScaledSup.equiv_apply, ScaledSup.toFun_smul, ScaledSup.toFun_ofFun]
        funext b
        ext a c
        simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.star_apply,
          Matrix.of_apply, smul_eq_mul, Complex.real_smul, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        ring }
  exact ⟨LinearMap.toContinuousLinearMap χl, fun _ _ ↦ rfl⟩

/-- **The values of the chart are Hermitian**: `χ(x)(b)⋆ = χ(x)(b)`. At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem star_toFun_hermitianPartCLM {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
    {n : Type*} [Fintype n] [DecidableEq n] {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
      ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
    (hχ : ∀ x b, ScaledSup.toFun (χ x) b = (2 : ℂ)⁻¹ •
      (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
        star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩)))
    (x : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) :
    star (ScaledSup.toFun (χ x)) = ScaledSup.toFun (χ x) := by
  funext b
  rw [Pi.star_apply, hχ, star_smul, star_add, star_star, add_comm]
  congr 1
  rw [star_inv₀, Complex.star_def, map_ofNat]

/-- **The chart maps the vector of the entries of a Hermitian field back to that field**: for
`A′` with Hermitian values, `χ (vec A′) = A′`, `vec A′ ⟨((x, ν), (a, c)), _⟩ = A′(x, ν) a c`. At
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem hermitianPartCLM_vec_eq {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
    {n : Type*} [Fintype n] [DecidableEq n] {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
      ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
    (hχ : ∀ x b, ScaledSup.toFun (χ x) b = (2 : ℂ)⁻¹ •
      (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
        star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩)))
    (A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
    (hA' : star (ScaledSup.toFun A') = ScaledSup.toFun A') :
    χ (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) = A' := by
  apply (ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).injective
  rw [ScaledSup.equiv_apply, ScaledSup.equiv_apply]
  funext b
  rw [hχ]
  have hb : star (ScaledSup.toFun A' b) = ScaledSup.toFun A' b := congrFun hA' b
  have hm : (Matrix.of fun a c ↦ ScaledSup.toFun A' ⟨b.site, b.dir⟩ a c) = ScaledSup.toFun A' b :=
    rfl
  rw [hm, hb, ← two_smul ℂ (ScaledSup.toFun A' b), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **The real derivative of the consumer over every complex direction** (CMP 102b F.md:145–149,
the extract): if `F` has the complex derivative `ℓ` at `χ x₀`, represented by Hermitian matrices
`f` in the trace pairing (`ℓ δ = ∑_b tr (δ(b) f(b))`), then `x ↦ Re (n F (χ x))` has a real
derivative `φ` at `x₀` with `φ δ = Re (star δ ⬝ᵥ n f)` for EVERY complex direction `δ` on
`BondOn univ (n × n)`: the hypotheses `hS`, `hφ` of
`exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour` for the part `F`, with its `c = n`.
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE CONSUMER'S HYPOTHESES: `F` in place of `c S ∘ Ψ` (no quadratic part, no
configurations). -/
theorem exists_hasFDerivAt_re_card_mul_comp_hermitianPart {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L : ℕ} [NeZero L] {n : Type*} [Fintype n] [DecidableEq n] {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
      ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
    (hχ : ∀ x b, ScaledSup.toFun (χ x) b = (2 : ℂ)⁻¹ •
      (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
        star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩)))
    (F : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → ℂ)
    (ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ)
    (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
    (x₀ : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ)
    (hF : HasFDerivAt F ℓ (χ x₀)) (hℓ : ∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace)
    (hf : ∀ b, (f b).IsHermitian) :
    ∃ φ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun x ↦ ((Fintype.card n : ℂ) * F (χ x)).re) φ x₀ ∧
      ∀ δ, φ δ = (star δ ⬝ᵥ fun y ↦
        (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2).re := by
  have h1 : HasFDerivAt (fun x ↦ F (χ x)) ((ℓ.restrictScalars ℝ).comp χ) x₀ :=
    (hF.restrictScalars ℝ).comp x₀ χ.hasFDerivAt
  have h2 := h1.const_mul (Fintype.card n : ℂ)
  refine ⟨Complex.reCLM.comp ((Fintype.card n : ℂ) • (ℓ.restrictScalars ℝ).comp χ),
    Complex.reCLM.hasFDerivAt.comp x₀ h2, fun δ ↦ ?_⟩
  rw [re_star_dotProduct_vec_eq_re_trace_hermitianPart f hf δ]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, hℓ, hχ]

open Classical in
/-- **The real derivative over every complex direction at the (0.4) chart, uniformly** (CMP 102b
F.md:87–93 and F.md:145–149, the extract; Proposition 4, D.md:157, (i) and (ii) of the interface
of (98)). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed. WEAKER THAN THE CONSUMER'S HYPOTHESES, said first: the functional `V` (the action minus the
quadratic part), not `c S ∘ Ψ`; at the (0.4) chart (`towerFlatLinearizingMap`), not at a step with
the bundle. There are `a > 0` and `ϱ₀`, depending on `d`, `L` and `n` only and bound before the
volume, the depth, the domains, the order and the point, such that for every domain sequence with
`ϱ ≥ ϱ₀`, every complete axial order and every vector `x₀` whose chart value `χ x₀` lies in the
layered ball of radius `a`: there is a field `f` of Hermitian matrices and a real derivative `φ` of
`x ↦ Re (n V(χ x))` at `x₀` with `φ δ = Re (star δ ⬝ᵥ n f)` for every complex direction `δ`
(`exists_hasFDerivAt_towerFlatLinearizingMap_action_isHermitian`,
`exists_hasFDerivAt_re_card_mul_comp_hermitianPart`; the point `χ x₀` is Hermitian,
`star_toFun_hermitianPartCLM`). A THEOREM.
NOT SHOWN: the field `f` is existential and carries no bound; the consumer's premise `hf`
(`‖f‖ ≤ F ℓ^{-3}`, the bound (98)) for THIS `f` is not supplied here. A Hermitian `f` with
`φ δ = Re (star δ ⬝ᵥ (Δ₁ vec A′ + n f))` exists for every function of the Hermitian part that is
real-differentiable at the point (by hand), so what this statement gives the consumer is the
differentiability (and, for the configurations, the chart `Ψ`). The bound (98) is compiled for a
vector `g` paired with Hermitian directions at a step with the bundle
(`exists_hasFDerivAt_towerFlatAction_sub_and_vec_norm_le_endpoint_towerStepUnits`); that `g` and
`n f` agree is not compiled. -/
theorem exists_hasFDerivAt_re_comp_hermitianPart_towerFlatLinearizingMap {ι : Type*} [Fintype ι]
    [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
        ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω),
      (∀ x b, ScaledSup.toFun (χ x) b = (2 : ℂ)⁻¹ •
        (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
          star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩))) →
      ∀ x₀ : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ,
        χ x₀ ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a →
      ∃ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, (∀ b, (f b).IsHermitian) ∧
      ∃ φ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ] ℝ,
        HasFDerivAt (fun x ↦ ((Fintype.card n : ℂ) *
          (weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (ScaledSup.toFun (χ x - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
              (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x)))) -
          ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (curlC (Pi.single · 1) (ScaledSup.toFun (χ x)) p *
              curlC (Pi.single · 1) (ScaledSup.toFun (χ x)) p) / 2))).re) φ x₀ ∧
        ∀ δ, φ δ = (star δ ⬝ᵥ fun y ↦
          (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2).re := by
  obtain ⟨a, ha, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatLinearizingMap_action_isHermitian (ι := ι) (n := n) hL
  refine ⟨a, ha, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' χ hχ x₀ hx₀ ↦ ?_⟩
  obtain ⟨ℓ, f, hℓ, hℓδ, hherm⟩ := H ϱ hϱ N K Mc Ω hΩ hN o ho ho' (χ x₀) hx₀
  have hf := hherm (star_toFun_hermitianPartCLM χ hχ x₀)
  exact ⟨f, hf, exists_hasFDerivAt_re_card_mul_comp_hermitianPart χ hχ _ ℓ f x₀ hℓ hℓδ hf⟩

end Chart

end LatticeGauge
