/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticHeatTrace
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchattenNorm
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Change of infrared regulator in the truncated magnetic symbol calculus

The jets `t = t₀ + t₁ + t₂` of symbols on `ℝ^ι` (`MagneticSymbol.Jet`), with the magnetic product
`⋆` truncated at degree two (`MagneticSymbol.star`), form an algebra in which a jet with
pointwise invertible `t₀` has a two-sided inverse, and whose trace per cell is cyclic. This is
the Bałaban-free part of the regulator-change lemma of [CA] §10.6: changing the infrared family
`W` of the regulated trace `τ[W] = ½ Tr_□ ((H + W)⁻¹ ⋆ O)₂` costs `C_local |h| |f|²`.

* `bidiff₁`, `bidiff₂`, `bidiff₁_mul`, `bidiff₂_mul`: the bidifferential operators of the product
  and their cocycle identities; `star_assoc`: **the truncated product is associative** on smooth
  jets; `one_star`, `star_one`, `sub_star`, `star_sub`.
* `starInv`, `star_starInv`, `starInv_star`: **the `⋆`-inverse** `g₀ = a₀⁻¹`,
  `g₁ = -g₀ (a₁ g₀ + B₁(a₀, g₀))`, ...; `starInv_sub_starInv`: **the resolvent identity**
  `a'⁻¹ - a⁻¹ = a'⁻¹ ⋆ (a - a') ⋆ a⁻¹`.
* `integral_brillouinZone_pderiv`, `integral_bidiff₁`, `integral_bidiff₂`: integration by parts on
  the Brillouin zone kills the bidifferential terms of periodic symbols for antisymmetric `θ`;
  `traceCell`, `traceCell_star_c₂`, `traceCell_star_comm`: **the trace per cell of a truncated
  product is that of the pointwise product, and is cyclic**.
* `DerivBound`, `Jet.Bounded`, `Jet.Bounded.star`, `Jet.Bounded.starInv`: weighted bounds of the
  coefficients and their partial derivatives, stable under `⋆` and `⋆`-inversion with constants
  depending only on `d` (not on the fibre dimension).
* `Matrix.traceNorm` (the Schatten `1`-norm of `SchattenNorm`), Hölder `|tr (X Y)| ≤ ‖X‖₁ ‖Y‖`,
  `Matrix.norm_ringInverse_le_of_mul_re_dotProduct_le`: the inverse of a coercive matrix.
* `IsAdmissible`: [CA] Definition (admissible infrared families) (a1)–(a3), with weight `w`;
  `regulatedTrace_sub_eq`: `τ[W₁] - τ[W₀] = ½ Tr_□ ((W₀ - W₁) ⋆ X)₂`,
  `X = (H + W₀)⁻¹ ⋆ O ⋆ (H + W₁)⁻¹`; **`norm_regulatedTrace_sub_le`: the regulator-change lemma**
  `|τ[W₁] - τ[W₀]| ≤ C_local h F²`, `C_local = regulatorConst d γ C_v C₁ C_H`, uniformly in the
  fibre dimension; `IsAdmissible.mono`, `norm_regulatedTrace_sub_le_of_isAdmissible` (different
  constants); **`norm_add_sum_regulatedTrace_le`: the comparison remainder `C_cmp` of the
  one-loop drift** ([CA] (one-loop-drift-3)): from the bare-trace identity, the admissibility of
  both regulators and the block-mass bound `C_S`, `|X + ∑_q τ_q[W̄_q]| ≤ |sectors| (C_reg + C_S)
  h F²`.

The admissibility of Bałaban's regulator `W_B` ([CA] Proposition regulator-admissible (i)–(ii))
consumes CMP 95 Proposition 1.1 and CMP 99b Theorems 3.1–3.3; it is not proved here.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (regulator change) and its proof.
-/

@[expose] public section

open Complex Finset MeasureTheory
open scoped ContDiff

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Calculus of partial derivatives -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] in
theorem pderiv_eq_fderiv [Finite ι] {f : (ι → ℝ) → E} {κ : ι → ℝ} (hf : DifferentiableAt ℝ f κ)
    (a : ι) :
    pderiv a f κ = fderiv ℝ f κ (Pi.single a 1) := by
  have := Fintype.ofFinite ι
  exact hf.lineDeriv_eq_fderiv

omit [Fintype ι] in
theorem pderiv_eq_fun [Finite ι] {f : (ι → ℝ) → E} (hf : Differentiable ℝ f) (a : ι) :
    pderiv a f = fun κ ↦ fderiv ℝ f κ (Pi.single a 1) := by
  have := Fintype.ofFinite ι
  exact funext fun κ ↦ pderiv_eq_fderiv (hf κ) a

@[fun_prop]
theorem contDiff_pderiv {f : (ι → ℝ) → E} (hf : ContDiff ℝ ∞ f) (a : ι) :
    ContDiff ℝ ∞ fun κ ↦ pderiv a f κ := by
  rw [pderiv_eq_fun (hf.differentiable (by simp)) a]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

omit [DecidableEq ι] in
@[fun_prop]
theorem differentiableAt_of_contDiff {f : (ι → ℝ) → E} (hf : ContDiff ℝ ∞ f) (κ : ι → ℝ) :
    DifferentiableAt ℝ f κ :=
  hf.differentiable (by simp) κ

@[fun_prop]
theorem differentiableAt_pderiv {f : (ι → ℝ) → E} (hf : ContDiff ℝ ∞ f) (a : ι)
    (κ : ι → ℝ) : DifferentiableAt ℝ (fun κ ↦ pderiv a f κ) κ :=
  differentiableAt_of_contDiff (contDiff_pderiv hf a) κ

omit [Fintype ι] in
theorem pderiv_add [Finite ι] {f g : (ι → ℝ) → E} {κ : ι → ℝ} (hf : DifferentiableAt ℝ f κ)
    (hg : DifferentiableAt ℝ g κ) (a : ι) :
    pderiv a (fun κ ↦ f κ + g κ) κ = pderiv a f κ + pderiv a g κ := by
  have := Fintype.ofFinite ι
  rw [pderiv_eq_fderiv (hf.fun_add hg), pderiv_eq_fderiv hf, pderiv_eq_fderiv hg,
    fderiv_fun_add hf hg]
  rfl

omit [Fintype ι] in
theorem pderiv_sub [Finite ι] {f g : (ι → ℝ) → E} {κ : ι → ℝ} (hf : DifferentiableAt ℝ f κ)
    (hg : DifferentiableAt ℝ g κ) (a : ι) :
    pderiv a (fun κ ↦ f κ - g κ) κ = pderiv a f κ - pderiv a g κ := by
  have := Fintype.ofFinite ι
  rw [pderiv_eq_fderiv (hf.fun_sub hg), pderiv_eq_fderiv hf, pderiv_eq_fderiv hg,
    fderiv_fun_sub hf hg]
  rfl

omit [Fintype ι] in
theorem pderiv_neg [Finite ι] {f : (ι → ℝ) → E} {κ : ι → ℝ} (hf : DifferentiableAt ℝ f κ) (a : ι) :
    pderiv a (fun κ ↦ -f κ) κ = -pderiv a f κ := by
  have := Fintype.ofFinite ι
  rw [pderiv_eq_fderiv hf.fun_neg, pderiv_eq_fderiv hf, fderiv_fun_neg]
  rfl

omit [Fintype ι] in
theorem pderiv_const_smul [Finite ι] {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {f : (ι → ℝ) → E} {κ : ι → ℝ} (hf : DifferentiableAt ℝ f κ) (c : 𝕜)
    (a : ι) :
    pderiv a (fun κ ↦ c • f κ) κ = c • pderiv a f κ := by
  have := Fintype.ofFinite ι
  rw [pderiv_eq_fderiv (hf.fun_const_smul c), pderiv_eq_fderiv hf, fderiv_fun_const_smul hf c]
  rfl

omit [Fintype ι] in
theorem pderiv_sum [Finite ι] {β : Type*} (s : Finset β) {f : β → (ι → ℝ) → E} {κ : ι → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) κ) (a : ι) :
    pderiv a (fun κ ↦ ∑ i ∈ s, f i κ) κ = ∑ i ∈ s, pderiv a (f i) κ := by
  have := Fintype.ofFinite ι
  rw [pderiv_eq_fderiv (DifferentiableAt.fun_sum hf), fderiv_fun_sum hf,
    _root_.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ (pderiv_eq_fderiv (hf i hi) a).symm

omit [Fintype ι] in
theorem pderiv_const [Finite ι] (c : E) (a : ι) (κ : ι → ℝ) : pderiv a (fun _ ↦ c) κ = 0 := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun _ : ι → ℝ ↦ c) (0 : (ι → ℝ) →L[ℝ] E) κ := hasFDerivAt_const c κ
  simpa using pderiv_eq (h.hasLineDerivAt (Pi.single a 1))

omit [Fintype ι] in
theorem pderiv_const_fun [Finite ι] (c : E) (a : ι) :
    pderiv a (fun _ ↦ c) = fun _ ↦ (0 : E) := by
  have := Fintype.ofFinite ι
  exact funext (pderiv_const c a)

/-- **Schwarz's theorem** for partial derivatives of a `C²` function. -/
theorem pderiv_comm {f : (ι → ℝ) → E} (hf : ContDiff ℝ ∞ f) (a b : ι) (κ : ι → ℝ) :
    pderiv a (pderiv b f) κ = pderiv b (pderiv a f) κ := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hd' : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp)
  have key (a b : ι) : pderiv a (pderiv b f) κ =
      fderiv ℝ (fderiv ℝ f) κ (Pi.single a 1) (Pi.single b 1) := by
    rw [pderiv_eq_fun hd b, pderiv_eq_fderiv ((hd' κ).clm_apply (differentiableAt_const _)),
      fderiv_clm_apply (hd' κ) (differentiableAt_const _)]
    simp
  rw [key, key]
  exact ContDiffAt.isSymmSndFDerivAt hf.contDiffAt (by simp) _ _

end Calculus

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

omit [Fintype ι] in
theorem pderiv_mul [Finite ι] {f g : (ι → ℝ) → A} {κ : ι → ℝ} (hf : DifferentiableAt ℝ f κ)
    (hg : DifferentiableAt ℝ g κ) (a : ι) :
    pderiv a (fun κ ↦ f κ * g κ) κ = pderiv a f κ * g κ + f κ * pderiv a g κ := by
  have := Fintype.ofFinite ι
  rw [pderiv_eq_fderiv (hf.fun_mul hg), pderiv_eq_fderiv hf, pderiv_eq_fderiv hg,
    fderiv_fun_mul' hf hg]
  simp [add_comm]

omit [Fintype ι] in
/-- The partial derivatives of the inverse: `∂ X⁻¹ = -X⁻¹ (∂X) X⁻¹`. -/
theorem pderiv_inverse [Finite ι] [CompleteSpace A] {f : (ι → ℝ) → A} {κ : ι → ℝ}
    (hf : DifferentiableAt ℝ f κ) (hu : IsUnit (f κ)) (a : ι) :
    pderiv a (fun κ ↦ Ring.inverse (f κ)) κ =
      -(Ring.inverse (f κ) * pderiv a f κ * Ring.inverse (f κ)) := by
  have := Fintype.ofFinite ι
  obtain ⟨u, hu⟩ := hu
  have h₁ : HasFDerivAt Ring.inverse _ (f κ) := hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have h := h₁.comp κ hf.hasFDerivAt
  change pderiv a (Ring.inverse ∘ f) κ = _
  rw [pderiv_eq_fderiv h.differentiableAt, h.fderiv, pderiv_eq_fderiv hf, ← hu,
    Ring.inverse_unit]
  simp

omit [DecidableEq ι] in
theorem contDiff_ringInverse [CompleteSpace A] {f : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f)
    (hu : ∀ κ, IsUnit (f κ)) : ContDiff ℝ ∞ fun κ ↦ Ring.inverse (f κ) :=
  contDiff_iff_contDiffAt.2 fun κ ↦ by
    obtain ⟨u, hu'⟩ := hu κ
    have h₁ : ContDiffAt ℝ ∞ Ring.inverse (f κ) := hu' ▸ contDiffAt_ringInverse ℝ u
    exact h₁.comp κ hf.contDiffAt

end Algebra

/-! ### The bidifferential operators of the truncated product -/

section Bidiff

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (θ : ι → ι → ℝ)

/-- The bidifferential operator of order one of the truncated product,
`B₁(f, g) = -i θ_{ab} ∂_a f ∂_b g`. -/
noncomputable def bidiff₁ (f g : (ι → ℝ) → A) (κ : ι → ℝ) : A :=
  -(I • ∑ a, ∑ b, (θ a b : ℂ) • (pderiv a f κ * pderiv b g κ))

/-- The bidifferential operator of order two of the truncated product,
`B₂(f, g) = -½ θ_{ab} θ_{cd} ∂_c ∂_a f ∂_d ∂_b g`. -/
noncomputable def bidiff₂ (f g : (ι → ℝ) → A) (κ : ι → ℝ) : A :=
  -((1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
    (pderiv c (pderiv a f) κ * pderiv d (pderiv b g) κ))

variable {θ}

@[fun_prop]
theorem contDiff_bidiff₁ {f g : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun κ ↦ bidiff₁ θ f g κ := by
  unfold MagneticSymbol.bidiff₁
  fun_prop

@[fun_prop]
theorem contDiff_bidiff₂ {f g : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun κ ↦ bidiff₂ θ f g κ := by
  unfold MagneticSymbol.bidiff₂
  fun_prop

theorem star_c₁_eq (t s : Jet ι A) :
    (star θ t s).c₁ = fun κ ↦ t.c₀ κ * s.c₁ κ + t.c₁ κ * s.c₀ κ + bidiff₁ θ t.c₀ s.c₀ κ := by
  funext κ
  simp [star, bidiff₁, sub_eq_add_neg]

theorem star_c₂_eq (t s : Jet ι A) :
    (star θ t s).c₂ = fun κ ↦ t.c₀ κ * s.c₂ κ + t.c₁ κ * s.c₁ κ + t.c₂ κ * s.c₀ κ +
      bidiff₁ θ t.c₀ s.c₁ κ + bidiff₁ θ t.c₁ s.c₀ κ + bidiff₂ θ t.c₀ s.c₀ κ := by
  funext κ
  simp only [star, bidiff₁, bidiff₂, smul_add, Finset.sum_add_distrib, neg_add, sub_eq_add_neg]
  abel

omit [DecidableEq ι] in
theorem sum_swap_pairs {M : Type*} [AddCommMonoid M] (f : ι → ι → ι → ι → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ c, ∑ d, f c d a b := by
  have h (g : ι → ι → ι → ι → M) : ∑ a, ∑ b, ∑ c, ∑ d, g a b c d =
      ∑ p : ι × ι, ∑ q : ι × ι, g p.1 p.2 q.1 q.2 := by
    rw [Fintype.sum_prod_type' (f := fun a b ↦ ∑ q : ι × ι, g a b q.1 q.2)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_prod_type' (f := fun c d ↦ g a b c d)]
  rw [h, h, Finset.sum_comm]

omit [DecidableEq ι] in
theorem smul_sum_smul_I (θ : ι → ι → ℝ) (X : ι → ι → ι → ι → A) :
    -(I • ∑ a, ∑ b, (θ a b : ℂ) • -(I • ∑ c, ∑ d, (θ c d : ℂ) • X a b c d)) =
      -∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • X a b c d := by
  simp only [smul_neg, Finset.sum_neg_distrib, neg_neg, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← neg_smul]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

omit [DecidableEq ι] in
theorem bidiff₂_aux (θ : ι → ι → ℝ) (f g h : A) (F G H : ι → A) (FF GG HH : ι → ι → A)
    (hF : ∀ a c, FF a c = FF c a) (hG : ∀ a c, GG a c = GG c a)
    (hH : ∀ a c, HH a c = HH c a) :
    -((1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
        ((FF a c * g + F a * G c + (F c * G a + f * GG a c)) * HH b d)) +
      -((1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF a c * GG b d)) * h +
      -(I • ∑ a, ∑ b, (θ a b : ℂ) •
        (-(I • ∑ c, ∑ d, (θ c d : ℂ) • (FF c a * G d + F c * GG d a)) * H b)) =
    f * -((1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (GG a c * HH b d)) +
      -((1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
        (FF a c * (GG b d * h + G b * H d + (G d * H b + g * HH b d)))) +
      -(I • ∑ a, ∑ b, (θ a b : ℂ) •
        (F a * -(I • ∑ c, ∑ d, (θ c d : ℂ) • (GG c b * H d + G c * HH d b)))) := by
  have e3 : -(I • ∑ a, ∑ b, (θ a b : ℂ) •
      (-(I • ∑ c, ∑ d, (θ c d : ℂ) • (FF c a * G d + F c * GG d a)) * H b)) =
      -((∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF c a * G d * H b)) +
        ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F c * GG d a * H b)) := by
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← smul_add, ← add_mul]
    rw [← smul_sum_smul_I]
    simp only [neg_mul, smul_mul_assoc, Finset.sum_mul]
  have e6 : -(I • ∑ a, ∑ b, (θ a b : ℂ) •
      (F a * -(I • ∑ c, ∑ d, (θ c d : ℂ) • (GG c b * H d + G c * HH d b)))) =
      -((∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F a * (GG c b * H d))) +
        ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F a * (G c * HH d b))) := by
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← smul_add, ← mul_add]
    rw [← smul_sum_smul_I]
    simp only [mul_neg, mul_smul_comm, Finset.mul_sum]
  have e1 : ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
      ((FF a c * g + F a * G c + (F c * G a + f * GG a c)) * HH b d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF a c * (g * HH b d)) +
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F a * G c * HH b d) +
      (∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F c * G a * HH b d) +
      f * ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (GG a c * HH b d)) := by
    simp only [add_mul, smul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_smul_comm,
      mul_assoc]
  have e2 : -((1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
      (FF a c * GG b d)) * h = -((1 / 2 : ℂ) •
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF a c * (GG b d * h))) := by
    simp only [neg_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc]
  have e5 : ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
      (FF a c * (GG b d * h + G b * H d + (G d * H b + g * HH b d))) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF a c * (GG b d * h)) +
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF a c * (G b * H d)) +
      (∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF a c * (G d * H b)) +
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF a c * (g * HH b d))) := by
    simp only [mul_add, smul_add, Finset.sum_add_distrib]
  have r1 : ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F c * G a * HH b d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F a * G c * HH b d) := by
    rw [sum_swap_pairs]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_comm (θ c d), hH]
  have r2 : ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F a * (G c * HH d b)) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F a * G c * HH b d) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hH, mul_assoc]
  have r3 : ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF a c * (G b * H d)) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF a c * (G d * H b)) := by
    rw [sum_swap_pairs]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_comm (θ c d), hF]
  have r4 : ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF c a * G d * H b) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (FF a c * (G d * H b)) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hF, mul_assoc]
  have r5 : ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F c * GG d a * H b) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • (F a * (GG c b * H d)) := by
    conv_rhs => rw [sum_swap_pairs]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_comm (θ c d), hG a d, mul_assoc]
  rw [e3, e6, e1, e2, e5, r1, r2, r3, r4, r5, mul_neg, mul_smul_comm]
  module

/-- The partial derivatives of `B₁(f, g)`. -/
theorem pderiv_bidiff₁ {f g : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (e : ι) (κ : ι → ℝ) :
    pderiv e (bidiff₁ θ f g) κ = -(I • ∑ a, ∑ b, (θ a b : ℂ) •
      (pderiv e (pderiv a f) κ * pderiv b g κ + pderiv a f κ * pderiv e (pderiv b g) κ)) := by
  unfold bidiff₁
  rw [pderiv_neg (by fun_prop) e, pderiv_const_smul (by fun_prop) I e,
    pderiv_sum _ (fun a _ ↦ by fun_prop) e]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [pderiv_sum _ (fun b _ ↦ by fun_prop) e]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pderiv_const_smul (by fun_prop) _ e, pderiv_mul (by fun_prop) (by fun_prop) e]

theorem bidiff₁_def (f g : (ι → ℝ) → A) (κ : ι → ℝ) :
    bidiff₁ θ f g κ = -(I • ∑ a, ∑ b, (θ a b : ℂ) • (pderiv a f κ * pderiv b g κ)) :=
  rfl

theorem bidiff₁_add_left {f g h : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (κ : ι → ℝ) :
    bidiff₁ θ (fun κ ↦ f κ + g κ) h κ = bidiff₁ θ f h κ + bidiff₁ θ g h κ := by
  simp only [bidiff₁, pderiv_add (differentiableAt_of_contDiff hf κ)
    (differentiableAt_of_contDiff hg κ), add_mul, smul_add, Finset.sum_add_distrib, neg_add]

theorem bidiff₁_add_right {f g h : (ι → ℝ) → A} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (κ : ι → ℝ) :
    bidiff₁ θ f (fun κ ↦ g κ + h κ) κ = bidiff₁ θ f g κ + bidiff₁ θ f h κ := by
  simp only [bidiff₁, pderiv_add (differentiableAt_of_contDiff hg κ)
    (differentiableAt_of_contDiff hh κ), mul_add, smul_add, Finset.sum_add_distrib, neg_add]

/-- **The cocycle identity of `B₁`**:
`B₁(fg, h) + B₁(f, g) h = f B₁(g, h) + B₁(f, gh)`. -/
theorem bidiff₁_mul {f g h : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (κ : ι → ℝ) :
    bidiff₁ θ (fun κ ↦ f κ * g κ) h κ + bidiff₁ θ f g κ * h κ =
      f κ * bidiff₁ θ g h κ + bidiff₁ θ f (fun κ ↦ g κ * h κ) κ := by
  simp only [bidiff₁, pderiv_mul (differentiableAt_of_contDiff hf κ)
    (differentiableAt_of_contDiff hg κ), pderiv_mul (differentiableAt_of_contDiff hg κ)
    (differentiableAt_of_contDiff hh κ)]
  simp only [add_mul, mul_add, smul_add, Finset.sum_add_distrib, neg_add, neg_mul, mul_neg,
    smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  abel

theorem pderiv_pderiv_mul {f g : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a c : ι) (κ : ι → ℝ) :
    pderiv c (pderiv a fun κ ↦ f κ * g κ) κ =
      pderiv c (pderiv a f) κ * g κ + pderiv a f κ * pderiv c g κ +
        (pderiv c f κ * pderiv a g κ + f κ * pderiv c (pderiv a g) κ) := by
  have e : pderiv a (fun κ ↦ f κ * g κ) = fun κ ↦ pderiv a f κ * g κ + f κ * pderiv a g κ :=
    funext fun κ ↦ pderiv_mul (differentiableAt_of_contDiff hf κ)
      (differentiableAt_of_contDiff hg κ) a
  rw [e, pderiv_add (by fun_prop) (by fun_prop), pderiv_mul (by fun_prop) (by fun_prop),
    pderiv_mul (by fun_prop) (by fun_prop)]

/-- **The second-order cocycle identity**:
`B₂(fg, h) + B₂(f, g) h + B₁(B₁(f, g), h) = f B₂(g, h) + B₂(f, gh) + B₁(f, B₁(g, h))`. -/
theorem bidiff₂_mul {f g h : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (κ : ι → ℝ) :
    bidiff₂ θ (fun κ ↦ f κ * g κ) h κ + bidiff₂ θ f g κ * h κ +
        bidiff₁ θ (bidiff₁ θ f g) h κ =
      f κ * bidiff₂ θ g h κ + bidiff₂ θ f (fun κ ↦ g κ * h κ) κ +
        bidiff₁ θ f (bidiff₁ θ g h) κ := by
  rw [bidiff₁_def (bidiff₁ θ f g) h, bidiff₁_def f (bidiff₁ θ g h)]
  simp only [bidiff₂, pderiv_pderiv_mul hf hg, pderiv_pderiv_mul hg hh, pderiv_bidiff₁ hf hg,
    pderiv_bidiff₁ hg hh]
  exact bidiff₂_aux θ (f κ) (g κ) (h κ) (fun a ↦ pderiv a f κ) (fun a ↦ pderiv a g κ)
    (fun a ↦ pderiv a h κ) (fun a c ↦ pderiv c (pderiv a f) κ)
    (fun a c ↦ pderiv c (pderiv a g) κ) (fun a c ↦ pderiv c (pderiv a h) κ)
    (fun a c ↦ pderiv_comm hf c a κ) (fun a c ↦ pderiv_comm hg c a κ)
    (fun a c ↦ pderiv_comm hh c a κ)

theorem bidiff₁_sub_left {f g h : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (κ : ι → ℝ) :
    bidiff₁ θ (fun κ ↦ f κ - g κ) h κ = bidiff₁ θ f h κ - bidiff₁ θ g h κ := by
  simp only [bidiff₁, pderiv_sub (differentiableAt_of_contDiff hf κ)
    (differentiableAt_of_contDiff hg κ), sub_mul, smul_sub, Finset.sum_sub_distrib]
  abel

theorem bidiff₁_sub_right {f g h : (ι → ℝ) → A} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (κ : ι → ℝ) :
    bidiff₁ θ f (fun κ ↦ g κ - h κ) κ = bidiff₁ θ f g κ - bidiff₁ θ f h κ := by
  simp only [bidiff₁, pderiv_sub (differentiableAt_of_contDiff hg κ)
    (differentiableAt_of_contDiff hh κ), mul_sub, smul_sub, Finset.sum_sub_distrib]
  abel

theorem pderiv_pderiv_sub {f g : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a c : ι) (κ : ι → ℝ) :
    pderiv c (pderiv a fun κ ↦ f κ - g κ) κ =
      pderiv c (pderiv a f) κ - pderiv c (pderiv a g) κ := by
  have e : pderiv a (fun κ ↦ f κ - g κ) = fun κ ↦ pderiv a f κ - pderiv a g κ :=
    funext fun κ ↦ pderiv_sub (differentiableAt_of_contDiff hf κ)
      (differentiableAt_of_contDiff hg κ) a
  rw [e, pderiv_sub (by fun_prop) (by fun_prop)]

theorem bidiff₂_sub_left {f g h : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (κ : ι → ℝ) :
    bidiff₂ θ (fun κ ↦ f κ - g κ) h κ = bidiff₂ θ f h κ - bidiff₂ θ g h κ := by
  simp only [bidiff₂, pderiv_pderiv_sub hf hg, sub_mul, smul_sub, Finset.sum_sub_distrib]
  abel

theorem bidiff₂_sub_right {f g h : (ι → ℝ) → A} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (κ : ι → ℝ) :
    bidiff₂ θ f (fun κ ↦ g κ - h κ) κ = bidiff₂ θ f g κ - bidiff₂ θ f h κ := by
  simp only [bidiff₂, pderiv_pderiv_sub hg hh, mul_sub, smul_sub, Finset.sum_sub_distrib]
  abel

theorem bidiff₂_add_left {f g h : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (κ : ι → ℝ) :
    bidiff₂ θ (fun κ ↦ f κ + g κ) h κ = bidiff₂ θ f h κ + bidiff₂ θ g h κ := by
  have e (a c : ι) : pderiv c (pderiv a fun κ ↦ f κ + g κ) κ =
      pderiv c (pderiv a f) κ + pderiv c (pderiv a g) κ := by
    have e : pderiv a (fun κ ↦ f κ + g κ) = fun κ ↦ pderiv a f κ + pderiv a g κ :=
      funext fun κ ↦ pderiv_add (differentiableAt_of_contDiff hf κ)
        (differentiableAt_of_contDiff hg κ) a
    rw [e, pderiv_add (by fun_prop) (by fun_prop)]
  simp only [bidiff₂, e, add_mul, smul_add, Finset.sum_add_distrib, neg_add]

end Bidiff

/-! ### The algebra of jets -/

namespace Jet

section Instances

variable {A : Type*}

instance [Add A] : Add (Jet ι A) :=
  ⟨fun t s ↦ ⟨fun κ ↦ t.c₀ κ + s.c₀ κ, fun κ ↦ t.c₁ κ + s.c₁ κ, fun κ ↦ t.c₂ κ + s.c₂ κ⟩⟩

instance [Sub A] : Sub (Jet ι A) :=
  ⟨fun t s ↦ ⟨fun κ ↦ t.c₀ κ - s.c₀ κ, fun κ ↦ t.c₁ κ - s.c₁ κ, fun κ ↦ t.c₂ κ - s.c₂ κ⟩⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem add_c₀ [Add A] (t s : Jet ι A) (κ : ι → ℝ) : (t + s).c₀ κ = t.c₀ κ + s.c₀ κ :=
  rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem add_c₁ [Add A] (t s : Jet ι A) (κ : ι → ℝ) : (t + s).c₁ κ = t.c₁ κ + s.c₁ κ :=
  rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem add_c₂ [Add A] (t s : Jet ι A) (κ : ι → ℝ) : (t + s).c₂ κ = t.c₂ κ + s.c₂ κ :=
  rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem sub_c₀ [Sub A] (t s : Jet ι A) (κ : ι → ℝ) : (t - s).c₀ κ = t.c₀ κ - s.c₀ κ :=
  rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem sub_c₁ [Sub A] (t s : Jet ι A) (κ : ι → ℝ) : (t - s).c₁ κ = t.c₁ κ - s.c₁ κ :=
  rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem sub_c₂ [Sub A] (t s : Jet ι A) (κ : ι → ℝ) : (t - s).c₂ κ = t.c₂ κ - s.c₂ κ :=
  rfl

end Instances

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- A jet is **smooth** when its three coefficients are `C^∞`. -/
def Smooth (t : Jet ι A) : Prop :=
  ContDiff ℝ ∞ t.c₀ ∧ ContDiff ℝ ∞ t.c₁ ∧ ContDiff ℝ ∞ t.c₂

omit [DecidableEq ι] in
theorem Smooth.add {t s : Jet ι A} (ht : t.Smooth) (hs : s.Smooth) : (t + s).Smooth :=
  ⟨ht.1.add hs.1, ht.2.1.add hs.2.1, ht.2.2.add hs.2.2⟩

omit [DecidableEq ι] in
theorem Smooth.sub {t s : Jet ι A} (ht : t.Smooth) (hs : s.Smooth) : (t - s).Smooth :=
  ⟨ht.1.sub hs.1, ht.2.1.sub hs.2.1, ht.2.2.sub hs.2.2⟩

omit [DecidableEq ι] in
theorem smooth_one : (Jet.one : Jet ι A).Smooth :=
  ⟨contDiff_const, contDiff_const, contDiff_const⟩

end Jet

section Star

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {θ : ι → ι → ℝ}

theorem star_c₀_eq (t s : Jet ι A) : (star θ t s).c₀ = fun κ ↦ t.c₀ κ * s.c₀ κ :=
  rfl

theorem Jet.Smooth.star {t s : Jet ι A} (ht : t.Smooth) (hs : s.Smooth) :
    (star θ t s).Smooth := by
  obtain ⟨ht₀, ht₁, ht₂⟩ := ht
  obtain ⟨hs₀, hs₁, hs₂⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [star_c₀_eq]
    fun_prop
  · rw [star_c₁_eq]
    fun_prop
  · rw [star_c₂_eq]
    fun_prop

/-- `1 ⋆ t = t`. -/
theorem one_star (t : Jet ι A) : star θ Jet.one t = t := by
  ext κ <;> simp [star, Jet.one, pderiv_const_fun, pderiv_const]

/-- `t ⋆ 1 = t`. -/
theorem star_one (t : Jet ι A) : star θ t Jet.one = t := by
  ext κ <;> simp [star, Jet.one, pderiv_const_fun, pderiv_const]

theorem sub_star {t t' s : Jet ι A} (ht : t.Smooth) (ht' : t'.Smooth) :
    star θ (t - t') s = star θ t s - star θ t' s := by
  have e₀ : (t - t').c₀ = fun κ ↦ t.c₀ κ - t'.c₀ κ := rfl
  have e₁ : (t - t').c₁ = fun κ ↦ t.c₁ κ - t'.c₁ κ := rfl
  ext κ
  · simp only [star_c₀_eq, Jet.sub_c₀, sub_mul]
  · simp only [star_c₁_eq, Jet.sub_c₀, Jet.sub_c₁]
    rw [e₀, bidiff₁_sub_left ht.1 ht'.1]
    noncomm_ring
  · simp only [star_c₂_eq, Jet.sub_c₀, Jet.sub_c₁, Jet.sub_c₂]
    rw [e₀, e₁, bidiff₁_sub_left ht.1 ht'.1, bidiff₁_sub_left ht.2.1 ht'.2.1,
      bidiff₂_sub_left ht.1 ht'.1]
    noncomm_ring

theorem star_sub {t s s' : Jet ι A} (hs : s.Smooth) (hs' : s'.Smooth) :
    star θ t (s - s') = star θ t s - star θ t s' := by
  have e₀ : (s - s').c₀ = fun κ ↦ s.c₀ κ - s'.c₀ κ := rfl
  have e₁ : (s - s').c₁ = fun κ ↦ s.c₁ κ - s'.c₁ κ := rfl
  ext κ
  · simp only [star_c₀_eq, Jet.sub_c₀, mul_sub]
  · simp only [star_c₁_eq, Jet.sub_c₀, Jet.sub_c₁]
    rw [e₀, bidiff₁_sub_right hs.1 hs'.1]
    noncomm_ring
  · simp only [star_c₂_eq, Jet.sub_c₀, Jet.sub_c₁, Jet.sub_c₂]
    rw [e₀, e₁, bidiff₁_sub_right hs.1 hs'.1, bidiff₁_sub_right hs.2.1 hs'.2.1,
      bidiff₂_sub_right hs.1 hs'.1]
    noncomm_ring

/-- **The truncated product is associative** on smooth jets. -/
theorem star_assoc {t s u : Jet ι A} (ht : t.Smooth) (hs : s.Smooth) (hu : u.Smooth) :
    star θ (star θ t s) u = star θ t (star θ s u) := by
  obtain ⟨ht₀, ht₁, ht₂⟩ := ht
  obtain ⟨hs₀, hs₁, hs₂⟩ := hs
  obtain ⟨hu₀, hu₁, hu₂⟩ := hu
  ext κ
  · simp only [star_c₀_eq, mul_assoc]
  · simp only [star_c₁_eq, star_c₀_eq]
    rw [eq_sub_of_add_eq (bidiff₁_mul (θ := θ) ht₀ hs₀ hu₀ κ)]
    noncomm_ring
  · simp only [star_c₂_eq, star_c₁_eq, star_c₀_eq]
    rw [bidiff₁_add_left (by fun_prop) (by fun_prop), bidiff₁_add_left (by fun_prop) (by fun_prop),
      bidiff₁_add_right (by fun_prop) (by fun_prop),
      bidiff₁_add_right (by fun_prop) (by fun_prop),
      eq_sub_of_add_eq (bidiff₁_mul (θ := θ) ht₀ hs₀ hu₁ κ),
      eq_sub_of_add_eq (bidiff₁_mul (θ := θ) ht₀ hs₁ hu₀ κ),
      eq_sub_of_add_eq (bidiff₁_mul (θ := θ) ht₁ hs₀ hu₀ κ),
      eq_sub_of_add_eq ((add_assoc _ _ _).symm.trans (bidiff₂_mul (θ := θ) ht₀ hs₀ hu₀ κ))]
    noncomm_ring

end Star

/-! ### The `⋆`-inverse -/

section Inverse

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (θ : ι → ι → ℝ)

/-- The coefficient of degree zero of the `⋆`-inverse: `g₀ = a₀⁻¹`. -/
noncomputable def invC₀ (a : Jet ι A) (κ : ι → ℝ) : A :=
  Ring.inverse (a.c₀ κ)

/-- The coefficient of degree one of the `⋆`-inverse: `g₁ = -g₀ (a₁ g₀ + B₁(a₀, g₀))`. -/
noncomputable def invC₁ (a : Jet ι A) (κ : ι → ℝ) : A :=
  -(invC₀ a κ * (a.c₁ κ * invC₀ a κ + bidiff₁ θ a.c₀ (invC₀ a) κ))

/-- The coefficient of degree two of the `⋆`-inverse:
`g₂ = -g₀ (a₁ g₁ + a₂ g₀ + B₁(a₀, g₁) + B₁(a₁, g₀) + B₂(a₀, g₀))`. -/
noncomputable def invC₂ (a : Jet ι A) (κ : ι → ℝ) : A :=
  -(invC₀ a κ * (a.c₁ κ * invC₁ θ a κ + a.c₂ κ * invC₀ a κ + bidiff₁ θ a.c₀ (invC₁ θ a) κ +
    bidiff₁ θ a.c₁ (invC₀ a) κ + bidiff₂ θ a.c₀ (invC₀ a) κ))

/-- **The `⋆`-inverse** of a jet whose coefficient of degree zero is pointwise invertible. -/
noncomputable def starInv (a : Jet ι A) : Jet ι A :=
  ⟨invC₀ a, invC₁ θ a, invC₂ θ a⟩

variable {θ}

/-- `a ⋆ a⁻¹ = 1`. -/
theorem star_starInv {a : Jet ι A} (hu : ∀ κ, IsUnit (a.c₀ κ)) :
    star θ a (starInv θ a) = Jet.one := by
  have h (κ : ι → ℝ) : a.c₀ κ * invC₀ a κ = 1 := Ring.mul_inverse_cancel _ (hu κ)
  ext κ
  · simp only [star_c₀_eq, starInv, h, Jet.one]
  · simp only [star_c₁_eq, starInv, invC₁, mul_neg, ← mul_assoc, h, one_mul, Jet.one]
    abel
  · simp only [star_c₂_eq, starInv, invC₂, mul_neg, ← mul_assoc, h, one_mul, Jet.one]
    abel

omit [DecidableEq ι] in
theorem contDiff_invC₀ [CompleteSpace A] {a : Jet ι A} (ha : ContDiff ℝ ∞ a.c₀)
    (hu : ∀ κ, IsUnit (a.c₀ κ)) : ContDiff ℝ ∞ (invC₀ a) :=
  contDiff_ringInverse ha hu

theorem Jet.Smooth.starInv [CompleteSpace A] {a : Jet ι A} (ha : a.Smooth)
    (hu : ∀ κ, IsUnit (a.c₀ κ)) : (starInv θ a).Smooth := by
  obtain ⟨ha₀, ha₁, ha₂⟩ := ha
  have hg₀ := contDiff_invC₀ ha₀ hu
  have hg₁ : ContDiff ℝ ∞ (invC₁ θ a) := by
    unfold invC₁
    fun_prop
  refine ⟨hg₀, hg₁, ?_⟩
  change ContDiff ℝ ∞ (invC₂ θ a)
  unfold invC₂
  fun_prop

/-- `a⁻¹ ⋆ a = 1`: the `⋆`-inverse is two-sided, by associativity. -/
theorem starInv_star [CompleteSpace A] {a : Jet ι A} (ha : a.Smooth)
    (hu : ∀ κ, IsUnit (a.c₀ κ)) : star θ (starInv θ a) a = Jet.one := by
  set g := starInv θ a
  have hg : g.Smooth := ha.starInv hu
  have hgu (κ : ι → ℝ) : IsUnit (g.c₀ κ) := (hu κ).ringInverse
  have hh : star θ g (starInv θ g) = Jet.one := star_starInv hgu
  have e : a = starInv θ g := by
    calc a = star θ a (star θ g (starInv θ g)) := by rw [hh, star_one]
      _ = star θ (star θ a g) (starInv θ g) := (star_assoc ha hg (hg.starInv hgu)).symm
      _ = starInv θ g := by rw [star_starInv hu, one_star]
  conv_lhs => rw [e]
  exact hh

/-- **The resolvent identity** for the `⋆`-inverse:
`a'⁻¹ - a⁻¹ = (a'⁻¹ ⋆ (a - a')) ⋆ a⁻¹`. -/
theorem starInv_sub_starInv [CompleteSpace A] {a a' : Jet ι A} (ha : a.Smooth)
    (ha' : a'.Smooth) (hu : ∀ κ, IsUnit (a.c₀ κ)) (hu' : ∀ κ, IsUnit (a'.c₀ κ)) :
    starInv θ a' - starInv θ a = star θ (star θ (starInv θ a') (a - a')) (starInv θ a) := by
  have hg := ha.starInv (θ := θ) hu
  have hg' := ha'.starInv (θ := θ) hu'
  have e₁ : star θ (star θ (starInv θ a') a) (starInv θ a) = starInv θ a' := by
    rw [star_assoc hg' ha hg, star_starInv hu, star_one]
  have e₂ : star θ (star θ (starInv θ a') a') (starInv θ a) = starInv θ a := by
    rw [starInv_star ha' hu', one_star]
  rw [star_sub ha ha', sub_star (hg'.star ha) (hg'.star ha'), e₁, e₂]

end Inverse


/-! ### Periodic symbols and integration by parts on the Brillouin zone -/

section Periodic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function on `ℝ^ι` is **`2π`-periodic** in each coordinate. -/
def IsPeriodic (f : (ι → ℝ) → E) : Prop :=
  ∀ (a : ι) (κ : ι → ℝ), f (κ + Pi.single a (2 * Real.pi)) = f κ

omit [Fintype ι] in
theorem IsPeriodic.pderiv {f : (ι → ℝ) → E} (hf : IsPeriodic f) (b : ι) :
    IsPeriodic (pderiv b f) := by
  intro a κ
  simp only [MagneticSymbol.pderiv, lineDeriv]
  congr 1
  funext t
  rw [add_right_comm, hf]

omit [Fintype ι] in
/-- The point of `ℝ^ι` with coordinate `s` at `a` and the coordinates of `x` elsewhere. -/
theorem piEquiv_symm_eq (a : ι) (x : {i // i ≠ a} → ℝ) (s : ℝ) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i ≠ a)).symm
        (x, fun _ ↦ s) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i ≠ a)).symm
        (x, fun _ ↦ 0) + s • Pi.single a 1 := by
  funext i
  by_cases h : i = a
  · subst h
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]

/-- **Integration by parts on the Brillouin zone**: the integral over `[-π, π]^ι` of a partial
derivative of a periodic `C¹` function vanishes. -/
theorem integral_brillouinZone_pderiv [CompleteSpace E] {f : (ι → ℝ) → E}
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f) (a : ι) :
    ∫ κ in brillouinZone ι, pderiv a f κ = 0 := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i ≠ a)
  set ν : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have hcont : Continuous (pderiv a f) := (contDiff_pderiv hf a).continuous
  have hμ : volume.restrict (brillouinZone ι) = Measure.pi fun _ : ι ↦ ν := by
    rw [brillouinZone, volume_pi, Measure.restrict_pi_pi]
  have hmp : MeasurePreserving e (Measure.pi fun _ : ι ↦ ν)
      ((Measure.pi fun _ : {i // i ≠ a} ↦ ν).prod (Measure.pi fun _ : {i // ¬i ≠ a} ↦ ν)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ ↦ ν) _
  have hint : Integrable (pderiv a f) (Measure.pi fun _ : ι ↦ ν) := by
    rw [← hμ]
    exact hcont.continuousOn.integrableOn_compact isCompact_brillouinZone
  have hint' : Integrable (fun z ↦ pderiv a f (e.symm z))
      ((Measure.pi fun _ : {i // i ≠ a} ↦ ν).prod (Measure.pi fun _ : {i // ¬i ≠ a} ↦ ν)) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    simpa [Function.comp_def] using hint
  have hcomp := hmp.integral_comp' (fun z ↦ pderiv a f (e.symm z))
  simp only [MeasurableEquiv.symm_apply_apply] at hcomp
  rw [hμ, hcomp, integral_prod _ hint']
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans (integral_zero _ _)
  have : Unique {i // ¬i ≠ a} :=
    ⟨⟨⟨a, by simp⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext (not_not.1 hi)⟩
  have hu := measurePreserving_piUnique (fun _ : {i // ¬i ≠ a} ↦ ν)
  have hcomp' := hu.integral_comp'
    (fun s ↦ pderiv a f (e.symm (x, (MeasurableEquiv.piUnique _).symm s)))
  simp only [MeasurableEquiv.symm_apply_apply] at hcomp'
  rw [hcomp']
  set κ₀ := e.symm (x, fun _ ↦ 0)
  have hs (s : ℝ) : e.symm (x, (MeasurableEquiv.piUnique _).symm s) = κ₀ + s • Pi.single a 1 := by
    rw [← piEquiv_symm_eq]
    congr 2
  simp only [hs]
  change ∫ s in Set.Icc (-Real.pi) Real.pi, pderiv a f (κ₀ + s • Pi.single a 1) = 0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ f (κ₀ + s • Pi.single a 1))
      (pderiv a f (κ₀ + s • Pi.single a 1)) s := by
    have hl : HasDerivAt (fun s : ℝ ↦ κ₀ + s • (Pi.single a 1 : ι → ℝ)) (Pi.single a 1) s := by
      simpa using ((hasDerivAt_id s).smul_const (Pi.single a (1 : ℝ))).const_add κ₀
    rw [pderiv_eq_fderiv (differentiableAt_of_contDiff hf _)]
    exact (differentiableAt_of_contDiff hf _).hasFDerivAt.comp_hasDerivAt s hl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((hcont.comp (by fun_prop)).intervalIntegrable _ _), sub_eq_zero]
  have hper : κ₀ + Real.pi • Pi.single a 1 = κ₀ + (-Real.pi) • Pi.single a 1 +
      Pi.single a (2 * Real.pi) := by
    funext i
    by_cases h : i = a
    · subst h
      simp
      ring
    · simp [h]
  rw [hper, hp]

/-- A jet is **periodic** when its three coefficients are. -/
def Jet.Periodic {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (t : Jet ι A) : Prop :=
  IsPeriodic t.c₀ ∧ IsPeriodic t.c₁ ∧ IsPeriodic t.c₂

end Periodic

/-! ### The integrated truncated product -/

section Integral

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {θ : ι → ι → ℝ}

omit [DecidableEq ι] in
theorem integrableOn_brillouinZone {E : Type*} [NormedAddCommGroup E] {F : (ι → ℝ) → E}
    (hF : Continuous F) : IntegrableOn F (brillouinZone ι) :=
  hF.continuousOn.integrableOn_compact isCompact_brillouinZone

/-- `θ_{ab} ∂_a ∂_b g = 0` for antisymmetric `θ` (Schwarz). -/
theorem sum_antisymm_pderiv_pderiv (hθ : ∀ a b, θ b a = -θ a b) {g : (ι → ℝ) → A}
    (hg : ContDiff ℝ ∞ g) (κ : ι → ℝ) :
    ∑ a, ∑ b, (θ a b : ℂ) • pderiv a (pderiv b g) κ = 0 := by
  have h : ∑ a, ∑ b, (θ a b : ℂ) • pderiv a (pderiv b g) κ =
      -∑ a, ∑ b, (θ a b : ℂ) • pderiv a (pderiv b g) κ := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hθ a b, pderiv_comm hg b a κ, ofReal_neg, neg_smul, neg_neg]
  set S := ∑ a, ∑ b, (θ a b : ℂ) • pderiv a (pderiv b g) κ
  have h2 : (2 : ℂ) • S = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel S
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

omit [Fintype ι] [NormedAlgebra ℂ A] in
theorem IsPeriodic.mul {f g : (ι → ℝ) → A} (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic fun κ ↦ f κ * g κ := fun a κ ↦ by
  simp only [hf a κ, hg a κ]

theorem IsPeriodic.bidiff₁ {f g : (ι → ℝ) → A} (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic (bidiff₁ θ f g) := fun a κ ↦ by
  simp only [MagneticSymbol.bidiff₁, fun b ↦ hf.pderiv b a κ, fun b ↦ hg.pderiv b a κ]

theorem IsPeriodic.bidiff₂ {f g : (ι → ℝ) → A} (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic (bidiff₂ θ f g) := fun a κ ↦ by
  simp only [MagneticSymbol.bidiff₂, fun b c ↦ (hf.pderiv b).pderiv c a κ,
    fun b c ↦ (hg.pderiv b).pderiv c a κ]

/-- **`∫ B₁(f, g) = 0`** over the Brillouin zone, for periodic smooth `f, g` and antisymmetric
`θ`: integration by parts moves `∂_a` onto `θ_{ab} ∂_b g`, and `θ_{ab} ∂_a ∂_b g = 0`. -/
theorem integral_bidiff₁ [CompleteSpace A] (hθ : ∀ a b, θ b a = -θ a b) {f g : (ι → ℝ) → A}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfp : IsPeriodic f) (hgp : IsPeriodic g) :
    ∫ κ in brillouinZone ι, bidiff₁ θ f g κ = 0 := by
  set Ψ : ι → (ι → ℝ) → A := fun a κ ↦ -(I • ∑ b, (θ a b : ℂ) • (f κ * pderiv b g κ)) with hΨ
  have hΨs (a : ι) : ContDiff ℝ ∞ (Ψ a) := by
    rw [hΨ]
    fun_prop
  have hΨp (a : ι) : IsPeriodic (Ψ a) := fun c κ ↦ by
    simp only [hΨ, hfp c κ, fun b ↦ hgp.pderiv b c κ]
  have key (κ : ι → ℝ) : bidiff₁ θ f g κ = ∑ a, pderiv a (Ψ a) κ := by
    have e (a : ι) : pderiv a (Ψ a) κ = -(I • ∑ b, (θ a b : ℂ) •
        (pderiv a f κ * pderiv b g κ + f κ * pderiv a (pderiv b g) κ)) := by
      rw [hΨ, pderiv_neg (by fun_prop) a, pderiv_const_smul (by fun_prop) I a,
        pderiv_sum _ (fun b _ ↦ by fun_prop) a]
      congr 2
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [pderiv_const_smul (by fun_prop) _ a, pderiv_mul (by fun_prop) (by fun_prop) a]
    have h0 : ∑ a, ∑ b, (θ a b : ℂ) • (f κ * pderiv a (pderiv b g) κ) = 0 := by
      simp_rw [← mul_smul_comm, ← Finset.mul_sum]
      rw [sum_antisymm_pderiv_pderiv hθ hg κ, mul_zero]
    calc bidiff₁ θ f g κ = bidiff₁ θ f g κ +
          -(I • ∑ a, ∑ b, (θ a b : ℂ) • (f κ * pderiv a (pderiv b g) κ)) := by
          rw [h0, smul_zero, neg_zero, add_zero]
      _ = ∑ a, pderiv a (Ψ a) κ := by
          simp only [e, bidiff₁, smul_add, Finset.sum_add_distrib, Finset.smul_sum, neg_add,
            Finset.sum_neg_distrib]
  simp_rw [key]
  rw [integral_finsetSum _ fun a _ ↦
    integrableOn_brillouinZone (contDiff_pderiv (hΨs a) a).continuous]
  exact Finset.sum_eq_zero fun a _ ↦ integral_brillouinZone_pderiv (hΨs a) (hΨp a) a

/-- `B₂(f, g) = -½ θ_{ab} · i B₁(∂_a f, ∂_b g)`. -/
theorem bidiff₂_eq_sum_bidiff₁ (f g : (ι → ℝ) → A) (κ : ι → ℝ) :
    bidiff₂ θ f g κ =
      -((1 / 2 : ℂ) • ∑ a, ∑ b, (θ a b : ℂ) • (I • bidiff₁ θ (pderiv a f) (pderiv b g) κ)) := by
  simp only [bidiff₂, bidiff₁, smul_neg, Finset.smul_sum, smul_smul, Finset.sum_neg_distrib,
    neg_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← neg_smul]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **`∫ B₂(f, g) = 0`** over the Brillouin zone, for periodic smooth `f, g` and antisymmetric
`θ`. -/
theorem integral_bidiff₂ [CompleteSpace A] (hθ : ∀ a b, θ b a = -θ a b) {f g : (ι → ℝ) → A}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfp : IsPeriodic f) (hgp : IsPeriodic g) :
    ∫ κ in brillouinZone ι, bidiff₂ θ f g κ = 0 := by
  simp_rw [bidiff₂_eq_sum_bidiff₁ f g]
  have hc (a b : ι) : Continuous (bidiff₁ θ (pderiv a f) (pderiv b g)) :=
    (contDiff_bidiff₁ (contDiff_pderiv hf a) (contDiff_pderiv hg b)).continuous
  rw [integral_neg, integral_smul, integral_finsetSum _ fun a _ ↦ ?_]
  · rw [Finset.sum_eq_zero fun a _ ↦ ?_, smul_zero, neg_zero]
    rw [integral_finsetSum _ fun b _ ↦ ?_]
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [integral_smul, integral_smul, integral_bidiff₁ hθ (contDiff_pderiv hf a)
        (contDiff_pderiv hg b) (hfp.pderiv a) (hgp.pderiv b), smul_zero, smul_zero]
    · exact integrableOn_brillouinZone (((hc a b).const_smul I).const_smul _)
  · exact integrableOn_brillouinZone (continuous_finsetSum _ fun b _ ↦
      ((hc a b).const_smul I).const_smul _)

/-- **The integrated truncated product**: over the Brillouin zone, the coefficient of degree two
of `t ⋆ s` integrates to that of the pointwise product, for periodic smooth jets and
antisymmetric `θ`. -/
theorem integral_star_c₂ [CompleteSpace A] (hθ : ∀ a b, θ b a = -θ a b) {t s : Jet ι A}
    (ht : t.Smooth) (hs : s.Smooth) (htp : t.Periodic) (hsp : s.Periodic) :
    ∫ κ in brillouinZone ι, (star θ t s).c₂ κ =
      ∫ κ in brillouinZone ι, (t.c₀ κ * s.c₂ κ + t.c₁ κ * s.c₁ κ + t.c₂ κ * s.c₀ κ) := by
  obtain ⟨ht₀, ht₁, ht₂⟩ := ht
  obtain ⟨hs₀, hs₁, hs₂⟩ := hs
  rw [star_c₂_eq]
  have hP : Continuous fun κ ↦ t.c₀ κ * s.c₂ κ + t.c₁ κ * s.c₁ κ + t.c₂ κ * s.c₀ κ := by
    fun_prop
  rw [integral_add (integrableOn_brillouinZone (by fun_prop))
      (integrableOn_brillouinZone (contDiff_bidiff₂ ht₀ hs₀).continuous),
    integral_add (integrableOn_brillouinZone (by fun_prop))
      (integrableOn_brillouinZone (contDiff_bidiff₁ ht₁ hs₀).continuous),
    integral_add (integrableOn_brillouinZone hP)
      (integrableOn_brillouinZone (contDiff_bidiff₁ ht₀ hs₁).continuous),
    integral_bidiff₁ hθ ht₀ hs₁ htp.1 hsp.2.1, integral_bidiff₁ hθ ht₁ hs₀ htp.2.1 hsp.1,
    integral_bidiff₂ hθ ht₀ hs₀ htp.1 hsp.1, add_zero, add_zero, add_zero]

omit [Fintype ι] in
theorem Jet.Periodic.add {t s : Jet ι A} (ht : t.Periodic) (hs : s.Periodic) :
    (t + s).Periodic :=
  ⟨fun a κ ↦ by simp only [Jet.add_c₀, ht.1 a κ, hs.1 a κ],
    fun a κ ↦ by simp only [Jet.add_c₁, ht.2.1 a κ, hs.2.1 a κ],
    fun a κ ↦ by simp only [Jet.add_c₂, ht.2.2 a κ, hs.2.2 a κ]⟩

omit [Fintype ι] in
theorem Jet.Periodic.sub {t s : Jet ι A} (ht : t.Periodic) (hs : s.Periodic) :
    (t - s).Periodic :=
  ⟨fun a κ ↦ by simp only [Jet.sub_c₀, ht.1 a κ, hs.1 a κ],
    fun a κ ↦ by simp only [Jet.sub_c₁, ht.2.1 a κ, hs.2.1 a κ],
    fun a κ ↦ by simp only [Jet.sub_c₂, ht.2.2 a κ, hs.2.2 a κ]⟩

theorem Jet.Periodic.star {t s : Jet ι A} (ht : t.Periodic) (hs : s.Periodic) :
    (star θ t s).Periodic := by
  refine ⟨ht.1.mul hs.1, ?_, ?_⟩
  · rw [star_c₁_eq]
    exact fun a κ ↦ by
      simp only [ht.1 a κ, ht.2.1 a κ, hs.1 a κ, hs.2.1 a κ, (ht.1.bidiff₁ hs.1) a κ]
  · rw [star_c₂_eq]
    exact fun a κ ↦ by
      simp only [ht.1 a κ, ht.2.1 a κ, ht.2.2 a κ, hs.1 a κ, hs.2.1 a κ, hs.2.2 a κ,
        (ht.1.bidiff₁ hs.2.1) a κ, (ht.2.1.bidiff₁ hs.1) a κ, (ht.1.bidiff₂ hs.1) a κ]

theorem Jet.Periodic.starInv {a : Jet ι A} (ha : a.Periodic) : (starInv θ a).Periodic := by
  have h₀ : IsPeriodic (invC₀ a) := fun b κ ↦ by simp only [invC₀, ha.1 b κ]
  have h₁ : IsPeriodic (invC₁ θ a) := fun b κ ↦ by
    simp only [invC₁, h₀ b κ, ha.2.1 b κ, (ha.1.bidiff₁ h₀) b κ]
  refine ⟨h₀, h₁, fun b κ ↦ ?_⟩
  change invC₂ θ a _ = invC₂ θ a κ
  simp only [invC₂, h₀ b κ, h₁ b κ, ha.2.1 b κ, ha.2.2 b κ, (ha.1.bidiff₁ h₁) b κ,
    (ha.2.1.bidiff₁ h₀) b κ, (ha.1.bidiff₂ h₀) b κ]

end Integral

/-! ### The trace per cell of matrix symbols -/

section TraceCell

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {θ : ι → ι → ℝ}

/-- **The trace per cell** of a matrix symbol, `Tr_□ F = (2π)^{-d} ∫_{[-π,π]^ι} tr F(κ) dκ`. -/
noncomputable def traceCell (F : (ι → ℝ) → Matrix n n ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι, (F κ).trace

omit [DecidableEq ι] in
theorem integral_trace {F : (ι → ℝ) → Matrix n n ℂ} (hF : IntegrableOn F (brillouinZone ι)) :
    ∫ κ in brillouinZone ι, (F κ).trace = (∫ κ in brillouinZone ι, F κ).trace := by
  let L : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)
  exact L.integral_comp_comm hF

omit [DecidableEq ι] [DecidableEq n] in
theorem traceCell_add {F G : (ι → ℝ) → Matrix n n ℂ} (hF : Continuous F) (hG : Continuous G) :
    traceCell (fun κ ↦ F κ + G κ) = traceCell F + traceCell G := by
  unfold traceCell
  rw [← mul_add, ← integral_add]
  · simp only [Matrix.trace_add]
  · exact integrableOn_brillouinZone (hF.matrix_trace)
  · exact integrableOn_brillouinZone (hG.matrix_trace)

omit [DecidableEq ι] [DecidableEq n] in
theorem traceCell_sub {F G : (ι → ℝ) → Matrix n n ℂ} (hF : Continuous F) (hG : Continuous G) :
    traceCell (fun κ ↦ F κ - G κ) = traceCell F - traceCell G := by
  unfold traceCell
  rw [← mul_sub, ← integral_sub]
  · simp only [Matrix.trace_sub]
  · exact integrableOn_brillouinZone (hF.matrix_trace)
  · exact integrableOn_brillouinZone (hG.matrix_trace)

/-- **The trace per cell of a truncated product** is that of the pointwise product of its
coefficients, `Tr_□ (t ⋆ s)₂ = Tr_□ (t₀ s₂ + t₁ s₁ + t₂ s₀)`, for periodic smooth jets and
antisymmetric `θ`. -/
theorem traceCell_star_c₂ (hθ : ∀ a b, θ b a = -θ a b) {t s : Jet ι (Matrix n n ℂ)}
    (ht : t.Smooth) (hs : s.Smooth) (htp : t.Periodic) (hsp : s.Periodic) :
    traceCell (star θ t s).c₂ =
      traceCell fun κ ↦ t.c₀ κ * s.c₂ κ + t.c₁ κ * s.c₁ κ + t.c₂ κ * s.c₀ κ := by
  have hc : Continuous (star θ t s).c₂ := (ht.star hs).2.2.continuous
  have hP : Continuous fun κ ↦ t.c₀ κ * s.c₂ κ + t.c₁ κ * s.c₁ κ + t.c₂ κ * s.c₀ κ := by
    obtain ⟨ht₀, ht₁, ht₂⟩ := ht
    obtain ⟨hs₀, hs₁, hs₂⟩ := hs
    fun_prop
  simp only [traceCell]
  rw [integral_trace (integrableOn_brillouinZone hc),
    integral_trace (integrableOn_brillouinZone hP), integral_star_c₂ hθ ht hs htp hsp]

/-- **Cyclicity of the trace per cell**: `Tr_□ (t ⋆ s)₂ = Tr_□ (s ⋆ t)₂`. -/
theorem traceCell_star_comm (hθ : ∀ a b, θ b a = -θ a b) {t s : Jet ι (Matrix n n ℂ)}
    (ht : t.Smooth) (hs : s.Smooth) (htp : t.Periodic) (hsp : s.Periodic) :
    traceCell (star θ t s).c₂ = traceCell (star θ s t).c₂ := by
  rw [traceCell_star_c₂ hθ ht hs htp hsp, traceCell_star_c₂ hθ hs ht hsp htp]
  unfold traceCell
  congr 2
  funext κ
  simp only [Matrix.trace_add, Matrix.trace_mul_comm (t.c₀ κ), Matrix.trace_mul_comm (t.c₁ κ),
    Matrix.trace_mul_comm (t.c₂ κ)]
  ring

end TraceCell

/-! ### Weighted bounds on partial derivatives -/

section Bounds

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- `DerivBound w k N C Y`: the function `Y` and its iterated partial derivatives of order at most
`N` are bounded by `C w^k` pointwise, `w > 0` a weight. -/
def DerivBound (w : (ι → ℝ) → ℝ) (k : ℤ) : ℕ → ℝ → ((ι → ℝ) → A) → Prop
  | 0, C, Y => ∀ κ, ‖Y κ‖ ≤ C * w κ ^ k
  | N + 1, C, Y => (∀ κ, ‖Y κ‖ ≤ C * w κ ^ k) ∧ ∀ a, DerivBound w k N C (pderiv a Y)

variable {w : (ι → ℝ) → ℝ} {k k₁ k₂ : ℤ} {N : ℕ} {C C' D : ℝ} {Y Z : (ι → ℝ) → A}

omit [Fintype ι] in
theorem DerivBound.le (h : DerivBound w k N C Y) (κ : ι → ℝ) : ‖Y κ‖ ≤ C * w κ ^ k := by
  cases N with
  | zero => exact h κ
  | succ N => exact h.1 κ

omit [Fintype ι] in
theorem DerivBound.partial (h : DerivBound w k (N + 1) C Y) (a : ι) :
    DerivBound w k N C (pderiv a Y) :=
  h.2 a

omit [Fintype ι] in
theorem DerivBound.of_succ (h : DerivBound w k (N + 1) C Y) : DerivBound w k N C Y := by
  induction N generalizing Y with
  | zero => exact h.1
  | succ N ih => exact ⟨h.1, fun a ↦ ih (h.2 a)⟩

omit [Fintype ι] in
theorem DerivBound.of_le {M : ℕ} (h : DerivBound w k N C Y) (hMN : M ≤ N) :
    DerivBound w k M C Y := by
  induction N with
  | zero => obtain rfl : M = 0 := by omega
            exact h
  | succ N ih =>
    rcases Nat.lt_or_eq_of_le hMN with hlt | rfl
    · exact ih h.of_succ (by omega)
    · exact h

omit [Fintype ι] in
theorem DerivBound.nonneg (hw : ∀ κ, 0 < w κ) (h : DerivBound w k N C Y) : 0 ≤ C := by
  have h0 := (norm_nonneg (Y 0)).trans (h.le 0)
  exact nonneg_of_mul_nonneg_left h0 (zpow_pos (hw 0) k)

omit [Fintype ι] in
theorem DerivBound.mono (hw : ∀ κ, 0 < w κ) (h : DerivBound w k N C Y) (hC : C ≤ C') :
    DerivBound w k N C' Y := by
  induction N generalizing Y with
  | zero => exact fun κ ↦ (h κ).trans (by gcongr; exact (zpow_pos (hw κ) k).le)
  | succ N ih =>
    exact ⟨fun κ ↦ (h.1 κ).trans (by gcongr; exact (zpow_pos (hw κ) k).le),
      fun a ↦ ih (h.2 a)⟩

theorem DerivBound.add (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (h₁ : DerivBound w k N C Y)
    (h₂ : DerivBound w k N D Z) : DerivBound w k N (C + D) fun κ ↦ Y κ + Z κ := by
  induction N generalizing Y Z with
  | zero => exact fun κ ↦ (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h₁ κ) (h₂ κ))
  | succ N ih =>
    refine ⟨fun κ ↦ (norm_add_le _ _).trans
      (by rw [add_mul]; exact add_le_add (h₁.1 κ) (h₂.1 κ)), fun a ↦ ?_⟩
    have e : pderiv a (fun κ ↦ Y κ + Z κ) = fun κ ↦ pderiv a Y κ + pderiv a Z κ :=
      funext fun κ ↦ pderiv_add (differentiableAt_of_contDiff hY κ)
        (differentiableAt_of_contDiff hZ κ) a
    rw [e]
    exact ih (contDiff_pderiv hY a) (contDiff_pderiv hZ a) (h₁.2 a) (h₂.2 a)

theorem DerivBound.neg (hY : ContDiff ℝ ∞ Y) (h : DerivBound w k N C Y) :
    DerivBound w k N C fun κ ↦ -Y κ := by
  induction N generalizing Y with
  | zero => exact fun κ ↦ by rw [norm_neg]; exact h κ
  | succ N ih =>
    refine ⟨fun κ ↦ by rw [norm_neg]; exact h.1 κ, fun a ↦ ?_⟩
    have e : pderiv a (fun κ ↦ -Y κ) = fun κ ↦ -pderiv a Y κ :=
      funext fun κ ↦ pderiv_neg (differentiableAt_of_contDiff hY κ) a
    rw [e]
    exact ih (contDiff_pderiv hY a) (h.2 a)

theorem DerivBound.smul (hY : ContDiff ℝ ∞ Y) (h : DerivBound w k N C Y) (c : ℂ) :
    DerivBound w k N (‖c‖ * C) fun κ ↦ c • Y κ := by
  induction N generalizing Y with
  | zero =>
    exact fun κ ↦ (norm_smul_le _ _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h κ) (norm_nonneg c))
  | succ N ih =>
    refine ⟨fun κ ↦ (norm_smul_le _ _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.1 κ) (norm_nonneg c)), fun a ↦ ?_⟩
    have e : pderiv a (fun κ ↦ c • Y κ) = fun κ ↦ c • pderiv a Y κ :=
      funext fun κ ↦ pderiv_const_smul (differentiableAt_of_contDiff hY κ) c a
    rw [e]
    exact ih (contDiff_pderiv hY a) (h.2 a)

theorem DerivBound.sum {β : Type*} (s : Finset β) {Y : β → (ι → ℝ) → A} {C : β → ℝ}
    (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i)) (h : ∀ i ∈ s, DerivBound w k N (C i) (Y i)) :
    DerivBound w k N (∑ i ∈ s, C i) fun κ ↦ ∑ i ∈ s, Y i κ := by
  induction N generalizing Y with
  | zero =>
    exact fun κ ↦ (norm_sum_le _ _).trans
      (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i hi ↦ h i hi κ)
  | succ N ih =>
    refine ⟨fun κ ↦ (norm_sum_le _ _).trans
      (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i hi ↦ (h i hi).1 κ), fun a ↦ ?_⟩
    have e : pderiv a (fun κ ↦ ∑ i ∈ s, Y i κ) = fun κ ↦ ∑ i ∈ s, pderiv a (Y i) κ :=
      funext fun κ ↦ pderiv_sum s (fun i hi ↦ differentiableAt_of_contDiff (hY i hi) κ) a
    rw [e]
    exact ih (fun i hi ↦ contDiff_pderiv (hY i hi) a) fun i hi ↦ (h i hi).2 a

/-- **The Leibniz rule for weighted bounds**: weights multiply, constants multiply, with a
binomial factor `2^N`. -/
theorem DerivBound.mul (hw : ∀ κ, 0 < w κ) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    {k : ℤ} (hk : k₁ + k₂ = k) (h₁ : DerivBound w k₁ N C Y) (h₂ : DerivBound w k₂ N D Z) :
    DerivBound w k N (2 ^ N * (C * D)) fun κ ↦ Y κ * Z κ := by
  have base (U V : (ι → ℝ) → A) (κ : ι → ℝ) (h₁' : ‖U κ‖ ≤ C * w κ ^ k₁)
      (h₂' : ‖V κ‖ ≤ D * w κ ^ k₂) : ‖U κ * V κ‖ ≤ C * D * w κ ^ k := by
    calc ‖U κ * V κ‖ ≤ ‖U κ‖ * ‖V κ‖ := norm_mul_le _ _
      _ ≤ (C * w κ ^ k₁) * (D * w κ ^ k₂) :=
          mul_le_mul h₁' h₂' (norm_nonneg _) ((norm_nonneg _).trans h₁')
      _ = C * D * w κ ^ k := by rw [← hk, zpow_add₀ (hw κ).ne']; ring
  have hCD : 0 ≤ C * D := mul_nonneg (h₁.nonneg hw) (h₂.nonneg hw)
  induction N generalizing Y Z with
  | zero => exact fun κ ↦ by simpa using base Y Z κ (h₁ κ) (h₂ κ)
  | succ N ih =>
    refine ⟨fun κ ↦ (base Y Z κ (h₁.1 κ) (h₂.1 κ)).trans ?_, fun a ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hCD (one_le_pow₀ (by norm_num)))
        (zpow_pos (hw κ) k).le
    have e : pderiv a (fun κ ↦ Y κ * Z κ) = fun κ ↦ pderiv a Y κ * Z κ + Y κ * pderiv a Z κ :=
      funext fun κ ↦ pderiv_mul (differentiableAt_of_contDiff hY κ)
        (differentiableAt_of_contDiff hZ κ) a
    rw [e, pow_succ, mul_two, add_mul]
    exact DerivBound.add (by fun_prop) (by fun_prop)
      (ih (contDiff_pderiv hY a) hZ (h₁.2 a) h₂.of_succ)
      (ih hY (contDiff_pderiv hZ a) h₁.of_succ (h₂.2 a))

end Bounds

section JetBounds

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {θ : ι → ι → ℝ} {F : ℝ}
  {w : (ι → ℝ) → ℝ} {k k₁ k₂ : ℤ} {N : ℕ} {C D : ℝ}

omit [DecidableEq ι] in
theorem sum_sum_norm_le (hθ : ∀ a b, |θ a b| ≤ F) {X : ℝ} (hX : 0 ≤ X) :
    ∑ a, ∑ b, ‖(θ a b : ℂ)‖ * X ≤ (Fintype.card ι : ℝ) ^ 2 * F * X := by
  calc ∑ a, ∑ b, ‖(θ a b : ℂ)‖ * X ≤ ∑ _a : ι, ∑ _b : ι, F * X :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hθ a b) hX
    _ = (Fintype.card ι : ℝ) ^ 2 * F * X := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

omit [DecidableEq ι] in
theorem sum_sum_sum_sum_norm_le (hθ : ∀ a b, |θ a b| ≤ F) {X : ℝ} (hX : 0 ≤ X) :
    ∑ a, ∑ b, ∑ c, ∑ d, ‖((θ a b * θ c d : ℝ) : ℂ)‖ * X ≤
      (Fintype.card ι : ℝ) ^ 4 * F ^ 2 * X := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ‖((θ a b * θ c d : ℝ) : ℂ)‖ * X ≤
        ∑ _a : ι, ∑ _b : ι, ∑ _c : ι, ∑ _d : ι, F ^ 2 * X :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
          Finset.sum_le_sum fun d _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hθ a b) (hθ c d) (abs_nonneg _)
            ((abs_nonneg _).trans (hθ a b))) hX
    _ = (Fintype.card ι : ℝ) ^ 4 * F ^ 2 * X := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Bounds on `B₁(f, g)` from bounds on one more derivative of `f` and `g`. -/
theorem DerivBound.bidiff₁ (hw : ∀ κ, 0 < w κ) (hθ : ∀ a b, |θ a b| ≤ F) {f g : (ι → ℝ) → A}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hk : k₁ + k₂ = k)
    (h₁ : DerivBound w k₁ (N + 1) C f) (h₂ : DerivBound w k₂ (N + 1) D g) :
    DerivBound w k N ((Fintype.card ι : ℝ) ^ 2 * F * (2 ^ N * (C * D))) (bidiff₁ θ f g) := by
  have hX : 0 ≤ 2 ^ N * (C * D) :=
    mul_nonneg (by positivity) (mul_nonneg (h₁.nonneg hw) (h₂.nonneg hw))
  have e : MagneticSymbol.bidiff₁ θ f g =
      fun κ ↦ -(I • ∑ a, ∑ b, (θ a b : ℂ) • (pderiv a f κ * pderiv b g κ)) := rfl
  rw [e]
  refine ((DerivBound.smul (by fun_prop) (DerivBound.sum _ (fun a _ ↦ by fun_prop)
    fun a _ ↦ DerivBound.sum _ (fun b _ ↦ by fun_prop) fun b _ ↦
      (DerivBound.mul hw (contDiff_pderiv hf a) (contDiff_pderiv hg b) hk (h₁.partial a)
        (h₂.partial b)).smul (by fun_prop) (θ a b : ℂ)) I).neg (by fun_prop)).mono hw ?_
  rw [norm_I, one_mul]
  exact sum_sum_norm_le hθ hX

/-- Bounds on `B₂(f, g)` from bounds on two more derivatives of `f` and `g`. -/
theorem DerivBound.bidiff₂ (hw : ∀ κ, 0 < w κ) (hθ : ∀ a b, |θ a b| ≤ F) {f g : (ι → ℝ) → A}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hk : k₁ + k₂ = k)
    (h₁ : DerivBound w k₁ (N + 2) C f) (h₂ : DerivBound w k₂ (N + 2) D g) :
    DerivBound w k N ((Fintype.card ι : ℝ) ^ 4 * F ^ 2 * (2 ^ N * (C * D))) (bidiff₂ θ f g) := by
  have hX : 0 ≤ 2 ^ N * (C * D) :=
    mul_nonneg (by positivity) (mul_nonneg (h₁.nonneg hw) (h₂.nonneg hw))
  have e : MagneticSymbol.bidiff₂ θ f g =
      fun κ ↦ -((1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
        (pderiv c (pderiv a f) κ * pderiv d (pderiv b g) κ)) := rfl
  rw [e]
  refine ((DerivBound.smul (by fun_prop) (DerivBound.sum _ (fun a _ ↦ by fun_prop)
    fun a _ ↦ DerivBound.sum _ (fun b _ ↦ by fun_prop) fun b _ ↦
      DerivBound.sum _ (fun c _ ↦ by fun_prop) fun c _ ↦
      DerivBound.sum _ (fun d _ ↦ by fun_prop) fun d _ ↦
      (DerivBound.mul hw (contDiff_pderiv (contDiff_pderiv hf a) c)
        (contDiff_pderiv (contDiff_pderiv hg b) d) hk ((h₁.partial a).partial c)
        ((h₂.partial b).partial d)).smul (by fun_prop) ((θ a b * θ c d : ℝ) : ℂ))
      (1 / 2 : ℂ)).neg (by fun_prop)).mono hw ?_
  have h2 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  calc ‖(1 / 2 : ℂ)‖ * ∑ a, ∑ b, ∑ c, ∑ d, ‖((θ a b * θ c d : ℝ) : ℂ)‖ * (2 ^ N * (C * D))
      ≤ 1 * ((Fintype.card ι : ℝ) ^ 4 * F ^ 2 * (2 ^ N * (C * D))) :=
        mul_le_mul h2 (sum_sum_sum_sum_norm_le hθ hX)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) hX) zero_le_one
    _ = _ := one_mul _

/-- A jet is **bounded with weight `w^k` and constant `C`** at field strength `F`: its
coefficient of degree `j` and the partial derivatives of that coefficient of order at most
`2 - j` are bounded by `C F^j w^k`. -/
def Jet.Bounded (w : (ι → ℝ) → ℝ) (F : ℝ) (k : ℤ) (C : ℝ) (t : Jet ι A) : Prop :=
  DerivBound w k 2 C t.c₀ ∧ DerivBound w k 1 (C * F) t.c₁ ∧ DerivBound w k 0 (C * F ^ 2) t.c₂

/-- The constant `(2 + d²)²` of the truncated product in `d` dimensions. -/
noncomputable def starConst (d : ℝ) : ℝ :=
  (2 + d ^ 2) ^ 2

/-- **Bounded jets are closed under the truncated product**: weights multiply and constants
multiply, up to `starConst d`. -/
theorem Jet.Bounded.star (hw : ∀ κ, 0 < w κ) (hF : 0 ≤ F) (hθ : ∀ a b, |θ a b| ≤ F)
    {t s : Jet ι A} (ht : t.Smooth) (hs : s.Smooth) (hk : k₁ + k₂ = k)
    (h₁ : t.Bounded w F k₁ C) (h₂ : s.Bounded w F k₂ D) :
    (star θ t s).Bounded w F k (starConst (Fintype.card ι) * (C * D)) := by
  obtain ⟨ht₀, ht₁, ht₂⟩ := ht
  obtain ⟨hs₀, hs₁, hs₂⟩ := hs
  obtain ⟨b₀, b₁, b₂⟩ := h₁
  obtain ⟨e₀, e₁, e₂⟩ := h₂
  have hCD : 0 ≤ C * D := mul_nonneg (b₀.nonneg hw) (e₀.nonneg hw)
  set d := (Fintype.card ι : ℝ)
  have hK : starConst d = (2 + d ^ 2) ^ 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (DerivBound.mul hw ht₀ hs₀ hk b₀ e₀).mono hw ?_
    rw [hK]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d]) hCD
  · rw [star_c₁_eq]
    refine (DerivBound.add (by fun_prop) (contDiff_bidiff₁ ht₀ hs₀)
      (DerivBound.add (by fun_prop) (by fun_prop) (DerivBound.mul hw ht₀ hs₁ hk b₀.of_succ e₁)
        (DerivBound.mul hw ht₁ hs₀ hk b₁ e₀.of_succ))
      (DerivBound.bidiff₁ hw hθ ht₀ hs₀ hk b₀ e₀)).mono hw ?_
    have e₁ : 2 ^ 1 * (C * (D * F)) + 2 ^ 1 * (C * F * D) + d ^ 2 * F * (2 ^ 1 * (C * D)) =
        (4 + 2 * d ^ 2) * (C * D * F) := by ring
    have e₂ : starConst d * (C * D) * F = (2 + d ^ 2) ^ 2 * (C * D * F) := by rw [hK]; ring
    rw [e₁, e₂]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d]) (mul_nonneg hCD hF)
  · rw [star_c₂_eq]
    refine (DerivBound.add (by fun_prop) (contDiff_bidiff₂ ht₀ hs₀)
      (DerivBound.add (by fun_prop) (contDiff_bidiff₁ ht₁ hs₀)
        (DerivBound.add (by fun_prop) (contDiff_bidiff₁ ht₀ hs₁)
          (DerivBound.add (by fun_prop) (by fun_prop)
            (DerivBound.add (by fun_prop) (by fun_prop)
              (DerivBound.mul hw ht₀ hs₂ hk (b₀.of_le (by norm_num)) e₂)
              (DerivBound.mul hw ht₁ hs₁ hk (b₁.of_le (by norm_num)) (e₁.of_le (by norm_num))))
            (DerivBound.mul hw ht₂ hs₀ hk b₂ (e₀.of_le (by norm_num))))
          (DerivBound.bidiff₁ hw hθ ht₀ hs₁ hk b₀.of_succ e₁))
        (DerivBound.bidiff₁ hw hθ ht₁ hs₀ hk b₁ e₀.of_succ))
      (DerivBound.bidiff₂ (N := 0) hw hθ ht₀ hs₀ hk b₀ e₀)).mono hw ?_
    have e₁ : 2 ^ 0 * (C * (D * F ^ 2)) + 2 ^ 0 * (C * F * (D * F)) + 2 ^ 0 * (C * F ^ 2 * D) +
        d ^ 2 * F * (2 ^ 0 * (C * (D * F))) + d ^ 2 * F * (2 ^ 0 * (C * F * D)) +
        d ^ 4 * F ^ 2 * (2 ^ 0 * (C * D)) = (3 + 2 * d ^ 2 + d ^ 4) * (C * D * F ^ 2) := by ring
    have e₂ : starConst d * (C * D) * F ^ 2 = (2 + d ^ 2) ^ 2 * (C * D * F ^ 2) := by
      rw [hK]; ring
    rw [e₁, e₂]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d]) (mul_nonneg hCD (sq_nonneg F))

theorem Jet.Bounded.add {t s : Jet ι A} (ht : t.Smooth) (hs : s.Smooth)
    (h₁ : t.Bounded w F k C) (h₂ : s.Bounded w F k D) : (t + s).Bounded w F k (C + D) := by
  refine ⟨DerivBound.add ht.1 hs.1 h₁.1 h₂.1, ?_, ?_⟩
  · rw [add_mul]
    exact DerivBound.add ht.2.1 hs.2.1 h₁.2.1 h₂.2.1
  · rw [add_mul]
    exact DerivBound.add ht.2.2 hs.2.2 h₁.2.2 h₂.2.2

/-- The constant `4 c (1 + c C)³` bounding `a₀⁻¹` and its partial derivatives of order at most
two, when `‖a₀⁻¹‖ ≤ c w⁻¹` and the derivatives of `a₀` are bounded by `C w`. -/
noncomputable def invConst₀ (c C : ℝ) : ℝ :=
  4 * c * (1 + c * C) ^ 3

/-- The constant `4 (1 + d²)² c' (1 + C c')²`, `c' = invConst₀ c C`, of the `⋆`-inverse. -/
noncomputable def invConst (d c C : ℝ) : ℝ :=
  4 * (1 + d ^ 2) ^ 2 * invConst₀ c C * (1 + C * invConst₀ c C) ^ 2

/-- Bounds on `a₀⁻¹` and its partial derivatives of order at most two, from `‖a₀⁻¹‖ ≤ c w⁻¹`
and bounds `C w` on the derivatives of `a₀`, through `∂ a₀⁻¹ = -a₀⁻¹ (∂a₀) a₀⁻¹`. -/
theorem derivBound_invC₀ [CompleteSpace A] (hw : ∀ κ, 0 < w κ) {a : Jet ι A}
    (ha : ContDiff ℝ ∞ a.c₀) (hu : ∀ κ, IsUnit (a.c₀ κ)) {c Ca : ℝ}
    (hinv : DerivBound w (-1) 0 c (invC₀ a)) (ha₀ : DerivBound w 1 2 Ca a.c₀) :
    DerivBound w (-1) 2 (invConst₀ c Ca) (invC₀ a) := by
  have hg : ContDiff ℝ ∞ (invC₀ a) := contDiff_invC₀ ha hu
  have hd (b : ι) :
      pderiv b (invC₀ a) = fun κ ↦ -(invC₀ a κ * pderiv b a.c₀ κ * invC₀ a κ) :=
    funext fun κ ↦ pderiv_inverse (differentiableAt_of_contDiff ha κ) (hu κ) b
  have hc : 0 ≤ c := hinv.nonneg hw
  have hCa : 0 ≤ Ca := ha₀.nonneg hw
  have hk₁ : (-1 : ℤ) + 1 = 0 := by norm_num
  have hk₂ : (0 : ℤ) + -1 = -1 := by norm_num
  have h1 (b : ι) : DerivBound w (-1) 0 (c * Ca * c) (pderiv b (invC₀ a)) := by
    rw [hd]
    refine ((DerivBound.mul (N := 0) hw (by fun_prop) hg hk₂
      (DerivBound.mul (N := 0) hw hg (contDiff_pderiv ha b) hk₁ hinv
        ((ha₀.partial b).of_le (by norm_num))) hinv).neg (by fun_prop)).mono hw (le_of_eq ?_)
    ring
  set c₁ := c + c * Ca * c with hc₁
  have hcc₁ : c ≤ c₁ := le_add_of_nonneg_right (by positivity)
  have g1 : DerivBound w (-1) 1 c₁ (invC₀ a) :=
    ⟨(hinv.mono hw hcc₁).le, fun b ↦ (h1 b).mono hw (le_add_of_nonneg_left hc)⟩
  have h2 (b : ι) : DerivBound w (-1) 1 (4 * (c₁ * Ca * c₁)) (pderiv b (invC₀ a)) := by
    rw [hd]
    refine ((DerivBound.mul (N := 1) hw (by fun_prop) hg hk₂
      (DerivBound.mul (N := 1) hw hg (contDiff_pderiv ha b) hk₁ g1 (ha₀.partial b)) g1).neg
        (by fun_prop)).mono hw (le_of_eq ?_)
    ring
  have g2 : DerivBound w (-1) 2 (c + 4 * (c₁ * Ca * c₁)) (invC₀ a) :=
    ⟨(hinv.mono hw (le_add_of_nonneg_right (by positivity))).le,
      fun b ↦ (h2 b).mono hw (le_add_of_nonneg_left hc)⟩
  refine g2.mono hw ?_
  have hu' : 0 ≤ c * Ca := mul_nonneg hc hCa
  have e : c + 4 * (c₁ * Ca * c₁) = c * (1 + 4 * (c * Ca) * (1 + c * Ca) ^ 2) := by
    rw [hc₁]; ring
  rw [e, invConst₀]
  have : 1 + 4 * (c * Ca) * (1 + c * Ca) ^ 2 ≤ 4 * (1 + c * Ca) ^ 3 := by
    nlinarith [sq_nonneg (1 + c * Ca), mul_nonneg hu' (sq_nonneg (1 + c * Ca))]
  nlinarith [mul_le_mul_of_nonneg_left this hc]

/-- **The `⋆`-inverse of a bounded jet is bounded**: if `‖a₀⁻¹‖ ≤ c w⁻¹` and `a` is bounded with
weight `w` and constant `C`, then `a⁻¹` is bounded with weight `w⁻¹` and constant
`invConst d c C`. -/
theorem Jet.Bounded.starInv [CompleteSpace A] (hw : ∀ κ, 0 < w κ) (hF : 0 ≤ F)
    (hθ : ∀ a b, |θ a b| ≤ F) {a : Jet ι A} (ha : a.Smooth) (hu : ∀ κ, IsUnit (a.c₀ κ))
    {c Ca : ℝ} (hinv : DerivBound w (-1) 0 c (invC₀ a)) (hb : a.Bounded w F 1 Ca) :
    (starInv θ a).Bounded w F (-1) (invConst (Fintype.card ι) c Ca) := by
  obtain ⟨ha₀, ha₁, ha₂⟩ := ha
  obtain ⟨b₀, b₁, b₂⟩ := hb
  have g0 := derivBound_invC₀ hw ha₀ hu hinv b₀
  set c' := invConst₀ c Ca with hc'
  have hg0 : ContDiff ℝ ∞ (invC₀ a) := contDiff_invC₀ ha₀ hu
  have hg1 : ContDiff ℝ ∞ (invC₁ θ a) := (Jet.Smooth.starInv ⟨ha₀, ha₁, ha₂⟩ hu).2.1
  have hc : 0 ≤ c' := g0.nonneg hw
  have hCa : 0 ≤ Ca := b₀.nonneg hw
  set d := (Fintype.card ι : ℝ)
  set v := Ca * c' with hv
  have hvn : 0 ≤ v := mul_nonneg hCa hc
  have hk₁ : (1 : ℤ) + -1 = 0 := by norm_num
  have hk₂ : (-1 : ℤ) + 0 = -1 := by norm_num
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  set G₁ := 4 * (1 + d ^ 2) * (Ca * c' * c') with hG₁
  have g1 : DerivBound w (-1) 1 (G₁ * F) (invC₁ θ a) := by
    have e : invC₁ θ a = fun κ ↦ -(invC₀ a κ * (a.c₁ κ * invC₀ a κ +
        bidiff₁ θ a.c₀ (invC₀ a) κ)) := rfl
    rw [e]
    refine ((DerivBound.mul hw hg0 (by fun_prop) hk₂ g0.of_succ
      (DerivBound.add (by fun_prop) (contDiff_bidiff₁ ha₀ hg0)
        (DerivBound.mul hw ha₁ hg0 hk₁ b₁ g0.of_succ)
        (DerivBound.bidiff₁ hw hθ ha₀ hg0 hk₁ b₀ g0))).neg (by fun_prop)).mono hw
      (le_of_eq ?_)
    rw [hG₁]
    ring
  have g2 : DerivBound w (-1) 0 (c' * (4 * (1 + d ^ 2) ^ 2 * v ^ 2 +
      (1 + d ^ 2 + d ^ 4) * v) * F ^ 2) (invC₂ θ a) := by
    have e : invC₂ θ a = fun κ ↦ -(invC₀ a κ * (a.c₁ κ * invC₁ θ a κ + a.c₂ κ * invC₀ a κ +
        bidiff₁ θ a.c₀ (invC₁ θ a) κ + bidiff₁ θ a.c₁ (invC₀ a) κ +
        bidiff₂ θ a.c₀ (invC₀ a) κ)) := rfl
    rw [e]
    refine ((DerivBound.mul (N := 0) hw hg0 (by fun_prop) hk₂ (g0.of_le (by norm_num))
      (DerivBound.add (by fun_prop) (contDiff_bidiff₂ ha₀ hg0)
        (DerivBound.add (by fun_prop) (contDiff_bidiff₁ ha₁ hg0)
          (DerivBound.add (by fun_prop) (contDiff_bidiff₁ ha₀ hg1)
            (DerivBound.add (by fun_prop) (by fun_prop)
              (DerivBound.mul hw ha₁ hg1 hk₁ (b₁.of_le (by norm_num)) (g1.of_le (by norm_num)))
              (DerivBound.mul hw ha₂ hg0 hk₁ b₂ (g0.of_le (by norm_num))))
            (DerivBound.bidiff₁ (N := 0) hw hθ ha₀ hg1 hk₁ b₀.of_succ g1))
          (DerivBound.bidiff₁ (N := 0) hw hθ ha₁ hg0 hk₁ b₁ g0.of_succ))
        (DerivBound.bidiff₂ (N := 0) hw hθ ha₀ hg0 hk₁ b₀ g0))).neg (by fun_prop)).mono hw
      (le_of_eq ?_)
    rw [hv, hG₁]
    ring
  have hCG : invConst d c Ca = 4 * (1 + d ^ 2) ^ 2 * c' * (1 + v) ^ 2 := by
    rw [invConst, hv]
  have hA : 1 ≤ (1 + d ^ 2) ^ 2 := one_le_pow₀ (by linarith)
  have hB : 1 ≤ (1 + v) ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨g0.mono hw ?_, g1.mono hw ?_, g2.mono hw ?_⟩
  · rw [hCG]
    nlinarith [mul_le_mul hA hB zero_le_one (by positivity)]
  · rw [hCG, hG₁]
    refine mul_le_mul_of_nonneg_right ?_ hF
    have : (1 + d ^ 2) * v ≤ (1 + d ^ 2) ^ 2 * (1 + v) ^ 2 := by
      nlinarith [mul_le_mul hA hB zero_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  · rw [hCG]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg F)
    have h4 : 1 + d ^ 2 + d ^ 4 ≤ (1 + d ^ 2) ^ 2 := by nlinarith
    have : 4 * (1 + d ^ 2) ^ 2 * v ^ 2 + (1 + d ^ 2 + d ^ 4) * v ≤
        4 * (1 + d ^ 2) ^ 2 * (1 + v) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h4 hvn, sq_nonneg (1 + d ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left this hc]

end JetBounds

end MagneticSymbol

/-! ### Coercive matrices and the trace norm -/

section MatrixNorms

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The inverse of a coercive matrix**: if `c ‖v‖² ≤ re ⟨v, A v⟩` with `c > 0`, then
`‖A⁻¹‖ ≤ c⁻¹` in the `L²` operator norm (`A` is invertible by
`Matrix.isUnit_of_mul_re_dotProduct_le`). -/
theorem norm_ringInverse_le_of_mul_re_dotProduct_le {A : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : n → ℂ, c * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :
    ‖Ring.inverse A‖ ≤ c⁻¹ := by
  rw [← nonsing_inv_eq_ringInverse]
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (inv_nonneg.2 hc.le) fun v ↦ ?_
  have h := re_star_dotProduct_inv_mulVec_le hc hA v
  rwa [re_star_dotProduct_self, re_star_dotProduct_self] at h

/-- The **trace norm** `‖M‖₁ = tr |M|` of a square matrix: the Schatten `1`-norm of `M` acting on
Euclidean space. -/
noncomputable def traceNorm (M : Matrix n n ℂ) : ℝ :=
  (toEuclideanLin M).schattenNorm 1

theorem traceNorm_nonneg (M : Matrix n n ℂ) : 0 ≤ traceNorm M :=
  LinearMap.schattenNorm_nonneg _

theorem trace_toEuclideanLin (M : Matrix n n ℂ) :
    LinearMap.trace ℂ _ (toEuclideanLin M) = M.trace := by
  rw [toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]

/-- **Hölder's inequality for the trace**: `|tr (X Y)| ≤ ‖X‖₁ ‖Y‖`. -/
theorem norm_trace_mul_le_traceNorm_mul (X Y : Matrix n n ℂ) :
    ‖(X * Y).trace‖ ≤ traceNorm X * ‖Y‖ := by
  rw [← trace_toEuclideanLin, ← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]
  refine (LinearMap.norm_trace_le_schattenNorm_one _).trans ?_
  exact LinearMap.schattenNorm_comp_le_mul_norm one_pos _ _

theorem traceNorm_neg (X : Matrix n n ℂ) : traceNorm (-X) = traceNorm X := by
  have e : toEuclideanLin (-X) = (-1 : ℂ) • toEuclideanLin X := by
    rw [map_neg, neg_one_smul]
  unfold traceNorm
  rw [e, LinearMap.schattenNorm_smul _ one_pos, norm_neg, norm_one, one_mul]

/-- **Minkowski's inequality for the trace norm**: `‖X - Y‖₁ ≤ ‖X‖₁ + ‖Y‖₁`. -/
theorem traceNorm_sub_le (X Y : Matrix n n ℂ) :
    traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  have e : toEuclideanLin (X - Y) = toEuclideanLin X + (-1 : ℂ) • toEuclideanLin Y := by
    rw [map_sub, neg_one_smul, sub_eq_add_neg]
  unfold traceNorm
  rw [e]
  refine (LinearMap.schattenNorm_add_le le_rfl _ _).trans ?_
  rw [LinearMap.schattenNorm_smul _ one_pos, norm_neg, norm_one, one_mul]

/-- `‖M‖₁ ≤ n ‖M‖`. -/
theorem traceNorm_le_card_mul_norm (M : Matrix n n ℂ) :
    traceNorm M ≤ Fintype.card n * ‖M‖ := by
  unfold traceNorm
  set T := toEuclideanLin M
  have hN : Module.finrank ℂ (LinearMap.range T) ≤ Fintype.card n :=
    (Submodule.finrank_le _).trans (by simp)
  rw [LinearMap.schattenNorm_eq_sum_range _ one_ne_zero hN]
  simp only [Real.rpow_one, inv_one]
  have hs (i : ℕ) : T.singularValues i ≤ ‖M‖ :=
    T.singularValues_le_of_forall (norm_nonneg M)
      (fun x ↦ (LinearMap.toContinuousLinearMap T).le_opNorm x) i
  calc ∑ i ∈ Finset.range (Fintype.card n), T.singularValues i
      ≤ ∑ _i ∈ Finset.range (Fintype.card n), ‖M‖ := Finset.sum_le_sum fun i _ ↦ hs i
    _ = Fintype.card n * ‖M‖ := by simp

/-- The trace norm is (`n`-Lipschitz, hence) continuous. -/
theorem continuous_traceNorm {α : Type*} [TopologicalSpace α] {F : α → Matrix n n ℂ}
    (hF : Continuous F) : Continuous fun x ↦ traceNorm (F x) := by
  have hL : LipschitzWith (Fintype.card n : NNReal) (traceNorm (n := n)) := by
    refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
    refine (abs_le.2 ⟨?_, ?_⟩).trans (traceNorm_le_card_mul_norm (X - Y))
    · have h := traceNorm_sub_le (Y - X) (-X)
      rw [sub_neg_eq_add, sub_add_cancel, traceNorm_neg, ← neg_sub, traceNorm_neg] at h
      linarith
    · have h := traceNorm_sub_le (X - Y) (-Y)
      rw [sub_neg_eq_add, sub_add_cancel, traceNorm_neg] at h
      linarith
  exact hL.continuous.comp hF

end Matrix

end MatrixNorms

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The change of infrared regulator -/

section Regulator

open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {θ : ι → ι → ℝ}

/-- **The regulated half-trace** `τ[W] = ½ Tr_□ ((H + W)⁻¹ ⋆ O)₂`: the coefficient of degree two
of the trace per cell of the `⋆`-resolvent of `H + W` against `O`. -/
noncomputable def regulatedTrace (θ : ι → ι → ℝ) (H O W : Jet ι (Matrix n n ℂ)) : ℂ :=
  (1 / 2 : ℂ) * traceCell (star θ (starInv θ (H + W)) O).c₂

/-- **The change of regulator as one trace.** For periodic smooth jets, antisymmetric `θ` and
pointwise invertible `H + W₀`, `H + W₁`,
`τ[W₁] - τ[W₀] = ½ Tr_□ ((W₀ - W₁) ⋆ X)₂ = ½ Tr_□ (Ẇ₀ X₂ + Ẇ₁ X₁ + Ẇ₂ X₀)` with
`X = ((H + W₀)⁻¹ ⋆ O) ⋆ (H + W₁)⁻¹` and `Ẇ = W₀ - W₁`: the resolvent identity, associativity,
and the cyclicity and pointwise form of the trace per cell of a truncated product. -/
theorem regulatedTrace_sub_eq (hθ : ∀ a b, θ b a = -θ a b) {H O W₀ W₁ : Jet ι (Matrix n n ℂ)}
    (hHs : H.Smooth) (hOs : O.Smooth) (hW₀s : W₀.Smooth) (hW₁s : W₁.Smooth)
    (hHp : H.Periodic) (hOp : O.Periodic) (hW₀p : W₀.Periodic) (hW₁p : W₁.Periodic)
    (hu₀ : ∀ κ, IsUnit (H.c₀ κ + W₀.c₀ κ)) (hu₁ : ∀ κ, IsUnit (H.c₀ κ + W₁.c₀ κ)) :
    regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀ = (1 / 2 : ℂ) * traceCell fun κ ↦
      (W₀.c₀ κ - W₁.c₀ κ) * (star θ (star θ (starInv θ (H + W₀)) O) (starInv θ (H + W₁))).c₂ κ +
      (W₀.c₁ κ - W₁.c₁ κ) * (star θ (star θ (starInv θ (H + W₀)) O) (starInv θ (H + W₁))).c₁ κ +
      (W₀.c₂ κ - W₁.c₂ κ) * (star θ (star θ (starInv θ (H + W₀)) O) (starInv θ (H + W₁))).c₀ κ
      := by
  set a₀ := H + W₀
  set a₁ := H + W₁
  have ha₀ : a₀.Smooth := hHs.add hW₀s
  have ha₁ : a₁.Smooth := hHs.add hW₁s
  have hp₀ : a₀.Periodic := hHp.add hW₀p
  have hp₁ : a₁.Periodic := hHp.add hW₁p
  set G₀ := starInv θ a₀
  set G₁ := starInv θ a₁
  have hG₀ : G₀.Smooth := ha₀.starInv hu₀
  have hG₁ : G₁.Smooth := ha₁.starInv hu₁
  have hq₀ : G₀.Periodic := hp₀.starInv
  have hq₁ : G₁.Periodic := hp₁.starInv
  have hD : (a₀ - a₁).Smooth := ha₀.sub ha₁
  have hDp : (a₀ - a₁).Periodic := hp₀.sub hp₁
  calc regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀
      = (1 / 2 : ℂ) * (traceCell (star θ G₁ O).c₂ - traceCell (star θ G₀ O).c₂) := by
        simp only [regulatedTrace]
        ring
    _ = (1 / 2 : ℂ) * traceCell (star θ (G₁ - G₀) O).c₂ := by
        rw [sub_star hG₁ hG₀]
        congr 1
        exact (traceCell_sub (hG₁.star hOs).2.2.continuous (hG₀.star hOs).2.2.continuous).symm
    _ = (1 / 2 : ℂ) * traceCell (star θ G₁ (star θ (a₀ - a₁) (star θ G₀ O))).c₂ := by
        rw [starInv_sub_starInv ha₀ ha₁ hu₀ hu₁, star_assoc (hG₁.star hD) hG₀ hOs,
          star_assoc hG₁ hD (hG₀.star hOs)]
    _ = (1 / 2 : ℂ) * traceCell (star θ (a₀ - a₁) (star θ (star θ G₀ O) G₁)).c₂ := by
        rw [traceCell_star_comm hθ hG₁ (hD.star (hG₀.star hOs)) hq₁
          (hDp.star (hq₀.star hOp)), star_assoc hD (hG₀.star hOs) hG₁]
    _ = _ := by
        rw [traceCell_star_c₂ hθ hD ((hG₀.star hOs).star hG₁) hDp ((hq₀.star hOp).star hq₁)]
        congr 2
        funext κ
        simp only [a₀, a₁, Jet.sub_c₀, Jet.sub_c₁, Jet.sub_c₂, Jet.add_c₀, Jet.add_c₁,
          Jet.add_c₂, add_sub_add_left_eq_sub]

omit [DecidableEq ι] in
/-- One term of the change of regulator: `|Tr_□ (D X)| ≤ M (2π)^{-d} ∫ ‖D‖₁ / w` when
`‖X‖ ≤ M w⁻¹` pointwise. -/
theorem norm_traceCell_mul_le {D X : (ι → ℝ) → Matrix n n ℂ} (hD : Continuous D)
    {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (hwc : Continuous w) {M : ℝ}
    (hXb : ∀ κ, ‖X κ‖ ≤ M * w κ ^ (-1 : ℤ)) :
    ‖traceCell fun κ ↦ D κ * X κ‖ ≤
      M * (((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
        ∫ κ in brillouinZone ι, Matrix.traceNorm (D κ) / w κ) := by
  have hg : Continuous fun κ ↦ Matrix.traceNorm (D κ) / w κ :=
    (Matrix.continuous_traceNorm hD).div hwc fun κ ↦ (hw κ).ne'
  have h1 : ‖∫ κ in brillouinZone ι, (D κ * X κ).trace‖ ≤
      ∫ κ in brillouinZone ι, M * (Matrix.traceNorm (D κ) / w κ) := by
    refine norm_integral_le_of_norm_le (integrableOn_brillouinZone (hg.const_mul M))
      (Filter.Eventually.of_forall fun κ ↦ (Matrix.norm_trace_mul_le_traceNorm_mul _ _).trans ?_)
    calc Matrix.traceNorm (D κ) * ‖X κ‖ ≤ Matrix.traceNorm (D κ) * (M * w κ ^ (-1 : ℤ)) :=
          mul_le_mul_of_nonneg_left (hXb κ) (Matrix.traceNorm_nonneg _)
      _ = M * (Matrix.traceNorm (D κ) / w κ) := by rw [zpow_neg_one]; ring
  rw [integral_const_mul] at h1
  have hc : ‖((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹‖ = ((2 * Real.pi) ^ Fintype.card ι)⁻¹ := by
    rw [norm_inv, norm_pow, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  unfold traceCell
  rw [norm_mul, hc]
  calc ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ‖∫ κ in brillouinZone ι, (D κ * X κ).trace‖
      ≤ ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
          (M * ∫ κ in brillouinZone ι, Matrix.traceNorm (D κ) / w κ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

omit [DecidableEq ι] in
theorem integral_traceNorm_sub_div_le {U V : (ι → ℝ) → Matrix n n ℂ} (hU : Continuous U)
    (hV : Continuous V) {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (hwc : Continuous w) :
    ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
        ∫ κ in brillouinZone ι, Matrix.traceNorm (U κ - V κ) / w κ ≤
      ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * (∫ κ in brillouinZone ι, Matrix.traceNorm (U κ) / w κ) +
        ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
          ∫ κ in brillouinZone ι, Matrix.traceNorm (V κ) / w κ := by
  have hd (F : (ι → ℝ) → Matrix n n ℂ) (hF : Continuous F) :
      IntegrableOn (fun κ ↦ Matrix.traceNorm (F κ) / w κ) (brillouinZone ι) :=
    integrableOn_brillouinZone ((Matrix.continuous_traceNorm hF).div hwc fun κ ↦ (hw κ).ne')
  rw [← mul_add, ← integral_add (hd U hU) (hd V hV)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono (hd _ (hU.sub hV))
    ((hd U hU).add (hd V hV)) fun κ ↦ ?_) (by positivity)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Matrix.traceNorm_sub_le _ _) (hw κ).le

/-- An **admissible infrared family** `W` for the background `H`, with constants
`(γ, C_v, C₁)` at field strength `F` and weight `w = 1 + ε` (`J² = w`):
(a1) `H₀ + W₀ ≥ γ w` (`γ w ‖v‖² ≤ re ⟪v, (H₀ + W₀) v⟫`); (a2) `W` is bounded with weight `w`
and constant `C_v`; (a3) the trace norms per cell `(2π)^{-d} ∫ ‖W_j‖₁ / w` are at most
`C₁ F^j`. -/
structure IsAdmissible (w : (ι → ℝ) → ℝ) (F γ Cv C₁ : ℝ) (H W : Jet ι (Matrix n n ℂ)) :
    Prop where
  coercive : ∀ κ (v : n → ℂ),
    γ * w κ * RCLike.re (Star.star v ⬝ᵥ v) ≤
      RCLike.re (Star.star v ⬝ᵥ ((H.c₀ κ + W.c₀ κ) *ᵥ v))
  bounded : W.Bounded w F 1 Cv
  traceNorm_c₀ : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
    ∫ κ in brillouinZone ι, Matrix.traceNorm (W.c₀ κ) / w κ ≤ C₁
  traceNorm_c₁ : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
    ∫ κ in brillouinZone ι, Matrix.traceNorm (W.c₁ κ) / w κ ≤ C₁ * F
  traceNorm_c₂ : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
    ∫ κ in brillouinZone ι, Matrix.traceNorm (W.c₂ κ) / w κ ≤ C₁ * F ^ 2

/-- The constant `C_local = 3 C₁ C_H (2 + d²)⁴ invConst(d, γ⁻¹, C_H + C_v)²` of the change of
infrared regulator. -/
noncomputable def regulatorConst (d γ Cv C₁ CH : ℝ) : ℝ :=
  3 * C₁ * CH * starConst d ^ 2 * invConst d γ⁻¹ (CH + Cv) ^ 2

theorem IsAdmissible.isUnit_and_derivBound {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ)
    {F γ Cv C₁ : ℝ} (hγ : 0 < γ) {H W : Jet ι (Matrix n n ℂ)}
    (hW : IsAdmissible w F γ Cv C₁ H W) :
    (∀ κ, IsUnit ((H + W).c₀ κ)) ∧ DerivBound w (-1) 0 γ⁻¹ (invC₀ (H + W)) := by
  refine ⟨fun κ ↦ Matrix.isUnit_of_mul_re_dotProduct_le (mul_pos hγ (hw κ)) (hW.coercive κ),
    fun κ ↦ ?_⟩
  change ‖Ring.inverse (H.c₀ κ + W.c₀ κ)‖ ≤ γ⁻¹ * w κ ^ (-1 : ℤ)
  rw [zpow_neg_one, ← mul_inv]
  exact Matrix.norm_ringInverse_le_of_mul_re_dotProduct_le (mul_pos hγ (hw κ)) (hW.coercive κ)

/-- **Change of infrared regulator at bounded cost.** Let `θ` be antisymmetric with
`|θ_{ab}| ≤ F`, `w > 0` a continuous weight, and `H`, `O`, `W₀`, `W₁` periodic smooth jets of
matrix symbols with `H` bounded with weight `w` and constant `C_H`, `O` with constant `C_H h`, and
`W₀`, `W₁` admissible with the same constants `(γ, C_v, C₁)`. Then
`|τ[W₁] - τ[W₀]| ≤ C_local h F²`, `C_local = regulatorConst d γ C_v C₁ C_H`,
independently of the fibre dimension `n` and of the weight. -/
theorem norm_regulatedTrace_sub_le (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ} (hF : 0 ≤ F)
    (hθF : ∀ a b, |θ a b| ≤ F) {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (hwc : Continuous w)
    {H O W₀ W₁ : Jet ι (Matrix n n ℂ)} (hHs : H.Smooth) (hOs : O.Smooth) (hW₀s : W₀.Smooth)
    (hW₁s : W₁.Smooth) (hHp : H.Periodic) (hOp : O.Periodic) (hW₀p : W₀.Periodic)
    (hW₁p : W₁.Periodic) {γ Cv C₁ CH h : ℝ} (hγ : 0 < γ) (hH : H.Bounded w F 1 CH)
    (hO : O.Bounded w F 1 (CH * h)) (hW₀ : IsAdmissible w F γ Cv C₁ H W₀)
    (hW₁ : IsAdmissible w F γ Cv C₁ H W₁) :
    ‖regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀‖ ≤
      regulatorConst (Fintype.card ι) γ Cv C₁ CH * h * F ^ 2 := by
  obtain ⟨hu₀, hi₀⟩ := hW₀.isUnit_and_derivBound hw hγ
  obtain ⟨hu₁, hi₁⟩ := hW₁.isUnit_and_derivBound hw hγ
  rw [regulatedTrace_sub_eq hθ hHs hOs hW₀s hW₁s hHp hOp hW₀p hW₁p hu₀ hu₁]
  set d := (Fintype.card ι : ℝ)
  set K := starConst d
  set CG := invConst d γ⁻¹ (CH + Cv)
  have ha₀ : (H + W₀).Smooth := hHs.add hW₀s
  have ha₁ : (H + W₁).Smooth := hHs.add hW₁s
  have hG₀ : (starInv θ (H + W₀)).Smooth := ha₀.starInv hu₀
  have hG₁ : (starInv θ (H + W₁)).Smooth := ha₁.starInv hu₁
  have hb₀ := Jet.Bounded.starInv (θ := θ) hw hF hθF ha₀ hu₀ hi₀ (hH.add hHs hW₀s hW₀.bounded)
  have hb₁ := Jet.Bounded.starInv (θ := θ) hw hF hθF ha₁ hu₁ hi₁ (hH.add hHs hW₁s hW₁.bounded)
  have hP := Jet.Bounded.star hw hF hθF hG₀ hOs (show (-1 : ℤ) + 1 = 0 by norm_num) hb₀ hO
  have hXs : (star θ (star θ (starInv θ (H + W₀)) O) (starInv θ (H + W₁))).Smooth :=
    (hG₀.star hOs).star hG₁
  have hX := Jet.Bounded.star hw hF hθF (hG₀.star hOs) hG₁ (show (0 : ℤ) + -1 = -1 by norm_num)
    hP hb₁
  set X := star θ (star θ (starInv θ (H + W₀)) O) (starInv θ (H + W₁))
  set CX := K * (K * (CG * (CH * h)) * CG)
  have hCX : 0 ≤ CX := hX.1.nonneg hw
  have hC₁ : 0 ≤ C₁ := by
    refine le_trans ?_ hW₀.traceNorm_c₀
    refine mul_nonneg (by positivity) (setIntegral_nonneg ?_ fun κ _ ↦ ?_)
    · exact (isCompact_brillouinZone.isClosed.measurableSet)
    · exact div_nonneg (Matrix.traceNorm_nonneg _) (hw κ).le
  have hc₀ : Continuous fun κ ↦ W₀.c₀ κ - W₁.c₀ κ := hW₀s.1.continuous.sub hW₁s.1.continuous
  have hc₁ : Continuous fun κ ↦ W₀.c₁ κ - W₁.c₁ κ :=
    hW₀s.2.1.continuous.sub hW₁s.2.1.continuous
  have hc₂ : Continuous fun κ ↦ W₀.c₂ κ - W₁.c₂ κ :=
    hW₀s.2.2.continuous.sub hW₁s.2.2.continuous
  have t₀ : ‖traceCell fun κ ↦ (W₀.c₀ κ - W₁.c₀ κ) * X.c₂ κ‖ ≤ CX * F ^ 2 * (2 * C₁) := by
    refine (norm_traceCell_mul_le hc₀ hw hwc hX.2.2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCX (sq_nonneg F))
    refine (integral_traceNorm_sub_div_le hW₀s.1.continuous hW₁s.1.continuous hw hwc).trans ?_
    linarith [hW₀.traceNorm_c₀, hW₁.traceNorm_c₀]
  have t₁ : ‖traceCell fun κ ↦ (W₀.c₁ κ - W₁.c₁ κ) * X.c₁ κ‖ ≤ CX * F * (2 * (C₁ * F)) := by
    refine (norm_traceCell_mul_le hc₁ hw hwc hX.2.1.le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCX hF)
    refine (integral_traceNorm_sub_div_le hW₀s.2.1.continuous hW₁s.2.1.continuous hw hwc).trans ?_
    linarith [hW₀.traceNorm_c₁, hW₁.traceNorm_c₁]
  have t₂ : ‖traceCell fun κ ↦ (W₀.c₂ κ - W₁.c₂ κ) * X.c₀ κ‖ ≤ CX * (2 * (C₁ * F ^ 2)) := by
    refine (norm_traceCell_mul_le hc₂ hw hwc hX.1.le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCX
    refine (integral_traceNorm_sub_div_le hW₀s.2.2.continuous hW₁s.2.2.continuous hw hwc).trans ?_
    linarith [hW₀.traceNorm_c₂, hW₁.traceNorm_c₂]
  rw [traceCell_add
    (F := fun κ ↦ (W₀.c₀ κ - W₁.c₀ κ) * X.c₂ κ + (W₀.c₁ κ - W₁.c₁ κ) * X.c₁ κ)
    (G := fun κ ↦ (W₀.c₂ κ - W₁.c₂ κ) * X.c₀ κ)
    ((hc₀.mul hXs.2.2.continuous).add (hc₁.mul hXs.2.1.continuous))
    (hc₂.mul hXs.1.continuous),
    traceCell_add (F := fun κ ↦ (W₀.c₀ κ - W₁.c₀ κ) * X.c₂ κ)
    (G := fun κ ↦ (W₀.c₁ κ - W₁.c₁ κ) * X.c₁ κ) (hc₀.mul hXs.2.2.continuous)
    (hc₁.mul hXs.2.1.continuous), norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  calc 1 / 2 * ‖traceCell (fun κ ↦ (W₀.c₀ κ - W₁.c₀ κ) * X.c₂ κ) +
        traceCell (fun κ ↦ (W₀.c₁ κ - W₁.c₁ κ) * X.c₁ κ) +
        traceCell (fun κ ↦ (W₀.c₂ κ - W₁.c₂ κ) * X.c₀ κ)‖
      ≤ 1 / 2 * (CX * F ^ 2 * (2 * C₁) + CX * F * (2 * (C₁ * F)) +
          CX * (2 * (C₁ * F ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ((norm_add₃_le).trans ?_) (by norm_num)
        exact add_le_add (add_le_add t₀ t₁) t₂
    _ = regulatorConst d γ Cv C₁ CH * h * F ^ 2 := by
        simp only [regulatorConst, CX, CG, K]
        ring

/-- **Admissibility is monotone in the constants**: (a1) survives decreasing `γ`, (a2) and (a3)
survive increasing `C_v` and `C₁`. -/
theorem IsAdmissible.mono {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) {F γ γ' Cv Cv' C₁ C₁' : ℝ}
    (hF : 0 ≤ F) {H W : Jet ι (Matrix n n ℂ)} (hW : IsAdmissible w F γ Cv C₁ H W)
    (hγ : γ' ≤ γ) (hCv : Cv ≤ Cv') (hC₁ : C₁ ≤ C₁') : IsAdmissible w F γ' Cv' C₁' H W where
  coercive κ v := by
    refine le_trans ?_ (hW.coercive κ v)
    have h0 : 0 ≤ RCLike.re (Star.star v ⬝ᵥ v) := by
      rw [Matrix.re_star_dotProduct_self]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ (hw κ).le) h0
  bounded := ⟨hW.bounded.1.mono hw hCv, hW.bounded.2.1.mono hw (by gcongr),
    hW.bounded.2.2.mono hw (by gcongr)⟩
  traceNorm_c₀ := hW.traceNorm_c₀.trans hC₁
  traceNorm_c₁ := hW.traceNorm_c₁.trans (by gcongr)
  traceNorm_c₂ := hW.traceNorm_c₂.trans (by gcongr)

/-- **The change of regulator between two admissible families with different constants**
([CA] proof of Theorem one-loop-drift): both are admissible with the common constants
`(min γ₀ γ₁, max C_v⁰ C_v¹, max C₁⁰ C₁¹)`, and `|τ[W₁] - τ[W₀]| ≤ C_reg h F²`. -/
theorem norm_regulatedTrace_sub_le_of_isAdmissible (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ}
    (hF : 0 ≤ F) (hθF : ∀ a b, |θ a b| ≤ F) {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ)
    (hwc : Continuous w) {H O W₀ W₁ : Jet ι (Matrix n n ℂ)} (hHs : H.Smooth) (hOs : O.Smooth)
    (hW₀s : W₀.Smooth) (hW₁s : W₁.Smooth) (hHp : H.Periodic) (hOp : O.Periodic)
    (hW₀p : W₀.Periodic) (hW₁p : W₁.Periodic) {γ₀ γ₁ Cv₀ Cv₁ C₁₀ C₁₁ CH h : ℝ} (hγ₀ : 0 < γ₀)
    (hγ₁ : 0 < γ₁) (hH : H.Bounded w F 1 CH) (hO : O.Bounded w F 1 (CH * h))
    (hW₀ : IsAdmissible w F γ₀ Cv₀ C₁₀ H W₀) (hW₁ : IsAdmissible w F γ₁ Cv₁ C₁₁ H W₁) :
    ‖regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀‖ ≤
      regulatorConst (Fintype.card ι) (min γ₀ γ₁) (max Cv₀ Cv₁) (max C₁₀ C₁₁) CH * h * F ^ 2 :=
  norm_regulatedTrace_sub_le hθ hF hθF hw hwc hHs hOs hW₀s hW₁s hHp hOp hW₀p hW₁p
    (lt_min hγ₀ hγ₁) hH hO
    (hW₀.mono hw hF (min_le_left _ _) (le_max_left _ _) (le_max_left _ _))
    (hW₁.mono hw hF (min_le_right _ _) (le_max_right _ _) (le_max_right _ _))

/-- **The comparison remainder of the one-loop drift** ([CA] (one-loop-drift-3), the constant
`C_cmp`): over a finite set of charged sectors `q`, if a number `X` is
`-∑_q τ_q[W_q] + ∑_q S_q` (the bare-trace identity), the regulators `W_q` (Bałaban's) and `W̄_q`
(the proper-time regulator) are admissible for the background `H_q`, `O_q`, and the block-mass
terms obey `|S_q| ≤ C_S h F²`, then `|X + ∑_q τ_q[W̄_q]| ≤ |sectors| (C_reg + C_S) h F²`,
`C_reg = regulatorConst d (min γ γ̄) (max C_v C̄_v) (max C₁ C̄₁) C_H`. -/
theorem norm_add_sum_regulatedTrace_le {S : Type*} [Fintype S] {θ : S → ι → ι → ℝ}
    (hθ : ∀ q a b, θ q b a = -θ q a b) {F : ℝ} (hF : 0 ≤ F) (hθF : ∀ q a b, |θ q a b| ≤ F)
    {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (hwc : Continuous w)
    {H O W W' : S → Jet ι (Matrix n n ℂ)} (hHs : ∀ q, (H q).Smooth) (hOs : ∀ q, (O q).Smooth)
    (hWs : ∀ q, (W q).Smooth) (hWs' : ∀ q, (W' q).Smooth) (hHp : ∀ q, (H q).Periodic)
    (hOp : ∀ q, (O q).Periodic) (hWp : ∀ q, (W q).Periodic) (hWp' : ∀ q, (W' q).Periodic)
    {γ γ' Cv Cv' C₁ C₁' CH CS h : ℝ} (hγ : 0 < γ) (hγ' : 0 < γ')
    (hH : ∀ q, (H q).Bounded w F 1 CH) (hO : ∀ q, (O q).Bounded w F 1 (CH * h))
    (hW : ∀ q, IsAdmissible w F γ Cv C₁ (H q) (W q))
    (hW' : ∀ q, IsAdmissible w F γ' Cv' C₁' (H q) (W' q)) {B : S → ℂ}
    (hB : ∀ q, ‖B q‖ ≤ CS * h * F ^ 2) {X : ℂ}
    (hX : X = -∑ q, regulatedTrace (θ q) (H q) (O q) (W q) + ∑ q, B q) :
    ‖X + ∑ q, regulatedTrace (θ q) (H q) (O q) (W' q)‖ ≤
      Fintype.card S * ((regulatorConst (Fintype.card ι) (min γ' γ) (max Cv' Cv) (max C₁' C₁) CH +
        CS) * h * F ^ 2) := by
  rw [hX, show -∑ q, regulatedTrace (θ q) (H q) (O q) (W q) + ∑ q, B q +
      ∑ q, regulatedTrace (θ q) (H q) (O q) (W' q) =
      ∑ q, (-(regulatedTrace (θ q) (H q) (O q) (W q) - regulatedTrace (θ q) (H q) (O q) (W' q)) +
        B q) by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib]; ring]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ ?_).trans
    (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, add_mul, add_mul]
  exact add_le_add (norm_regulatedTrace_sub_le_of_isAdmissible (hθ q) hF (hθF q) hw hwc
    (hHs q) (hOs q) (hWs' q) (hWs q) (hHp q) (hOp q) (hWp' q) (hWp q) hγ' hγ (hH q) (hO q)
    (hW' q) (hW q)) (hB q)

end Regulator

end MagneticSymbol
