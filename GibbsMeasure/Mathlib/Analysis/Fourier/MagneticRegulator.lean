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
the algebraic part of the Bałaban-free regulator-change lemma of [CA] §10.6: changing the
infrared family `W` of the regulated trace `τ[W] = ½ Tr_□ ((H + W)⁻¹ ⋆ O)₂` is one trace per cell
of a truncated product.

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
* `IsQPeriodic`, `Jet.QPeriodic`: **quasi-periodic symbols** `f(κ + 2π e_a) = U_a f(κ) V_a`, the
  Bloch symbols of an operator with every cell at its own position. For `V U = 1` the trace is
  periodic, so `integral_trace_bidiff₁`, `traceCell_star_c₂_of_qPeriodic`,
  `traceCell_star_comm_of_qPeriodic` and `regulatedTrace_sub_eq_of_qPeriodic` hold; the periodic
  statements are the case `U = V = 1`.
* `DerivBound`, `Jet.Bounded`: bounds `C w^k` of the coefficients and their partial derivatives
  with a scalar weight `w`; `DerivBound.mul`: the Leibniz rule; `starConst`, `invConst₀`,
  `invConst`: the constants of `⋆` and of `⋆`-inversion.
* `Matrix.traceNorm` (the Schatten `1`-norm of `SchattenNorm`), Hölder `|tr (X Y)| ≤ ‖X‖₁ ‖Y‖`.
* `IsAdmissible`: [CA] Definition (admissible infrared families) (a1)–(a3), with weight `w`;
  `IsAdmissible.mono`; `regulatorConst`; `regulatedTrace_sub_eq`:
  `τ[W₁] - τ[W₀] = ½ Tr_□ ((W₀ - W₁) ⋆ X)₂`, `X = (H + W₀)⁻¹ ⋆ O ⋆ (H + W₁)⁻¹`.

The bounds are proved for two-sided matrix weights, the natural norm `‖J⁻¹ v J⁻¹‖` of [CA] §10.6,
in `GibbsMeasure/Mathlib/Analysis/Fourier/MagneticNaturalNorm.lean`: stability under `⋆` and
`⋆`-inversion, the inverse of a coercive matrix, and the regulator-change lemma
`norm_regulatedTrace_sub_le` with its corollaries for the weight `w` (the case `J = w^{1/2}`).

The admissibility of Bałaban's regulator `W_B` ([CA] Proposition regulator-admissible (i)–(ii))
consumes CMP 95 Proposition 1.1 ((1.89)–(1.90), (1.42)–(1.45), (1.99)–(1.101)) and [CA] Lemma
uniform-majorant (CMP 109 (0.5)–(0.12), CMP 98 Proposition 3, (139), (143)); it is not proved
here.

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

omit [DecidableEq ι] in
/-- The Brillouin zone `[-π, π]^ι` has volume `(2π)^d`. -/
theorem volume_real_brillouinZone :
    volume.real (brillouinZone ι) = (2 * Real.pi) ^ Fintype.card ι := by
  have hBZ : brillouinZone ι = Set.Icc (fun _ ↦ -Real.pi) (fun _ ↦ Real.pi) :=
    Set.pi_univ_Icc _ _
  rw [measureReal_def, hBZ, Real.volume_Icc_pi_toReal fun _ ↦ by linarith [Real.pi_pos]]
  simp only [Finset.prod_const, Finset.card_univ]
  ring

omit [DecidableEq ι] in
theorem volume_brillouinZone_lt_top : volume (brillouinZone ι) < ⊤ :=
  isCompact_brillouinZone.measure_lt_top

omit [DecidableEq ι] in
/-- **The average over the Brillouin zone of a function bounded by `c` is at most `c`**:
`(2π)^{-d} ∫_{[-π, π]^d} g ≤ c`. -/
theorem average_brillouinZone_le {g : (ι → ℝ) → ℝ} (hg : Continuous g) {c : ℝ}
    (h : ∀ κ, g κ ≤ c) :
    ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι, g κ ≤ c := by
  have hint : ∫ κ in brillouinZone ι, g κ ≤ ∫ _κ in brillouinZone ι, c :=
    setIntegral_mono (integrableOn_brillouinZone hg) (integrableOn_brillouinZone continuous_const)
      h
  rw [setIntegral_const, volume_real_brillouinZone, smul_eq_mul] at hint
  have hp : (0 : ℝ) < (2 * Real.pi) ^ Fintype.card ι := by positivity
  calc ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι, g κ
      ≤ ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ((2 * Real.pi) ^ Fintype.card ι * c) := by gcongr
    _ = c := by field_simp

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

/-- `B₁(f, g) = ∑_a ∂_a Ψ_a`, `Ψ_a = -i θ_{ab} f ∂_b g`, for antisymmetric `θ`
(`θ_{ab} ∂_a ∂_b g = 0`). -/
theorem bidiff₁_eq_sum_pderiv (hθ : ∀ a b, θ b a = -θ a b) {f g : (ι → ℝ) → A}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (κ : ι → ℝ) :
    bidiff₁ θ f g κ =
      ∑ a, pderiv a (fun κ ↦ -(I • ∑ b, (θ a b : ℂ) • (f κ * pderiv b g κ))) κ := by
  have e (a : ι) : pderiv a (fun κ ↦ -(I • ∑ b, (θ a b : ℂ) • (f κ * pderiv b g κ))) κ =
      -(I • ∑ b, (θ a b : ℂ) •
        (pderiv a f κ * pderiv b g κ + f κ * pderiv a (pderiv b g) κ)) := by
    rw [pderiv_neg (by fun_prop) a, pderiv_const_smul (by fun_prop) I a,
      pderiv_sum _ (fun b _ ↦ by fun_prop) a]
    congr 2
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pderiv_const_smul (by fun_prop) _ a, pderiv_mul (by fun_prop) (by fun_prop) a]
  have h0 : ∑ a, ∑ b, (θ a b : ℂ) • (f κ * pderiv a (pderiv b g) κ) = 0 := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum]
    rw [sum_antisymm_pderiv_pderiv hθ hg κ, mul_zero]
  rw [Finset.sum_congr rfl fun a _ ↦ e a]
  calc bidiff₁ θ f g κ = bidiff₁ θ f g κ +
        -(I • ∑ a, ∑ b, (θ a b : ℂ) • (f κ * pderiv a (pderiv b g) κ)) := by
        rw [h0, smul_zero, neg_zero, add_zero]
    _ = _ := by
        simp only [bidiff₁, smul_add, Finset.sum_add_distrib, Finset.smul_sum, neg_add,
          Finset.sum_neg_distrib]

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
  have key (κ : ι → ℝ) : bidiff₁ θ f g κ = ∑ a, pderiv a (Ψ a) κ :=
    bidiff₁_eq_sum_pderiv hθ hf hg κ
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

/-! ### Quasi-periodic symbols -/

section QPeriodic

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {θ : ι → ι → ℝ}

/-- A matrix symbol is **quasi-periodic** with the multipliers `U`, `V`:
`f(κ + 2π e_a) = V_a f(κ) W_a`. The Bloch symbols of an operator invariant under a sublattice,
with every cell at its own position, are quasi-periodic; periodic symbols are quasi-periodic
with `U = V = 1`. -/
def IsQPeriodic (U V : ι → Matrix n n ℂ) (f : (ι → ℝ) → Matrix n n ℂ) : Prop :=
  ∀ a κ, f (κ + Pi.single a (2 * Real.pi)) = U a * f κ * V a

/-- A jet is **quasi-periodic** when its three coefficients are. -/
def Jet.QPeriodic (U V : ι → Matrix n n ℂ) (t : Jet ι (Matrix n n ℂ)) : Prop :=
  IsQPeriodic U V t.c₀ ∧ IsQPeriodic U V t.c₁ ∧ IsQPeriodic U V t.c₂

variable {U V : ι → Matrix n n ℂ}

omit [Fintype ι] in
theorem IsPeriodic.isQPeriodic {f : (ι → ℝ) → Matrix n n ℂ} (hf : IsPeriodic f) :
    IsQPeriodic 1 1 f := fun a κ ↦ by
  rw [hf a κ]
  simp

omit [Fintype ι] in
theorem Jet.Periodic.qPeriodic {t : Jet ι (Matrix n n ℂ)} (ht : t.Periodic) :
    t.QPeriodic 1 1 :=
  ⟨ht.1.isQPeriodic, ht.2.1.isQPeriodic, ht.2.2.isQPeriodic⟩

omit [Fintype ι] in
theorem IsQPeriodic.mul (hVU : ∀ a, V a * U a = 1) {f g : (ι → ℝ) → Matrix n n ℂ}
    (hf : IsQPeriodic U V f) (hg : IsQPeriodic U V g) :
    IsQPeriodic U V fun κ ↦ f κ * g κ := fun a κ ↦ by
  simp only
  rw [hf a κ, hg a κ]
  calc U a * f κ * V a * (U a * g κ * V a) = U a * f κ * (V a * U a) * g κ * V a := by
        simp only [Matrix.mul_assoc]
    _ = U a * (f κ * g κ) * V a := by rw [hVU a, Matrix.mul_one]; simp only [Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq n] in
theorem IsQPeriodic.add {f g : (ι → ℝ) → Matrix n n ℂ} (hf : IsQPeriodic U V f)
    (hg : IsQPeriodic U V g) : IsQPeriodic U V fun κ ↦ f κ + g κ := fun a κ ↦ by
  simp only
  rw [hf a κ, hg a κ, Matrix.mul_add, Matrix.add_mul]

omit [Fintype ι] [DecidableEq n] in
theorem IsQPeriodic.sub {f g : (ι → ℝ) → Matrix n n ℂ} (hf : IsQPeriodic U V f)
    (hg : IsQPeriodic U V g) : IsQPeriodic U V fun κ ↦ f κ - g κ := fun a κ ↦ by
  simp only
  rw [hf a κ, hg a κ, Matrix.mul_sub, Matrix.sub_mul]

omit [Fintype ι] [DecidableEq n] in
theorem IsQPeriodic.neg {f : (ι → ℝ) → Matrix n n ℂ} (hf : IsQPeriodic U V f) :
    IsQPeriodic U V fun κ ↦ -f κ := fun a κ ↦ by
  simp only
  rw [hf a κ, Matrix.mul_neg, Matrix.neg_mul]

omit [Fintype ι] [DecidableEq n] in
theorem IsQPeriodic.const_smul {f : (ι → ℝ) → Matrix n n ℂ} (hf : IsQPeriodic U V f) (c : ℂ) :
    IsQPeriodic U V fun κ ↦ c • f κ := fun a κ ↦ by
  simp only
  rw [hf a κ, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype ι] [DecidableEq n] in
theorem IsQPeriodic.sum {β : Type*} (s : Finset β) {f : β → (ι → ℝ) → Matrix n n ℂ}
    (hf : ∀ i ∈ s, IsQPeriodic U V (f i)) : IsQPeriodic U V fun κ ↦ ∑ i ∈ s, f i κ :=
  fun a κ ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ hf i hi a κ

omit [Fintype ι] in
/-- **The trace of a quasi-periodic symbol is periodic**, for `V U = 1`. -/
theorem IsQPeriodic.trace (hVU : ∀ a, V a * U a = 1) {f : (ι → ℝ) → Matrix n n ℂ}
    (hf : IsQPeriodic U V f) : IsPeriodic fun κ ↦ (f κ).trace := fun a κ ↦ by
  simp only
  rw [hf a κ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVU a, Matrix.one_mul]

/-- The partial derivatives of a smooth quasi-periodic symbol are quasi-periodic. -/
theorem IsQPeriodic.pderiv {f : (ι → ℝ) → Matrix n n ℂ} (hf : ContDiff ℝ ∞ f)
    (hq : IsQPeriodic U V f) (b : ι) : IsQPeriodic U V (MagneticSymbol.pderiv b f) :=
    fun a κ ↦ by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have htr : MagneticSymbol.pderiv b f (κ + Pi.single a (2 * Real.pi)) =
      MagneticSymbol.pderiv b (fun κ' ↦ f (κ' + Pi.single a (2 * Real.pi))) κ := by
    simp only [MagneticSymbol.pderiv, lineDeriv]
    congr 1
    funext t
    rw [add_right_comm]
  rw [htr, show (fun κ' ↦ f (κ' + Pi.single a (2 * Real.pi))) = fun κ' ↦ U a * f κ' * V a from
    funext (hq a), MagneticSymbol.pderiv_mul (f := fun κ' ↦ U a * f κ') (g := fun _ ↦ V a)
      (by fun_prop) (by fun_prop) b, pderiv_const, Matrix.mul_zero, add_zero,
    MagneticSymbol.pderiv_mul (f := fun _ ↦ U a) (g := f) (by fun_prop) (by fun_prop) b,
    pderiv_const, Matrix.zero_mul, zero_add]

omit [DecidableEq ι] in
/-- The trace of a smooth matrix symbol is smooth. -/
theorem contDiff_trace {f : (ι → ℝ) → Matrix n n ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun κ ↦ (f κ).trace :=
  (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap.contDiff.comp hf

theorem pderiv_trace {f : (ι → ℝ) → Matrix n n ℂ} (hf : ContDiff ℝ ∞ f) (a : ι) (κ : ι → ℝ) :
    MagneticSymbol.pderiv a (fun κ ↦ (f κ).trace) κ = (MagneticSymbol.pderiv a f κ).trace := by
  set L : Matrix n n ℂ →L[ℝ] ℂ := (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap
  have hd := differentiableAt_of_contDiff hf κ
  have hL : HasFDerivAt (fun κ ↦ (f κ).trace) (L.comp (fderiv ℝ f κ)) κ :=
    L.hasFDerivAt.comp κ hd.hasFDerivAt
  rw [pderiv_eq_fderiv hL.differentiableAt, hL.fderiv, pderiv_eq_fderiv hd]
  rfl

omit [Fintype ι] in
/-- The pointwise inverse of a quasi-periodic matrix symbol is quasi-periodic, for
`V U = 1 = U V`. -/
theorem IsQPeriodic.ringInverse (hVU : ∀ a, V a * U a = 1) (hUV : ∀ a, U a * V a = 1)
    {f : (ι → ℝ) → Matrix n n ℂ} (hf : IsQPeriodic U V f) :
    IsQPeriodic U V fun κ ↦ Ring.inverse (f κ) := fun a κ ↦ by
  simp only
  rw [hf a κ, ← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (hUV a),
    Matrix.inv_eq_left_inv (hVU a), Matrix.mul_assoc]

theorem IsQPeriodic.bidiff₁ (hVU : ∀ a, V a * U a = 1) {f g : (ι → ℝ) → Matrix n n ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfq : IsQPeriodic U V f)
    (hgq : IsQPeriodic U V g) : IsQPeriodic U V (bidiff₁ θ f g) :=
  ((IsQPeriodic.sum _ fun a _ ↦ IsQPeriodic.sum _ fun b _ ↦
    ((hfq.pderiv hf a).mul hVU (hgq.pderiv hg b)).const_smul _).const_smul I).neg

theorem IsQPeriodic.bidiff₂ (hVU : ∀ a, V a * U a = 1) {f g : (ι → ℝ) → Matrix n n ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfq : IsQPeriodic U V f)
    (hgq : IsQPeriodic U V g) : IsQPeriodic U V (bidiff₂ θ f g) :=
  ((IsQPeriodic.sum _ fun a _ ↦ IsQPeriodic.sum _ fun b _ ↦ IsQPeriodic.sum _ fun c _ ↦
    IsQPeriodic.sum _ fun d _ ↦
      (((hfq.pderiv hf a).pderiv (contDiff_pderiv hf a) c).mul hVU
        ((hgq.pderiv hg b).pderiv (contDiff_pderiv hg b) d)).const_smul _).const_smul _).neg

omit [Fintype ι] [DecidableEq n] in
theorem Jet.QPeriodic.add {t s : Jet ι (Matrix n n ℂ)} (ht : t.QPeriodic U V)
    (hs : s.QPeriodic U V) : (t + s).QPeriodic U V :=
  ⟨ht.1.add hs.1, ht.2.1.add hs.2.1, ht.2.2.add hs.2.2⟩

omit [Fintype ι] [DecidableEq n] in
theorem Jet.QPeriodic.sub {t s : Jet ι (Matrix n n ℂ)} (ht : t.QPeriodic U V)
    (hs : s.QPeriodic U V) : (t - s).QPeriodic U V :=
  ⟨ht.1.sub hs.1, ht.2.1.sub hs.2.1, ht.2.2.sub hs.2.2⟩

theorem Jet.QPeriodic.star (hVU : ∀ a, V a * U a = 1) {t s : Jet ι (Matrix n n ℂ)}
    (hts : t.Smooth) (hss : s.Smooth) (ht : t.QPeriodic U V) (hs : s.QPeriodic U V) :
    (star θ t s).QPeriodic U V := by
  obtain ⟨ht₀, ht₁, ht₂⟩ := hts
  obtain ⟨hs₀, hs₁, hs₂⟩ := hss
  refine ⟨ht.1.mul hVU hs.1, ?_, ?_⟩
  · rw [star_c₁_eq]
    exact ((ht.1.mul hVU hs.2.1).add (ht.2.1.mul hVU hs.1)).add
      (ht.1.bidiff₁ hVU ht₀ hs₀ hs.1)
  · rw [star_c₂_eq]
    exact (((((ht.1.mul hVU hs.2.2).add (ht.2.1.mul hVU hs.2.1)).add
      (ht.2.2.mul hVU hs.1)).add (ht.1.bidiff₁ hVU ht₀ hs₁ hs.2.1)).add
      (ht.2.1.bidiff₁ hVU ht₁ hs₀ hs.1)).add (ht.1.bidiff₂ hVU ht₀ hs₀ hs.1)

theorem Jet.QPeriodic.starInv (hVU : ∀ a, V a * U a = 1) (hUV : ∀ a, U a * V a = 1)
    {t : Jet ι (Matrix n n ℂ)} (hts : t.Smooth) (hu : ∀ κ, IsUnit (t.c₀ κ))
    (ht : t.QPeriodic U V) : (starInv θ t).QPeriodic U V := by
  obtain ⟨g₀, g₁, g₂⟩ := hts.starInv (θ := θ) hu
  obtain ⟨ht₀, ht₁, ht₂⟩ := hts
  have h₀ : IsQPeriodic U V (invC₀ t) := ht.1.ringInverse hVU hUV
  have h₁ : IsQPeriodic U V (invC₁ θ t) :=
    (h₀.mul hVU ((ht.2.1.mul hVU h₀).add (ht.1.bidiff₁ hVU ht₀ g₀ h₀))).neg
  refine ⟨h₀, h₁, ?_⟩
  exact (h₀.mul hVU (((((ht.2.1.mul hVU h₁).add (ht.2.2.mul hVU h₀)).add
    (ht.1.bidiff₁ hVU ht₀ g₁ h₁)).add (ht.2.1.bidiff₁ hVU ht₁ g₀ h₀)).add
    (ht.1.bidiff₂ hVU ht₀ g₀ h₀))).neg

end QPeriodic

/-! ### The trace per cell of matrix symbols -/

section TraceCell

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {θ : ι → ι → ℝ}

variable {U V : ι → Matrix n n ℂ}

/-- **The trace per cell** of a matrix symbol, `Tr_□ F = (2π)^{-d} ∫_{[-π,π]^ι} tr F(κ) dκ`. -/
noncomputable def traceCell (F : (ι → ℝ) → Matrix n n ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι, (F κ).trace

omit [DecidableEq ι] [DecidableEq n] in
/-- `|Tr_□ X| ≤ c` when `|tr X| ≤ c` pointwise. -/
theorem norm_traceCell_le {X : (ι → ℝ) → Matrix n n ℂ} {c : ℝ} (h : ∀ κ, ‖(X κ).trace‖ ≤ c) :
    ‖traceCell X‖ ≤ c := by
  have hI := norm_setIntegral_le_of_norm_le_const volume_brillouinZone_lt_top fun κ _ ↦ h κ
  rw [volume_real_brillouinZone] at hI
  have hp : (0 : ℝ) < (2 * Real.pi) ^ Fintype.card ι := by positivity
  have hn : ‖((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹‖ = ((2 * Real.pi) ^ Fintype.card ι)⁻¹ := by
    rw [norm_inv, norm_pow, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  unfold traceCell
  rw [norm_mul, hn]
  calc ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ‖∫ κ in brillouinZone ι, (X κ).trace‖
      ≤ ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * (c * (2 * Real.pi) ^ Fintype.card ι) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = c := by field_simp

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

/-- **`∫ tr B₁(f, g) = 0`** for quasi-periodic smooth `f, g` (with `V U = 1`) and antisymmetric
`θ`: the trace of `Ψ_a` is periodic. -/
theorem integral_trace_bidiff₁ (hθ : ∀ a b, θ b a = -θ a b) (hVU : ∀ a, V a * U a = 1)
    {f g : (ι → ℝ) → Matrix n n ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfq : IsQPeriodic U V f) (hgq : IsQPeriodic U V g) :
    ∫ κ in brillouinZone ι, (bidiff₁ θ f g κ).trace = 0 := by
  set Ψ : ι → (ι → ℝ) → Matrix n n ℂ :=
    fun a κ ↦ -(I • ∑ b, (θ a b : ℂ) • (f κ * pderiv b g κ))
  have hΨs (a : ι) : ContDiff ℝ ∞ (Ψ a) := by
    simp only [Ψ]
    fun_prop
  have hΨq (a : ι) : IsQPeriodic U V (Ψ a) :=
    ((IsQPeriodic.sum _ fun b _ ↦ (hfq.mul hVU (hgq.pderiv hg b)).const_smul _).const_smul
      I).neg
  have key (κ : ι → ℝ) : (bidiff₁ θ f g κ).trace = ∑ a, pderiv a (fun κ ↦ (Ψ a κ).trace) κ := by
    rw [bidiff₁_eq_sum_pderiv hθ hf hg κ, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (pderiv_trace (hΨs a) a κ).symm
  calc ∫ κ in brillouinZone ι, (bidiff₁ θ f g κ).trace
      = ∫ κ in brillouinZone ι, ∑ a, pderiv a (fun κ ↦ (Ψ a κ).trace) κ := by
        congr 1
        funext κ
        exact key κ
    _ = ∑ a, ∫ κ in brillouinZone ι, pderiv a (fun κ ↦ (Ψ a κ).trace) κ :=
        integral_finsetSum _ fun a _ ↦ integrableOn_brillouinZone
          (contDiff_pderiv (contDiff_trace (hΨs a)) a).continuous
    _ = 0 := Finset.sum_eq_zero fun a _ ↦
        integral_brillouinZone_pderiv (contDiff_trace (hΨs a)) ((hΨq a).trace hVU) a

/-- **`∫ tr B₂(f, g) = 0`** for quasi-periodic smooth `f, g` and antisymmetric `θ`. -/
theorem integral_trace_bidiff₂ (hθ : ∀ a b, θ b a = -θ a b) (hVU : ∀ a, V a * U a = 1)
    {f g : (ι → ℝ) → Matrix n n ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfq : IsQPeriodic U V f) (hgq : IsQPeriodic U V g) :
    ∫ κ in brillouinZone ι, (bidiff₂ θ f g κ).trace = 0 := by
  have hc (a b : ι) : Continuous fun κ ↦ (bidiff₁ θ (pderiv a f) (pderiv b g) κ).trace :=
    (contDiff_bidiff₁ (contDiff_pderiv hf a) (contDiff_pderiv hg b)).continuous.matrix_trace
  simp_rw [bidiff₂_eq_sum_bidiff₁ f g, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  rw [integral_neg, integral_const_mul, integral_finsetSum _ fun a _ ↦ ?_]
  · rw [Finset.sum_eq_zero fun a _ ↦ ?_, mul_zero, neg_zero]
    rw [integral_finsetSum _ fun b _ ↦ ?_]
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [integral_const_mul, integral_const_mul, integral_trace_bidiff₁ hθ hVU
        (contDiff_pderiv hf a) (contDiff_pderiv hg b) (hfq.pderiv hf a) (hgq.pderiv hg b),
        mul_zero, mul_zero]
    · exact integrableOn_brillouinZone ((continuous_const.mul (hc a b)).const_mul _)
  · exact integrableOn_brillouinZone (continuous_finsetSum _ fun b _ ↦
      (continuous_const.mul (hc a b)).const_mul _)

/-- **The trace per cell of a truncated product of quasi-periodic jets** is that of the
pointwise product, `Tr_□ (t ⋆ s)₂ = Tr_□ (t₀ s₂ + t₁ s₁ + t₂ s₀)`, for `V U = 1` and
antisymmetric `θ`. -/
theorem traceCell_star_c₂_of_qPeriodic (hθ : ∀ a b, θ b a = -θ a b)
    (hVU : ∀ a, V a * U a = 1) {t s : Jet ι (Matrix n n ℂ)} (ht : t.Smooth) (hs : s.Smooth)
    (htq : t.QPeriodic U V) (hsq : s.QPeriodic U V) :
    traceCell (star θ t s).c₂ =
      traceCell fun κ ↦ t.c₀ κ * s.c₂ κ + t.c₁ κ * s.c₁ κ + t.c₂ κ * s.c₀ κ := by
  obtain ⟨ht₀, ht₁, ht₂⟩ := ht
  obtain ⟨hs₀, hs₁, hs₂⟩ := hs
  have hP : Continuous fun κ ↦ t.c₀ κ * s.c₂ κ + t.c₁ κ * s.c₁ κ + t.c₂ κ * s.c₀ κ := by
    fun_prop
  have h₁ := (contDiff_bidiff₁ (θ := θ) ht₀ hs₁).continuous
  have h₁' := (contDiff_bidiff₁ (θ := θ) ht₁ hs₀).continuous
  have h₂ := (contDiff_bidiff₂ (θ := θ) ht₀ hs₀).continuous
  unfold traceCell
  congr 1
  rw [star_c₂_eq]
  simp only [Matrix.trace_add]
  rw [integral_add (integrableOn_brillouinZone (by fun_prop))
      (integrableOn_brillouinZone h₂.matrix_trace),
    integral_add (integrableOn_brillouinZone (by fun_prop))
      (integrableOn_brillouinZone h₁'.matrix_trace),
    integral_add (integrableOn_brillouinZone (by fun_prop))
      (integrableOn_brillouinZone h₁.matrix_trace),
    integral_trace_bidiff₁ hθ hVU ht₀ hs₁ htq.1 hsq.2.1,
    integral_trace_bidiff₁ hθ hVU ht₁ hs₀ htq.2.1 hsq.1,
    integral_trace_bidiff₂ hθ hVU ht₀ hs₀ htq.1 hsq.1, add_zero, add_zero, add_zero]

/-- **Cyclicity of the trace per cell** for quasi-periodic jets: `Tr_□ (t ⋆ s)₂ = Tr_□ (s ⋆ t)₂`. -/
theorem traceCell_star_comm_of_qPeriodic (hθ : ∀ a b, θ b a = -θ a b)
    (hVU : ∀ a, V a * U a = 1) {t s : Jet ι (Matrix n n ℂ)} (ht : t.Smooth) (hs : s.Smooth)
    (htq : t.QPeriodic U V) (hsq : s.QPeriodic U V) :
    traceCell (star θ t s).c₂ = traceCell (star θ s t).c₂ := by
  rw [traceCell_star_c₂_of_qPeriodic hθ hVU ht hs htq hsq,
    traceCell_star_c₂_of_qPeriodic hθ hVU hs ht hsq htq]
  unfold traceCell
  congr 2
  funext κ
  simp only [Matrix.trace_add, Matrix.trace_mul_comm (t.c₀ κ), Matrix.trace_mul_comm (t.c₁ κ),
    Matrix.trace_mul_comm (t.c₂ κ)]
  ring

/-- **The trace per cell of a truncated product** is that of the pointwise product of its
coefficients, `Tr_□ (t ⋆ s)₂ = Tr_□ (t₀ s₂ + t₁ s₁ + t₂ s₀)`, for periodic smooth jets and
antisymmetric `θ`. -/
theorem traceCell_star_c₂ (hθ : ∀ a b, θ b a = -θ a b) {t s : Jet ι (Matrix n n ℂ)}
    (ht : t.Smooth) (hs : s.Smooth) (htp : t.Periodic) (hsp : s.Periodic) :
    traceCell (star θ t s).c₂ =
      traceCell fun κ ↦ t.c₀ κ * s.c₂ κ + t.c₁ κ * s.c₁ κ + t.c₂ κ * s.c₀ κ :=
  traceCell_star_c₂_of_qPeriodic hθ (fun _ ↦ mul_one _) ht hs htp.qPeriodic hsp.qPeriodic

/-- **Cyclicity of the trace per cell**: `Tr_□ (t ⋆ s)₂ = Tr_□ (s ⋆ t)₂`. -/
theorem traceCell_star_comm (hθ : ∀ a b, θ b a = -θ a b) {t s : Jet ι (Matrix n n ℂ)}
    (ht : t.Smooth) (hs : s.Smooth) (htp : t.Periodic) (hsp : s.Periodic) :
    traceCell (star θ t s).c₂ = traceCell (star θ s t).c₂ :=
  traceCell_star_comm_of_qPeriodic hθ (fun _ ↦ mul_one _) ht hs htp.qPeriodic hsp.qPeriodic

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

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- A jet is **bounded with weight `w^k` and constant `C`** at field strength `F`: its
coefficient of degree `j` and the partial derivatives of that coefficient of order at most
`2 - j` are bounded by `C F^j w^k`. -/
def Jet.Bounded (w : (ι → ℝ) → ℝ) (F : ℝ) (k : ℤ) (C : ℝ) (t : Jet ι A) : Prop :=
  DerivBound w k 2 C t.c₀ ∧ DerivBound w k 1 (C * F) t.c₁ ∧ DerivBound w k 0 (C * F ^ 2) t.c₂

/-- The constant `(2 + d²)²` of the truncated product in `d` dimensions. -/
noncomputable def starConst (d : ℝ) : ℝ :=
  (2 + d ^ 2) ^ 2

/-- The constant `4 c (1 + c C)³` bounding `a₀⁻¹` and its partial derivatives of order at most
two, when `‖a₀⁻¹‖ ≤ c w⁻¹` and the derivatives of `a₀` are bounded by `C w`
(`sandwichBound_invC₀` in `MagneticNaturalNorm`, with `J = w^{1/2}`). -/
noncomputable def invConst₀ (c C : ℝ) : ℝ :=
  4 * c * (1 + c * C) ^ 3

/-- The constant `4 (1 + d²)² c' (1 + C c')²`, `c' = invConst₀ c C`, of the `⋆`-inverse. -/
noncomputable def invConst (d c C : ℝ) : ℝ :=
  4 * (1 + d ^ 2) ^ 2 * invConst₀ c C * (1 + C * invConst₀ c C) ^ 2

end JetBounds

end MagneticSymbol

/-! ### The trace norm -/

section MatrixNorms

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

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

variable {n : Type*} [Fintype n] [DecidableEq n] {θ : ι → ι → ℝ} {U V : ι → Matrix n n ℂ}

/-- **The regulated half-trace** `τ[W] = ½ Tr_□ ((H + W)⁻¹ ⋆ O)₂`: the coefficient of degree two
of the trace per cell of the `⋆`-resolvent of `H + W` against `O`. -/
noncomputable def regulatedTrace (θ : ι → ι → ℝ) (H O W : Jet ι (Matrix n n ℂ)) : ℂ :=
  (1 / 2 : ℂ) * traceCell (star θ (starInv θ (H + W)) O).c₂

/-- **The change of regulator as one trace**, for quasi-periodic smooth jets (`V U = 1 = U V`),
antisymmetric `θ` and pointwise invertible `H + W₀`, `H + W₁`. -/
theorem regulatedTrace_sub_eq_of_qPeriodic (hθ : ∀ a b, θ b a = -θ a b)
    (hVU : ∀ a, V a * U a = 1) (hUV : ∀ a, U a * V a = 1) {H O W₀ W₁ : Jet ι (Matrix n n ℂ)}
    (hHs : H.Smooth) (hOs : O.Smooth) (hW₀s : W₀.Smooth) (hW₁s : W₁.Smooth)
    (hHq : H.QPeriodic U V) (hOq : O.QPeriodic U V) (hW₀q : W₀.QPeriodic U V)
    (hW₁q : W₁.QPeriodic U V) (hu₀ : ∀ κ, IsUnit (H.c₀ κ + W₀.c₀ κ))
    (hu₁ : ∀ κ, IsUnit (H.c₀ κ + W₁.c₀ κ)) :
    regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀ = (1 / 2 : ℂ) * traceCell fun κ ↦
      (W₀.c₀ κ - W₁.c₀ κ) * (star θ (star θ (starInv θ (H + W₀)) O) (starInv θ (H + W₁))).c₂ κ +
      (W₀.c₁ κ - W₁.c₁ κ) * (star θ (star θ (starInv θ (H + W₀)) O) (starInv θ (H + W₁))).c₁ κ +
      (W₀.c₂ κ - W₁.c₂ κ) * (star θ (star θ (starInv θ (H + W₀)) O) (starInv θ (H + W₁))).c₀ κ
      := by
  set a₀ := H + W₀
  set a₁ := H + W₁
  have ha₀ : a₀.Smooth := hHs.add hW₀s
  have ha₁ : a₁.Smooth := hHs.add hW₁s
  set G₀ := starInv θ a₀
  set G₁ := starInv θ a₁
  have hG₀ : G₀.Smooth := ha₀.starInv hu₀
  have hG₁ : G₁.Smooth := ha₁.starInv hu₁
  have hq₀ : G₀.QPeriodic U V := (hHq.add hW₀q).starInv hVU hUV ha₀ hu₀
  have hq₁ : G₁.QPeriodic U V := (hHq.add hW₁q).starInv hVU hUV ha₁ hu₁
  have hD : (a₀ - a₁).Smooth := ha₀.sub ha₁
  have hDq : (a₀ - a₁).QPeriodic U V := (hHq.add hW₀q).sub (hHq.add hW₁q)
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
        rw [traceCell_star_comm_of_qPeriodic hθ hVU hG₁ (hD.star (hG₀.star hOs)) hq₁
          (hDq.star hVU hD (hG₀.star hOs) (hq₀.star hVU hG₀ hOs hOq)),
          star_assoc hD (hG₀.star hOs) hG₁]
    _ = _ := by
        rw [traceCell_star_c₂_of_qPeriodic hθ hVU hD ((hG₀.star hOs).star hG₁) hDq
          ((hq₀.star hVU hG₀ hOs hOq).star hVU (hG₀.star hOs) hG₁ hq₁)]
        congr 2
        funext κ
        simp only [a₀, a₁, Jet.sub_c₀, Jet.sub_c₁, Jet.sub_c₂, Jet.add_c₀, Jet.add_c₁,
          Jet.add_c₂, add_sub_add_left_eq_sub]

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
      :=
  regulatedTrace_sub_eq_of_qPeriodic hθ (fun _ ↦ mul_one _) (fun _ ↦ mul_one _) hHs hOs hW₀s hW₁s
    hHp.qPeriodic hOp.qPeriodic hW₀p.qPeriodic hW₁p.qPeriodic hu₀ hu₁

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

end Regulator

end MagneticSymbol
