/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.ReflectionPositivity.Gram
public import Mathlib.Logic.Function.DependsOn

/-!
# Reflection positivity of a product measure with a Gram weight

Let `r` permute a finite index set `ι` and let `P ⊆ ι` contain exactly one of `i`, `r i` whenever
`r i ≠ i` (the convention of GibbsMeasure's `integral_mul_comp_nonneg`). Under `Measure.pi ν` with
`ν ∘ r = ν`, the coordinates fixed by `r`, the moved coordinates `x` of `P` and their images
`y = (ω ∘ r)|_P` are independent, `x` and `y` with the same law. A weight `K ω (ω ∘ r)`, `K` a
positive semidefinite kernel of the `P`-coordinates, therefore gives
`0 ≤ ∫ conj (F (ω ∘ r)) * F ω * K ω (ω ∘ r)` for every observable `F` of the `P`-coordinates
(`integral_pi_conj_comp_mul_mul_nonneg_of_posSemidef`): the Gram inequality
`integral_prod_conj_mul_mul_nonneg_of_posSemidef` with the fixed coordinates as `x₀`. Neither
`r * r = 1` nor any invariance of `ν` beyond `ν ∘ r = ν` is used.

The weights `exp (A ω + A (ω ∘ r) + β * re ∑ⱼ aⱼ ω * conj (aⱼ (ω ∘ r)))`, `β ≥ 0`, `A` and `aⱼ`
functions of the `P`-coordinates, are such kernels (`integral_pi_conj_comp_mul_mul_exp_nonneg`):
the Osterwalder–Seiler shape of a lattice action across a reflection plane, `A` the terms of one
closed half and the Gram term those cut by the plane. This is Georgii's Lemma (17.26) (GibbsMeasure
`integral_mul_comp_mul_exp_sum_nonneg`) with fixed coordinates and complex Gram couplings.
-/

public section

open scoped ComplexOrder ComplexConjugate

namespace MeasureTheory

variable {ι E 𝕜 : Type*} [Fintype ι] [MeasurableSpace E] [RCLike 𝕜] {ν : ι → Measure E}

/-- **Reflection positivity of a product measure with a positive semidefinite weight.** For `r`
and `P` as in the module docstring, `ν ∘ r = ν`, and `K` a positive semidefinite kernel on
configurations seeing only their `P`-coordinates, `∫ conj (F (ω ∘ r)) * F ω * K ω (ω ∘ r) ≥ 0` for
every observable `F` of the `P`-coordinates. The split `ω ↦ (ω|_{fix r}, ω|_Q, (ω ∘ r)|_Q)`, `Q`
the moved part of `P`, is measure preserving onto `ν₀ ⊗ ν_Q ⊗ ν_Q`, which reduces the claim to
`integral_prod_conj_mul_mul_nonneg_of_posSemidef`; the diagonal hypothesis is its diagonal. -/
theorem integral_pi_conj_comp_mul_mul_nonneg_of_posSemidef [∀ i, SigmaFinite (ν i)]
    (r : ι ≃ ι) (hν : ∀ i, ν (r i) = ν i) {P : Set ι} (hP : ∀ i, r i ≠ i → (i ∈ P ↔ r i ∉ P))
    {K : Matrix (ι → E) (ι → E) 𝕜} (hK : K.PosSemidef) (hKP : ∀ ω, DependsOn (K ω) P)
    {F : (ι → E) → 𝕜} (hFP : DependsOn F P)
    (hg : Integrable (fun ω ↦ conj (F (ω ∘ r)) * F ω * K ω (ω ∘ r)) (Measure.pi ν))
    (hd : Integrable (fun ω ↦ conj (F ω) * F ω * K ω ω) (Measure.pi ν)) :
    0 ≤ ∫ ω, conj (F (ω ∘ r)) * F ω * K ω (ω ∘ r) ∂Measure.pi ν := by
  classical
  -- `ι = S ⊕ Q ⊕ r Q`: the fixed indices, the moved indices of `P`, their images
  let S := {i // r i = i}
  let Q := {i // r i ≠ i ∧ i ∈ P}
  let f : S ⊕ (Q ⊕ Q) → ι := Sum.elim Subtype.val (Sum.elim Subtype.val fun q ↦ r q)
  have hrQ (q : Q) : r q ∉ P := (hP q q.2.1).1 q.2.2
  have hf : f.Bijective := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rintro (s | q | q) (s' | q' | q') h <;>
        simp only [f, Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg _ (Subtype.ext h)
      · exact absurd (h ▸ s.2) q'.2.1
      · exact absurd (r.injective (h ▸ s.2)) q'.2.1
      · exact absurd (h ▸ s'.2) q.2.1
      · exact congrArg _ (congrArg _ (Subtype.ext h))
      · exact absurd (h ▸ q.2.2) (hrQ q')
      · exact absurd (r.injective (h ▸ s'.2)) q.2.1
      · exact absurd (h ▸ q'.2.2) (hrQ q)
      · exact congrArg _ (congrArg _ (Subtype.ext (r.injective h)))
    · by_cases h₀ : r i = i
      · exact ⟨.inl ⟨i, h₀⟩, rfl⟩
      by_cases h₁ : i ∈ P
      · exact ⟨.inr (.inl ⟨i, h₀, h₁⟩), rfl⟩
      have h₂ : r (r.symm i) ≠ r.symm i := by
        rw [r.apply_symm_apply]
        exact fun h ↦ h₀ (r.eq_symm_apply.1 h)
      refine ⟨.inr (.inr ⟨r.symm i, h₂, ?_⟩), r.apply_symm_apply i⟩
      rw [hP _ h₂, r.apply_symm_apply]
      exact h₁
  let e : S ⊕ (Q ⊕ Q) ≃ ι := Equiv.ofBijective f hf
  let Ψ : (ι → E) ≃ᵐ (S → E) × (Q → E) × (Q → E) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ E) e).symm.trans
      ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ E).trans
        ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ E)))
  have hΨ : MeasurePreserving Ψ (Measure.pi ν) ((Measure.pi fun s : S ↦ ν s).prod
      ((Measure.pi fun q : Q ↦ ν q).prod (Measure.pi fun q : Q ↦ ν q))) := by
    have h := ((MeasurePreserving.id _).prod (measurePreserving_sumPiEquivProdPi
      fun j : Q ⊕ Q ↦ ν (e (.inr j)))).comp ((measurePreserving_sumPiEquivProdPi
      fun j ↦ ν (e j)).comp (MeasurePreserving.symm _ (measurePreserving_piCongrLeft ν e)))
    have h₃ : (fun q : Q ↦ ν (e (.inr (.inr q)))) = fun q : Q ↦ ν q := funext fun q ↦ hν q
    rw [h₃] at h
    exact h
  -- the coordinates of `Ψ.symm`
  have hS (v : (S → E) × (Q → E) × (Q → E)) (s : S) : Ψ.symm v s = v.1 s :=
    congrArg (fun w ↦ w.1 s) (Ψ.apply_symm_apply v)
  have hQ (v : (S → E) × (Q → E) × (Q → E)) (q : Q) : Ψ.symm v q = v.2.1 q :=
    congrArg (fun w ↦ w.2.1 q) (Ψ.apply_symm_apply v)
  -- `α (x₀, x)`, the configuration `(x₀, x, x)`, agrees on `P` with `ω` and with `ω ∘ r`
  let α : (S → E) × (Q → E) → ι → E := fun p ↦ Ψ.symm (p.1, p.2, p.2)
  have hα₁ (ω : ι → E) : ∀ i ∈ P, α ((Ψ ω).1, (Ψ ω).2.1) i = ω i := fun i hi ↦ by
    by_cases h₀ : r i = i
    · exact hS _ ⟨i, h₀⟩
    · exact hQ _ ⟨i, h₀, hi⟩
  have hα₂ (ω : ι → E) : ∀ i ∈ P, α ((Ψ ω).1, (Ψ ω).2.2) i = (ω ∘ r) i := fun i hi ↦ by
    by_cases h₀ : r i = i
    · exact (hS _ ⟨i, h₀⟩).trans (congrArg ω h₀.symm)
    · exact hQ _ ⟨i, h₀, hi⟩
  have hKP' {ω ω' η η' : ι → E} (h : ∀ i ∈ P, ω i = ω' i) (h' : ∀ i ∈ P, η i = η' i) :
      K ω η = K ω' η' := by
    rw [← hKP ω' h', ← hK.1.apply ω η, ← hK.1.apply ω' η, hKP η h]
  -- the transported observable, kernel and integrands
  set F' : (S → E) × (Q → E) → 𝕜 := fun p ↦ F (α p) with hF'
  set K' : (S → E) → Matrix (Q → E) (Q → E) 𝕜 := fun x₀ ↦
    K.submatrix (fun x ↦ α (x₀, x)) (fun x ↦ α (x₀, x)) with hK'
  set G : (S → E) × (Q → E) × (Q → E) → 𝕜 := fun t ↦
    conj (F' (t.1, t.2.2)) * F' (t.1, t.2.1) * K' t.1 t.2.1 t.2.2 with hG
  set D : (S → E) × (Q → E) → 𝕜 := fun p ↦ conj (F' p) * F' p * K' p.1 p.2 p.2 with hD
  have hGΨ (ω : ι → E) : conj (F (ω ∘ r)) * F ω * K ω (ω ∘ r) = G (Ψ ω) := by
    rw [hFP fun i hi ↦ (hα₁ ω i hi).symm, hFP fun i hi ↦ (hα₂ ω i hi).symm,
      hKP' (fun i hi ↦ (hα₁ ω i hi).symm) fun i hi ↦ (hα₂ ω i hi).symm]
    rfl
  have hDΨ (ω : ι → E) : conj (F ω) * F ω * K ω ω = D ((Ψ ω).1, (Ψ ω).2.1) := by
    rw [hFP fun i hi ↦ (hα₁ ω i hi).symm,
      hKP' (fun i hi ↦ (hα₁ ω i hi).symm) fun i hi ↦ (hα₁ ω i hi).symm]
    rfl
  rw [show (fun ω ↦ conj (F (ω ∘ r)) * F ω * K ω (ω ∘ r)) = fun ω ↦ G (Ψ ω) from funext hGΨ,
    hΨ.integral_comp' G]
  refine integral_prod_conj_mul_mul_nonneg_of_posSemidef (ν₀ := Measure.pi fun s : S ↦ ν s)
    (ν := Measure.pi fun q : Q ↦ ν q) (K := K') (fun x₀ ↦ hK.submatrix _) ?_ ?_
  · exact (hΨ.integrable_comp_emb Ψ.measurableEmbedding).1 (hg.congr (ae_of_all _ hGΨ))
  · -- `D` does not see the third factor
    have h := (hΨ.integrable_comp_emb Ψ.measurableEmbedding
      (g := fun t ↦ D (t.1, t.2.1))).1 (hd.congr (ae_of_all _ hDΨ))
    have h' := ((measurePreserving_prodAssoc (Measure.pi fun s : S ↦ ν s)
      (Measure.pi fun q : Q ↦ ν q) (Measure.pi fun q : Q ↦ ν q)).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding (g := fun t ↦ D (t.1, t.2.1))).2 h
    rcases eq_zero_or_neZero (Measure.pi fun q : Q ↦ ν q) with h₀ | h₀
    · rw [h₀, Measure.prod_zero]
      exact integrable_zero_measure
    · exact Integrable.of_comp_fst (f := D) h' h₀.out

/-- **Reflection positivity of an exponential Gram weight** (Osterwalder–Seiler; Georgii (17.26)
with fixed coordinates). With `A` bounded above and `aⱼ` bounded, all functions of the
`P`-coordinates, and `β ≥ 0`, the kernel `exp (A ω + A η + β * re ∑ⱼ aⱼ ω * conj (aⱼ η))` is a
Schur product of the rank-one kernel `exp (A ω) * exp (A η)` and
`Matrix.posSemidef_exp_mul_re_sum_mul_conj`, hence positive semidefinite, and bounded. -/
theorem integral_pi_conj_comp_mul_mul_exp_nonneg [∀ i, IsFiniteMeasure (ν i)]
    (r : ι ≃ ι) (hν : ∀ i, ν (r i) = ν i) {P : Set ι} (hP : ∀ i, r i ≠ i → (i ∈ P ↔ r i ∉ P))
    {A : (ι → E) → ℝ} (hA : Measurable A) (hAP : DependsOn A P) {CA : ℝ} (hAC : ∀ ω, A ω ≤ CA)
    {J : Type*} [Fintype J] {a : J → (ι → E) → 𝕜} (ha : ∀ j, Measurable (a j))
    (haP : ∀ j, DependsOn (a j) P) {Ca : ℝ} (haC : ∀ j ω, ‖a j ω‖ ≤ Ca) {β : ℝ} (hβ : 0 ≤ β)
    {F : (ι → E) → 𝕜} (hF : Measurable F) (hFP : DependsOn F P) {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) :
    0 ≤ ∫ ω, conj (F (ω ∘ r)) * F ω * Real.exp (A ω + A (ω ∘ r) +
      β * RCLike.re (∑ j, a j ω * conj (a j (ω ∘ r)))) ∂Measure.pi ν := by
  set W : (ι → E) → (ι → E) → ℝ := fun ω η ↦
    Real.exp (A ω + A η + β * RCLike.re (∑ j, a j ω * conj (a j η))) with hW
  set K : Matrix (ι → E) (ι → E) 𝕜 := Matrix.of fun ω η ↦ (W ω η : 𝕜) with hKdef
  have hK : K.PosSemidef := by
    convert (Matrix.posSemidef_vecMulVec_self_star' fun ω ↦ (Real.exp (A ω) : 𝕜)).hadamard
      (Matrix.posSemidef_exp_mul_re_sum_mul_conj a hβ) using 1
    ext ω η
    simp only [K, W, Matrix.of_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal, Real.exp_add, RCLike.ofReal_mul]
  have hKP (ω : ι → E) : DependsOn (K ω) P := fun η η' h ↦ by
    simp only [K, W, Matrix.of_apply, hAP h, fun j ↦ haP j h]
  have hCa : ∀ j ω η, ‖a j ω * conj (a j η)‖ ≤ Ca * Ca := fun j ω η ↦ by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (haC j ω) (haC j η) (norm_nonneg _) ((norm_nonneg _).trans (haC j ω))
  have hKC (ω η : ι → E) :
      ‖K ω η‖ ≤ Real.exp (CA + CA + β * (Fintype.card J * (Ca * Ca))) := by
    rw [hKdef, Matrix.of_apply, RCLike.norm_ofReal, hW, Real.abs_exp, Real.exp_le_exp]
    refine add_le_add (add_le_add (hAC ω) (hAC η)) (mul_le_mul_of_nonneg_left ?_ hβ)
    refine (RCLike.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hCa j ω η
  have hr : Measurable fun ω : ι → E ↦ ω ∘ r := Measurable.of_eval fun i ↦
    measurable_pi_apply (r i)
  have hKm {φ : (ι → E) → ι → E} (hφ : Measurable φ) : Measurable fun ω ↦ K ω (φ ω) := by
    have hre : Measurable fun z : 𝕜 ↦ RCLike.re z := RCLike.continuous_re.measurable
    have hc : Measurable (starRingEnd 𝕜) := RCLike.continuous_conj.measurable
    refine RCLike.continuous_ofReal.measurable.comp (Real.measurable_exp.comp
      (((hA.add (hA.comp hφ))).add (measurable_const.mul (hre.comp
        (Finset.measurable_sum _ fun j _ ↦ (ha j).mul (hc.comp ((ha j).comp hφ)))))))
  have hint {φ : (ι → E) → ι → E} (hφ : Measurable φ) :
      Integrable (fun ω ↦ conj (F (φ ω)) * F ω * K ω (φ ω)) (Measure.pi ν) := by
    have hc : Measurable (starRingEnd 𝕜) := RCLike.continuous_conj.measurable
    refine (integrable_const (C * C * Real.exp (CA + CA + β * (Fintype.card J * (Ca * Ca))))).mono'
      (((hc.comp (hF.comp hφ)).mul hF).mul (hKm hφ)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ω)
    exact mul_le_mul (mul_le_mul (hC _) (hC ω) (norm_nonneg _) hC0) (hKC _ _) (norm_nonneg _)
      (mul_nonneg hC0 hC0)
  exact integral_pi_conj_comp_mul_mul_nonneg_of_posSemidef r hν hP hK hKP hFP (hint hr)
    (hint measurable_id)

end MeasureTheory
