/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.BlockView
public import GibbsMeasure.Specification.RandomField.ReflectionPositivity
public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The chessboard estimate for complex observables

Georgii's chessboard estimate (17.11) (`MeasureTheory.GibbsMeasure.abs_integral_prod_pow_le_pi`)
is stated for real observables and the real reflection positivity (17.7). For complex observables
the reflection is antilinear: reflection positivity is `0 ≤ ∫ conj (G ∘ θ) G` in `ℂ`
(`RandomField.IsReflectionPositiveOn`), and the copies of an observable at the odd sites of the
chessboard carry a complex conjugation.

## Main results

* `RandomField.IsReflectionPositiveOn.norm_reflectedForm_sq_le`: for a `θ`-invariant
  finite law and an involution `θ`, the form `(F, G) ↦ ∫ conj (F ∘ θ) G` on the bounded
  observables of `Λ` is Hermitian and positive semidefinite, hence obeys Cauchy–Schwarz.
* `norm_integral_prod_pow_le_complex`: Georgii's (17.11) for `d = 1`.
* `norm_integral_prod_blockView_pow_le_complex`: the same for functions of the blocks
  `ℓ ι + {0, …, ℓ - 1}^d` of `(ℤ/2Nℓ)^d`, with the block reflections.
* `norm_integral_prod_pow_le_pi_complex`: **the chessboard estimate for complex observables** on
  `(ℤ/2N)^d`, `d ≥ 1`: `‖μ(∏_i f_i ∘ σ_i)‖^{|Λ|} ≤ ∏_j ‖μ(∏_i (f_j)^{[i]} ∘ σ_i)‖`, where the copy
  `(f_j)^{[i]} = f_j ∘ τ^i` at a site `i` of even parity and its conjugate at odd parity
  (`chessCopy`); `integral_prod_chessCopy_nonneg`: the factors on the right are nonnegative.

The proof is Georgii's, word for word, with the letters `f_{(n,1)} = conj (f_n ∘ τ)`
(`letterFunC`): reflecting a word conjugates it and changes its colours (`letterFunC_comp_spin`),
so the products of Georgii's proof are the Hermitian forms of the halves of the word.
-/

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate ComplexOrder

namespace RandomField

variable {S E : Type*} [MeasurableSpace E] {μ : Measure (S → E)} {θ : (S → E) → S → E}

/-! ### The Hermitian form of a reflection positive law -/

/-- The bounded observables of the coordinates in `Λ`. -/
def boundedObservables (Λ : Set S) : Submodule ℂ ((S → E) → ℂ) where
  carrier := {G | Measurable[cylinderEvents Λ] G ∧ ∃ C, ∀ F, ‖G F‖ ≤ C}
  add_mem' := by
    rintro G G' ⟨hG, C, hC⟩ ⟨hG', C', hC'⟩
    exact ⟨hG.add hG', C + C', fun F ↦ (norm_add_le _ _).trans (add_le_add (hC F) (hC' F))⟩
  zero_mem' := ⟨measurable_const, 0, fun _ ↦ by simp⟩
  smul_mem' := by
    rintro c G ⟨hG, C, hC⟩
    refine ⟨hG.const_smul c, ‖c‖ * C, fun F ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC F) (norm_nonneg c)

/-- The reflected form `∫ conj (F ∘ θ) G dμ`. -/
noncomputable def reflectedForm (μ : Measure (S → E)) (θ : (S → E) → S → E)
    (F G : (S → E) → ℂ) : ℂ :=
  ∫ ω, conj (F (θ ω)) * G ω ∂μ

theorem integrable_conj_comp_mul' [IsFiniteMeasure μ] (hθ : Measurable θ) {F G : (S → E) → ℂ}
    (hF : Measurable F) (hG : Measurable G) {C C' : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C)
    (hC' : ∀ ω, ‖G ω‖ ≤ C') : Integrable (fun ω ↦ conj (F (θ ω)) * G ω) μ :=
  .of_bound ((Complex.continuous_conj.measurable.comp (hF.comp hθ)).mul hG).aestronglyMeasurable
    (C * C') (ae_of_all _ fun ω ↦ by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hC _) (hC' _) (norm_nonneg _) ((norm_nonneg _).trans (hC ω)))

/-- **The reflected form is Hermitian** for a `θ`-invariant law and an involution `θ`. -/
theorem conj_reflectedForm (hθ : Measurable θ) (hinv : MeasurePreserving θ μ μ)
    (hθθ : ∀ ω, θ (θ ω) = ω) (F G : (S → E) → ℂ) :
    conj (reflectedForm μ θ F G) = reflectedForm μ θ G F := by
  have e : MeasurePreserving (MeasurableEquiv.ofInvolutive θ hθθ hθ) μ μ := hinv
  rw [reflectedForm, reflectedForm, ← integral_conj,
    ← e.integral_comp' (fun ω ↦ conj (G (θ ω)) * F ω)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  change conj (conj (F (θ ω)) * G ω) = conj (G (θ (θ ω))) * F (θ ω)
  rw [hθθ, map_mul, Complex.conj_conj]
  ring

/-- **Cauchy–Schwarz for the reflected form**: for a `θ`-invariant finite law, an involution `θ`
and reflection positivity on `Λ`, `‖∫ conj (F ∘ θ) G‖² ≤ ∫ conj (F ∘ θ) F · ∫ conj (G ∘ θ) G` (real
parts; both are nonnegative reals) for bounded observables `F`, `G` of `Λ`. -/
theorem IsReflectionPositiveOn.norm_reflectedForm_sq_le [IsFiniteMeasure μ] {Λ : Set S}
    (hpos : IsReflectionPositiveOn μ θ Λ) (hθ : Measurable θ) (hinv : MeasurePreserving θ μ μ)
    (hθθ : ∀ ω, θ (θ ω) = ω) {F G : (S → E) → ℂ} (hF : F ∈ boundedObservables (E := E) Λ)
    (hG : G ∈ boundedObservables (E := E) Λ) :
    ‖reflectedForm μ θ F G‖ ^ 2 ≤
      (reflectedForm μ θ F F).re * (reflectedForm μ θ G G).re := by
  have hint : ∀ X ∈ boundedObservables (E := E) Λ, ∀ Y ∈ boundedObservables (E := E) Λ,
      Integrable (fun ω ↦ conj (X (θ ω)) * Y ω) μ := by
    rintro X ⟨hX, C, hC⟩ Y ⟨hY, C', hC'⟩
    exact integrable_conj_comp_mul' hθ (hX.mono cylinderEvents_le_pi le_rfl)
      (hY.mono cylinderEvents_le_pi le_rfl) hC hC'
  let core : PreInnerProductSpace.Core ℂ (boundedObservables (E := E) Λ) :=
    { inner := fun X Y ↦ reflectedForm μ θ (X : (S → E) → ℂ) (Y : (S → E) → ℂ)
      conj_inner_symm := fun X Y ↦ conj_reflectedForm hθ hinv hθθ Y X
      re_inner_nonneg := fun X ↦ (Complex.nonneg_iff.1 (hpos X X.2.1 X.2.2)).1
      add_left := fun X Y Z ↦ by
        change reflectedForm μ θ ((X : (S → E) → ℂ) + (Y : (S → E) → ℂ)) (Z : (S → E) → ℂ) =
          reflectedForm μ θ (X : (S → E) → ℂ) (Z : (S → E) → ℂ) +
            reflectedForm μ θ (Y : (S → E) → ℂ) (Z : (S → E) → ℂ)
        rw [reflectedForm, reflectedForm, reflectedForm, ← integral_add (hint X X.2 Z Z.2)
          (hint Y Y.2 Z Z.2)]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [Pi.add_apply, map_add, add_mul]
      smul_left := fun X Y r ↦ by
        change reflectedForm μ θ (r • (X : (S → E) → ℂ)) (Y : (S → E) → ℂ) =
          conj r * reflectedForm μ θ (X : (S → E) → ℂ) (Y : (S → E) → ℂ)
        rw [reflectedForm, reflectedForm, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        ring }
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ)
    (F := boundedObservables (E := E) Λ) ⟨F, hF⟩ ⟨G, hG⟩
  have hsymm : ‖reflectedForm μ θ G F‖ = ‖reflectedForm μ θ F G‖ := by
    rw [← conj_reflectedForm hθ hinv hθθ F G, Complex.norm_conj]
  change ‖reflectedForm μ θ F G‖ * ‖reflectedForm μ θ G F‖ ≤
    RCLike.re (reflectedForm μ θ F F) * RCLike.re (reflectedForm μ θ G G) at h
  rwa [hsymm, ← sq] at h

end RandomField

namespace MeasureTheory.GibbsMeasure

open RandomField

/-! ### The one-dimensional torus -/

section Torus

variable {E : Type*} [MeasurableSpace E] {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Georgii's letters for complex observables: `f_{(n,0)} = f_n` and `f_{(n,1)} = conj (f_n ∘ τ)`.
-/
def letterFunC (f : ZMod (2 * N) → E → ℂ) (τ : E ≃ᵐ E) (a : ZMod (2 * N) × Bool) : E → ℂ :=
  fun x ↦ if a.2 then conj (f a.1 (τ x)) else f a.1 x

omit [NeZero N] in
/-- Precomposing a letter with the spin involution conjugates it and changes its colour. -/
lemma letterFunC_comp_spin {f : ZMod (2 * N) → E → ℂ} {τ : E ≃ᵐ E} (hτ : ∀ x, τ (τ x) = x)
    (a : ZMod (2 * N) × Bool) (x : E) :
    letterFunC f τ a (τ x) = conj (letterFunC f τ (flipColour a) x) := by
  cases ha : a.2 <;> simp [letterFunC, flipColour, ha, hτ]

omit [NeZero N] in
lemma measurable_letterFunC {f : ZMod (2 * N) → E → ℂ} (hf : ∀ n, Measurable (f n))
    (τ : E ≃ᵐ E) (a : ZMod (2 * N) × Bool) : Measurable (letterFunC f τ a) := by
  unfold letterFunC
  cases ha : a.2
  · simpa [ha] using hf a.1
  · simpa [ha, Function.comp_def] using
      Complex.continuous_conj.measurable.comp ((hf a.1).comp τ.measurable)

omit [NeZero N] in
lemma norm_letterFunC_le {f : ZMod (2 * N) → E → ℂ} {C : ℝ} (hC : ∀ n x, ‖f n x‖ ≤ C)
    (τ : E ≃ᵐ E) (a : ZMod (2 * N) × Bool) (x : E) : ‖letterFunC f τ a x‖ ≤ C := by
  unfold letterFunC
  split_ifs
  · rw [Complex.norm_conj]; exact hC _ _
  · exact hC _ _

/-- The product `∏_{i ∈ Λ} f_{α i}(ω_i)` of Georgii's proof of (17.11), complex letters. -/
def wordProdC (f : ZMod (2 * N) → E → ℂ) (τ : E ≃ᵐ E) (α : ZMod (2 * N) → ZMod (2 * N) × Bool)
    (ω : ZMod (2 * N) → E) : ℂ := ∏ z, letterFunC f τ (α z) (ω z)

/-- Its factor over the positive half. -/
def wordProdPosC (f : ZMod (2 * N) → E → ℂ) (τ : E ≃ᵐ E)
    (α : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) : ℂ :=
  ∏ z ∈ torusPosFinset N, letterFunC f τ (α z) (ω z)

/-- Its factor over the negative half. -/
def wordProdNegC (f : ZMod (2 * N) → E → ℂ) (τ : E ≃ᵐ E)
    (α : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) : ℂ :=
  ∏ z ∈ (torusPosFinset N)ᶜ, letterFunC f τ (α z) (ω z)

variable {f : ZMod (2 * N) → E → ℂ} {τ : E ≃ᵐ E}

lemma wordProdC_eq_mul (α : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) :
    wordProdC f τ α ω = wordProdPosC f τ α ω * wordProdNegC f τ α ω :=
  (Finset.prod_mul_prod_compl _ _).symm

lemma wordProdPosC_foldPos (α : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) :
    wordProdPosC f τ (foldPos N flipColour α) ω = wordProdPosC f τ α ω :=
  Finset.prod_congr rfl fun z hz ↦ by
    have hz' : z.val < N := mem_torusPosFinset.1 hz
    simp only [foldPos, hz', ite_true]

lemma wordProdNegC_foldNeg (α : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) :
    wordProdNegC f τ (foldNeg N flipColour α) ω = wordProdNegC f τ α ω :=
  Finset.prod_congr rfl fun z hz ↦ by
    have hz' : ¬ z.val < N := by simpa using Finset.mem_compl.1 hz
    simp only [foldNeg, hz', ite_false]

/-- **The reflected positive half is the conjugate negative half of the folded word.** -/
lemma wordProdPosC_genReflection (hτ : ∀ x, τ (τ x) = x)
    (α : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) :
    wordProdPosC f τ α ((genReflection N τ).toFun ω)
      = conj (wordProdNegC f τ (foldPos N flipColour α) ω) := by
  have hstep : ∀ z ∈ torusPosFinset N,
      letterFunC f τ (α z) ((genReflection N τ).toFun ω z)
        = conj (letterFunC f τ (foldPos N flipColour α (-1 - z)) (ω (-1 - z))) := by
    intro z hz
    have hz' : ¬ ((-1 - z : ZMod (2 * N)).val < N) := by
      have := mem_torusPosFinset.1 hz
      rw [val_neg_one_sub]
      omega
    rw [genReflection_toFun_apply, letterFunC_comp_spin hτ]
    simp only [foldPos, hz', ite_false, neg_one_sub_neg_one_sub]
  rw [wordProdPosC, Finset.prod_congr rfl hstep, wordProdNegC, map_prod,
    compl_torusPosFinset_eq_image, Finset.prod_image fun x _ y _ hxy ↦ neg_one_sub_injective hxy]

/-- **The reflected negative half is the conjugate positive half of the folded word.** -/
lemma wordProdNegC_genReflection (hτ : ∀ x, τ (τ x) = x)
    (α : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) :
    wordProdNegC f τ α ((genReflection N τ).toFun ω)
      = conj (wordProdPosC f τ (foldNeg N flipColour α) ω) := by
  have hstep : ∀ z ∈ (torusPosFinset N)ᶜ,
      letterFunC f τ (α z) ((genReflection N τ).toFun ω z)
        = conj (letterFunC f τ (foldNeg N flipColour α (-1 - z)) (ω (-1 - z))) := by
    intro z hz
    have hz' : (-1 - z : ZMod (2 * N)).val < N := by
      have := ZMod.val_lt z
      have hzc : ¬ z.val < N := by simpa using Finset.mem_compl.1 hz
      rw [val_neg_one_sub]
      omega
    rw [genReflection_toFun_apply, letterFunC_comp_spin hτ]
    simp only [foldNeg, hz', ite_true, neg_one_sub_neg_one_sub]
  have himg : ∏ w ∈ ((torusPosFinset N)ᶜ).image (fun z : ZMod (2 * N) ↦ -1 - z),
        letterFunC f τ (foldNeg N flipColour α w) (ω w)
      = ∏ z ∈ (torusPosFinset N)ᶜ,
        letterFunC f τ (foldNeg N flipColour α (-1 - z)) (ω (-1 - z)) :=
    Finset.prod_image fun x _ y _ hxy ↦ neg_one_sub_injective hxy
  rw [wordProdNegC, Finset.prod_congr rfl hstep, ← map_prod, ← himg,
    image_compl_torusPosFinset, wordProdPosC]

/-- The negative half of a word, read through the reflection: the conjugate positive half of its
`foldNeg`. -/
lemma wordProdNegC_eq_conj (hτ : ∀ x, τ (τ x) = x)
    (β : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) :
    wordProdNegC f τ β ω
      = conj (wordProdPosC f τ (foldNeg N flipColour β) ((genReflection N τ).toFun ω)) := by
  have h := wordProdNegC_genReflection (f := f) hτ β ((genReflection N τ).toFun ω)
  rwa [genReflection_involutive hτ] at h

/-- Georgii's `μ(g g*)`, complex: the reflected form of the positive half of `β` is the word
`foldPos β`. -/
lemma conj_mul_eq_wordProdC_foldPos (hτ : ∀ x, τ (τ x) = x)
    (β : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) :
    conj (wordProdPosC f τ β ((genReflection N τ).toFun ω)) * wordProdPosC f τ β ω
      = wordProdC f τ (foldPos N flipColour β) ω := by
  rw [wordProdPosC_genReflection hτ, Complex.conj_conj, wordProdC_eq_mul, wordProdPosC_foldPos,
    mul_comm]

/-- Georgii's `μ(f f*)`, complex. -/
lemma conj_mul_eq_wordProdC_foldNeg (hτ : ∀ x, τ (τ x) = x)
    (β : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) :
    conj (wordProdPosC f τ (foldNeg N flipColour β) ((genReflection N τ).toFun ω))
        * wordProdPosC f τ (foldNeg N flipColour β) ω
      = wordProdC f τ (foldNeg N flipColour β) ω := by
  rw [← wordProdNegC_eq_conj hτ, wordProdC_eq_mul, wordProdNegC_foldNeg, mul_comm]

/-- Georgii's `μ(f g*)`, complex: the word itself. -/
lemma conj_mul_eq_wordProdC (hτ : ∀ x, τ (τ x) = x)
    (β : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) :
    conj (wordProdPosC f τ (foldNeg N flipColour β) ((genReflection N τ).toFun ω))
        * wordProdPosC f τ β ω
      = wordProdC f τ β ω := by
  rw [← wordProdNegC_eq_conj hτ, wordProdC_eq_mul, mul_comm]

lemma measurable_wordProdPosC (hf : ∀ n, Measurable (f n)) (τ : E ≃ᵐ E)
    (α : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    Measurable[cylinderEvents (X := fun _ : ZMod (2 * N) ↦ E) (torusPos N)]
      (wordProdPosC f τ α) := by
  change Measurable[cylinderEvents (X := fun _ : ZMod (2 * N) ↦ E) (torusPos N)]
    fun ω ↦ ∏ z ∈ torusPosFinset N, letterFunC f τ (α z) (ω z)
  refine Finset.measurable_prod _ fun z hz ↦ ?_
  exact (measurable_letterFunC hf τ (α z)).comp
    (measurable_cylinderEvent_apply (X := fun _ : ZMod (2 * N) ↦ E)
      (show z ∈ torusPos N from mem_torusPosFinset.1 hz))

lemma measurable_wordProdC (hf : ∀ n, Measurable (f n)) (τ : E ≃ᵐ E)
    (α : ZMod (2 * N) → ZMod (2 * N) × Bool) : Measurable (wordProdC f τ α) := by
  change Measurable fun ω : ZMod (2 * N) → E ↦ ∏ z, letterFunC f τ (α z) (ω z)
  exact Finset.measurable_prod _ fun z _ ↦
    (measurable_letterFunC hf τ (α z)).comp (measurable_pi_apply z)

lemma norm_wordProdPosC_le {C : ℝ} (hC : ∀ n x, ‖f n x‖ ≤ C) (τ : E ≃ᵐ E)
    (α : ZMod (2 * N) → ZMod (2 * N) × Bool) (ω : ZMod (2 * N) → E) :
    ‖wordProdPosC f τ α ω‖ ≤ C ^ (torusPosFinset N).card := by
  rw [wordProdPosC, norm_prod]
  calc ∏ z ∈ torusPosFinset N, ‖letterFunC f τ (α z) (ω z)‖
      ≤ ∏ _z ∈ torusPosFinset N, C :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ norm_letterFunC_le hC _ _ _
    _ = C ^ (torusPosFinset N).card := Finset.prod_const C

lemma wordProdPosC_mem_boundedObservables (hf : ∀ n, Measurable (f n)) {C : ℝ}
    (hC : ∀ n x, ‖f n x‖ ≤ C) (τ : E ≃ᵐ E) (α : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    wordProdPosC f τ α ∈ boundedObservables (E := E) (torusPos N) :=
  ⟨measurable_wordProdPosC hf τ α, _, norm_wordProdPosC_le hC τ α⟩

/-- An alternating word produces the copies `f_j`, `conj (f_j ∘ τ)`, `f_j`, … -/
lemma wordProdC_altConfig (j : ZMod (2 * N)) (ω : ZMod (2 * N) → E) :
    wordProdC f τ (altConfig N flipColour (j, false)) ω
      = ∏ i, if Even i.val then f j (ω i) else conj (f j (τ (ω i))) := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : Even i.val <;> simp [altConfig, flipColour, letterFunC, h]

lemma wordProdC_baseWord (ω : ZMod (2 * N) → E) :
    wordProdC f τ (fun z ↦ (z, false)) ω = ∏ i, f i (ω i) :=
  Finset.prod_congr rfl fun i _ ↦ by simp [letterFunC]

section Measure

variable {μ : Measure (ZMod (2 * N) → E)}

/-- The `foldPos` of any word has a nonnegative integral: it is the reflected form of the
positive half. -/
lemma integral_wordProdC_foldPos_nonneg (hτ : ∀ x, τ (τ x) = x)
    (hpos : IsReflectionPositiveOn μ (genReflection N τ).toFun (torusPos N))
    (hf : ∀ n, Measurable (f n)) {C : ℝ} (hC : ∀ n x, ‖f n x‖ ≤ C)
    (β : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    0 ≤ ∫ ω, wordProdC f τ (foldPos N flipColour β) ω ∂μ := by
  have hEq : ∀ ω, wordProdC f τ (foldPos N flipColour β) ω
      = conj (wordProdPosC f τ β ((genReflection N τ).toFun ω)) * wordProdPosC f τ β ω :=
    fun ω ↦ (conj_mul_eq_wordProdC_foldPos hτ β ω).symm
  simp only [hEq]
  exact hpos _ (measurable_wordProdPosC hf τ β) ⟨_, norm_wordProdPosC_le hC τ β⟩

/-- The `foldNeg` of any word has a nonnegative integral. -/
lemma integral_wordProdC_foldNeg_nonneg (hτ : ∀ x, τ (τ x) = x)
    (hpos : IsReflectionPositiveOn μ (genReflection N τ).toFun (torusPos N))
    (hf : ∀ n, Measurable (f n)) {C : ℝ} (hC : ∀ n x, ‖f n x‖ ≤ C)
    (β : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    0 ≤ ∫ ω, wordProdC f τ (foldNeg N flipColour β) ω ∂μ := by
  have hEq : ∀ ω, wordProdC f τ (foldNeg N flipColour β) ω
      = conj (wordProdPosC f τ (foldNeg N flipColour β) ((genReflection N τ).toFun ω))
        * wordProdPosC f τ (foldNeg N flipColour β) ω :=
    fun ω ↦ (conj_mul_eq_wordProdC_foldNeg hτ β ω).symm
  simp only [hEq]
  exact hpos _ (measurable_wordProdPosC hf τ _) ⟨_, norm_wordProdPosC_le hC τ _⟩

/-- **Hypothesis (ii) of Lemma (17.9)**, complex: Cauchy–Schwarz for the reflected form applied to
the two halves of the word. -/
lemma norm_integral_wordProdC_sq_le [IsFiniteMeasure μ] (hτ : ∀ x, τ (τ x) = x)
    (hrefl : MeasurePreserving (genReflection N τ).toFun μ μ)
    (hpos : IsReflectionPositiveOn μ (genReflection N τ).toFun (torusPos N))
    (hf : ∀ n, Measurable (f n)) {C : ℝ} (hC : ∀ n x, ‖f n x‖ ≤ C)
    (β : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    ‖∫ ω, wordProdC f τ β ω ∂μ‖ ^ 2
      ≤ ‖∫ ω, wordProdC f τ (foldPos N flipColour β) ω ∂μ‖
        * ‖∫ ω, wordProdC f τ (foldNeg N flipColour β) ω ∂μ‖ := by
  have key := hpos.norm_reflectedForm_sq_le (genReflection N τ).measurable_toFun hrefl
    (genReflection_involutive hτ) (wordProdPosC_mem_boundedObservables hf hC τ
      (foldNeg N flipColour β)) (wordProdPosC_mem_boundedObservables hf hC τ β)
  simp only [reflectedForm, conj_mul_eq_wordProdC hτ, conj_mul_eq_wordProdC_foldNeg hτ,
    conj_mul_eq_wordProdC_foldPos hτ] at key
  have h₁ := integral_wordProdC_foldPos_nonneg (μ := μ) hτ hpos hf hC β
  have h₂ := integral_wordProdC_foldNeg_nonneg (μ := μ) hτ hpos hf hC β
  refine key.trans (le_of_eq ?_)
  rw [Complex.re_eq_norm.2 h₁, Complex.re_eq_norm.2 h₂, mul_comm]

/-- **Hypothesis (i) of Lemma (17.9)**: the periodicity of `μ`. -/
lemma integral_wordProdC_shift
    (hper : MeasurePreserving (shift E (1 : ZMod (2 * N))).toFun μ μ)
    (β : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    ∫ ω, wordProdC f τ (fun z ↦ β (z + 1)) ω ∂μ = ∫ ω, wordProdC f τ β ω ∂μ := by
  have hmp : MeasurePreserving (shift E (1 : ZMod (2 * N))).toMeasurableEquiv μ μ := hper
  have h := hmp.integral_comp' (wordProdC f τ β)
  have hcoe : ⇑(shift E (1 : ZMod (2 * N))).toMeasurableEquiv
      = (shift E (1 : ZMod (2 * N))).toFun := rfl
  rw [hcoe] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change (∏ z, letterFunC f τ (β (z + 1)) (ω z))
      = ∏ z, letterFunC f τ (β z) ((shift E (1 : ZMod (2 * N))).toFun ω z)
  refine Fintype.prod_equiv (Equiv.addRight (1 : ZMod (2 * N))) _ _ fun z ↦ ?_
  rw [Equiv.coe_addRight, shift_toFun_apply, add_sub_cancel_right]

/-- The right-hand side factors in dimension one are nonnegative: an alternating word is its own
fold. -/
lemma integral_prod_conj_spinIterate_nonneg (hτ : ∀ x, τ (τ x) = x)
    (hpos : IsReflectionPositiveOn μ (genReflection N τ).toFun (torusPos N))
    (hf : ∀ n, Measurable (f n)) {C : ℝ} (hC : ∀ n x, ‖f n x‖ ≤ C) (j : ZMod (2 * N)) :
    0 ≤ ∫ ω, ∏ i, (if Even i.val then f j (ω i) else conj (f j (τ (ω i)))) ∂μ := by
  have hnn := integral_wordProdC_foldPos_nonneg hτ hpos hf hC (altConfig N flipColour (j, false))
  rw [foldPos_altConfig] at hnn
  simpa only [wordProdC_altConfig] using hnn

/-- **The chessboard estimate for complex observables in dimension one** (Georgii (17.11),
`d = 1`, with the antilinear reflection): for a periodic finite law `μ` on `E^{ℤ/2N}`, invariant
under the generalized reflection `r̃` built from an involution `τ` of `E` and reflection positive
for it, and bounded measurable `f_i : E → ℂ`,
`‖μ(∏_i f_i ∘ σ_i)‖^{2N} ≤ ∏_j ‖μ(∏_i f_j^{[i]} ∘ σ_i)‖`, where `f_j^{[i]} = f_j` at the even sites
and `conj (f_j ∘ τ)` at the odd ones. -/
theorem norm_integral_prod_pow_le_complex [IsFiniteMeasure μ] (hτ : ∀ x, τ (τ x) = x)
    (hper : MeasurePreserving (shift E (1 : ZMod (2 * N))).toFun μ μ)
    (hrefl : MeasurePreserving (genReflection N τ).toFun μ μ)
    (hpos : IsReflectionPositiveOn μ (genReflection N τ).toFun (torusPos N))
    (hf : ∀ n, Measurable (f n)) {C : ℝ} (hC : ∀ n x, ‖f n x‖ ≤ C) :
    ‖∫ ω, ∏ i, f i (ω i) ∂μ‖ ^ (2 * N)
      ≤ ∏ j : ZMod (2 * N),
        ‖∫ ω, ∏ i, (if Even i.val then f j (ω i) else conj (f j (τ (ω i)))) ∂μ‖ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set D : (ZMod (2 * N) → ZMod (2 * N) × Bool) → ℝ :=
    fun β ↦ ‖∫ ω, wordProdC f τ β ω ∂μ‖ with hDdef
  have hD : ∀ β, 0 ≤ D β := fun _ ↦ norm_nonneg _
  have hDshift : ∀ β, D (fun z ↦ β (z + 1)) = D β := fun β ↦ by
    simp only [hDdef, integral_wordProdC_shift hper β]
  have hDCS : ∀ β, D β ^ 2 ≤ D (foldPos N flipColour β) * D (foldNeg N flipColour β) :=
    fun β ↦ norm_integral_wordProdC_sq_le hτ hrefl hpos hf hC β
  have main := pow_le_prod_of_chessboard (t := flipColour) (D := D) hN
    flipColour_involutive hD hDshift hDCS (fun z ↦ (z, false))
  have hlhs : D (fun z ↦ (z, false)) = ‖∫ ω, ∏ i, f i (ω i) ∂μ‖ := by
    simp only [hDdef, wordProdC_baseWord]
  have hrhs : ∀ j : ZMod (2 * N), D (altConfig N flipColour (j, false))
      = ‖∫ ω, ∏ i, (if Even i.val then f j (ω i) else conj (f j (τ (ω i)))) ∂μ‖ := fun j ↦ by
    simp only [hDdef, wordProdC_altConfig]
  rw [hlhs] at main
  exact main.trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ hrhs j))

end Measure

end Torus

/-! ### The `d`-dimensional torus -/

section Lattice

variable {E : Type*} [MeasurableSpace E] {N d : ℕ}

/-- **The copy of an observable at a site of the chessboard**: `g ∘ τ^i` at a site `i` of even
parity `∑ₖ iₖ`, and its complex conjugate at odd parity. -/
def chessCopy (τ : Fin d → E ≃ᵐ E) (g : E → ℂ) (i : Fin d → ZMod (2 * N)) (x : E) : ℂ :=
  if Even (∑ k, (i k).val) then g (tauPow τ i x) else conj (g (tauPow τ i x))

theorem measurable_chessCopy (τ : Fin d → E ≃ᵐ E) {g : E → ℂ} (hg : Measurable g)
    (i : Fin d → ZMod (2 * N)) : Measurable (chessCopy τ g i) := by
  unfold chessCopy
  split_ifs
  · exact hg.comp (measurable_tauPow τ i)
  · exact Complex.continuous_conj.measurable.comp (hg.comp (measurable_tauPow τ i))

theorem norm_chessCopy_le (τ : Fin d → E ≃ᵐ E) {g : E → ℂ} {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)
    (i : Fin d → ZMod (2 * N)) (x : E) : ‖chessCopy τ g i x‖ ≤ C := by
  unfold chessCopy
  split_ifs
  · exact hC _
  · rw [Complex.norm_conj]; exact hC _

/-- The copy at the site `0` is the observable itself. -/
@[simp] theorem chessCopy_zero (τ : Fin d → E ≃ᵐ E) (g : E → ℂ) (x : E) :
    chessCopy τ g (0 : Fin d → ZMod (2 * N)) x = g x := by
  have h : tauPow τ (0 : Fin d → ZMod (2 * N)) x = x := by
    induction d generalizing x with
    | zero => exact tauPow_zero _ _ _
    | succ d ih =>
        have ht : Fin.tail (0 : Fin (d + 1) → ZMod (2 * N)) = 0 := rfl
        rw [tauPow_succ, ht]
        simpa [spinIterate] using ih (fun k ↦ τ k.succ) x
  simp [chessCopy, h]

/-- In the direction `0`: the copy at `(i₀, i₁)` is the copy at `i₁` of the copy at `i₀`. -/
theorem chessCopy_cons (τ : Fin (d + 1) → E ≃ᵐ E) (g : E → ℂ) (i₀ : ZMod (2 * N))
    (i₁ : Fin d → ZMod (2 * N)) (x : E) :
    chessCopy τ g (Fin.cons i₀ i₁) x =
      if Even i₀.val then chessCopy (fun k ↦ τ k.succ) g i₁ (spinIterate (τ 0) i₀ x)
      else conj (chessCopy (fun k ↦ τ k.succ) g i₁ (spinIterate (τ 0) i₀ x)) := by
  simp only [chessCopy, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, tauPow_cons,
    Nat.even_add]
  by_cases h₀ : Even i₀.val <;> by_cases h₁ : Even (∑ k, (i₁ k).val) <;> simp [h₀, h₁]

/-! #### Transport of complex reflection positivity to the two views -/

variable {μ : Measure ((Fin (d + 1) → ZMod (2 * N)) → E)} {τ : Fin (d + 1) → E ≃ᵐ E}

lemma isReflectionPositiveOn_map_splitTail
    (hpos : ∀ k, IsReflectionPositiveOn μ (genReflectionAt N τ k).toFun (torusPosAt N k))
    (k : Fin d) :
    IsReflectionPositiveOn (μ.map splitTail)
      (genReflectionAt N (fun k ↦ coordInvolution (ZMod (2 * N)) (τ k.succ)) k).toFun
      (torusPosAt N k) :=
  IsReflectionPositiveOn.of_map measurable_splitTail (Transformation.measurable_toFun _)
    (fun ω ↦ (splitTail_genReflectionAt τ k ω).symm) fun G hG hb ↦
      hpos k.succ (G ∘ splitTail) (hG.comp (measurable_splitTail_cylinderEvents k))
        (hb.imp fun _ hC _ ↦ hC _)

lemma isReflectionPositiveOn_map_splitHead
    (hpos : IsReflectionPositiveOn μ (genReflectionAt N τ 0).toFun (torusPosAt N 0)) :
    IsReflectionPositiveOn (μ.map splitHead)
      (genReflection N (coordInvolution (Fin d → ZMod (2 * N)) (τ 0))).toFun (torusPos N) :=
  IsReflectionPositiveOn.of_map measurable_splitHead (Transformation.measurable_toFun _)
    (fun ω ↦ (splitHead_genReflectionAt τ ω).symm) fun G hG hb ↦
      hpos (G ∘ splitHead) (hG.comp measurable_splitHead_cylinderEvents)
        (hb.imp fun _ hC _ ↦ hC _)

lemma integral_map_splitHead_complex {g : (ZMod (2 * N) → (Fin d → ZMod (2 * N)) → E) → ℂ}
    (hg : Measurable g) : ∫ ω', g ω' ∂(μ.map splitHead) = ∫ ω, g (splitHead ω) ∂μ :=
  integral_map measurable_splitHead.aemeasurable hg.aestronglyMeasurable

lemma integral_map_splitTail_complex {g : ((Fin d → ZMod (2 * N)) → ZMod (2 * N) → E) → ℂ}
    (hg : Measurable g) : ∫ ω', g ω' ∂(μ.map splitTail) = ∫ ω, g (splitTail ω) ∂μ :=
  integral_map measurable_splitTail.aemeasurable hg.aestronglyMeasurable

lemma norm_prod_le_pow_card {ι : Type*} [Fintype ι] {g : ι → ℂ} {C : ℝ} (hg : ∀ i, ‖g i‖ ≤ C) :
    ‖∏ i, g i‖ ≤ C ^ Fintype.card ι := by
  rw [norm_prod]
  calc ∏ i, ‖g i‖ ≤ ∏ _i : ι, C := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hg i
    _ = C ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

/-- A product of copies along the direction `0`: the integrand of the right-hand side, viewed on
`(E^{Λ₁})^{Λ₀}`. -/
lemma prod_chessCopy_splitHead [NeZero N] (f : E → ℂ) (ω : (Fin (d + 1) → ZMod (2 * N)) → E) :
    ∏ i₀ : ZMod (2 * N), (if Even i₀.val then
        ∏ i₁, chessCopy (fun k ↦ τ k.succ) f i₁ (splitHead ω i₀ i₁)
      else conj (∏ i₁, chessCopy (fun k ↦ τ k.succ) f i₁
        (coordInvolution (Fin d → ZMod (2 * N)) (τ 0) (splitHead ω i₀) i₁))) =
      ∏ i, chessCopy τ f i (ω i) := by
  rw [prod_cons (fun i ↦ chessCopy τ f i (ω i))]
  refine Finset.prod_congr rfl fun i₀ _ ↦ ?_
  simp only [chessCopy_cons, splitHead_apply, coordInvolution_apply]
  by_cases h : Even i₀.val
  · simp [h, spinIterate]
  · simp [h, spinIterate, map_prod]

end Lattice

/-! ### Georgii's Theorem (17.11) for complex observables -/

section ChessboardPi

universe u

variable {N : ℕ} [NeZero N]

/-- **The chessboard estimate for complex observables, with norms on both sides**, by induction on
the dimension; see `norm_integral_prod_pow_le_pi_complex`. -/
theorem norm_integral_prod_pow_le_pi_norm_complex (d : ℕ) :
    ∀ (E : Type u) [MeasurableSpace E] (μ : Measure ((Fin d → ZMod (2 * N)) → E))
      [IsFiniteMeasure μ] (τ : Fin d → E ≃ᵐ E), (∀ k x, τ k (τ k x) = x) →
      (∀ j, MeasurePreserving (shift E j).toFun μ μ) →
      (∀ k, MeasurePreserving (genReflectionAt N τ k).toFun μ μ) →
      (∀ k, IsReflectionPositiveOn μ (genReflectionAt N τ k).toFun (torusPosAt N k)) →
      ∀ (f : (Fin d → ZMod (2 * N)) → E → ℂ), (∀ i, Measurable (f i)) →
      ∀ C : ℝ, (∀ i x, ‖f i x‖ ≤ C) →
      ‖∫ ω, ∏ i, f i (ω i) ∂μ‖ ^ ((2 * N) ^ d)
        ≤ ∏ j, ‖∫ ω, ∏ i, chessCopy τ (f j) i (ω i) ∂μ‖ := by
  induction d with
  | zero =>
      intro E _ μ _ τ hτ hper hrefl hpos f hf C hC
      have h0 : ∀ i : Fin 0 → ZMod (2 * N), i = 0 := fun i ↦ funext fun k ↦ k.elim0
      simp only [pow_zero, pow_one, Fintype.prod_unique]
      refine le_of_eq (congrArg _ (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)))
      have key : ∀ i : Fin 0 → ZMod (2 * N), f i (ω i) = chessCopy τ (f i) i (ω i) := fun i ↦ by
        rw [h0 i, chessCopy_zero]
      exact key _
  | succ d ih =>
      intro E _ μ _ τ hτ hper hrefl hpos f hf C hC
      -- Step A: the induction hypothesis on `(E^{Λ₀})^{Λ₁}`.
      set τ₁ : Fin d → (ZMod (2 * N) → E) ≃ᵐ (ZMod (2 * N) → E) :=
        fun k ↦ coordInvolution (ZMod (2 * N)) (τ k.succ) with hτ₁
      set g : (Fin d → ZMod (2 * N)) → (ZMod (2 * N) → E) → ℂ :=
        fun i₁ ζ ↦ ∏ i₀, f (Fin.cons i₀ i₁) (ζ i₀) with hg
      have hgm : ∀ i₁, Measurable (g i₁) := fun i₁ ↦
        Finset.measurable_prod _ fun i₀ _ ↦ (hf _).comp (measurable_pi_apply i₀)
      have hgC : ∀ i₁ ζ, ‖g i₁ ζ‖ ≤ C ^ (2 * N) := fun i₁ ζ ↦ by
        have := norm_prod_le_pow_card (g := fun i₀ ↦ f (Fin.cons i₀ i₁) (ζ i₀)) (C := C)
          fun i₀ ↦ hC _ _
        rwa [ZMod.card] at this
      have hτ₁' : ∀ k x, τ₁ k (τ₁ k x) = x := fun k x ↦ funext fun i₀ ↦ by simp [hτ₁, hτ]
      have hA := ih (ZMod (2 * N) → E) (μ.map splitTail) τ₁ hτ₁'
        (measurePreserving_shift_map_splitTail hper)
        (measurePreserving_genReflectionAt_map_splitTail hrefl)
        (isReflectionPositiveOn_map_splitTail hpos) g hgm _ hgC
      set A : (Fin d → ZMod (2 * N)) → ℂ := fun j₁ ↦
        ∫ ω, ∏ i₁, chessCopy τ₁ (g j₁) i₁ (splitTail ω i₁) ∂μ with hA_def
      set R : (Fin (d + 1) → ZMod (2 * N)) → ℂ :=
        fun j ↦ ∫ ω, ∏ i, chessCopy τ (f j) i (ω i) ∂μ with hR
      have hAL : ∫ ω', ∏ i₁, g i₁ (ω' i₁) ∂(μ.map splitTail) = ∫ ω, ∏ i, f i (ω i) ∂μ := by
        rw [integral_map_splitTail_complex (g := fun ω' ↦ ∏ i₁, g i₁ (ω' i₁))
          (Finset.measurable_prod _ fun i₁ _ ↦ (hgm i₁).comp (measurable_pi_apply i₁))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp only [hg, splitTail_apply]
        rw [prod_cons (fun i ↦ f i (ω i)), Finset.prod_comm]
      have hAR : ∀ j₁, ∫ ω', ∏ i₁, chessCopy τ₁ (g j₁) i₁ (ω' i₁) ∂(μ.map splitTail) = A j₁ := by
        intro j₁
        exact integral_map_splitTail_complex
          (Finset.measurable_prod _ fun i₁ _ ↦
            (measurable_chessCopy τ₁ (hgm j₁) i₁).comp (measurable_pi_apply i₁))
      rw [hAL] at hA
      simp only [hAR] at hA
      -- Step B: the one-dimensional case on `(E^{Λ₁})^{Λ₀}`.
      have hB : ∀ j₁, ‖A j₁‖ ^ (2 * N) ≤ ∏ j₀, ‖R (Fin.cons j₀ j₁)‖ := by
        intro j₁
        set τ₀ := coordInvolution (Fin d → ZMod (2 * N)) (τ 0) with hτ₀
        set F : ZMod (2 * N) → ((Fin d → ZMod (2 * N)) → E) → ℂ := fun i₀ ζ ↦
          ∏ i₁, chessCopy (fun k ↦ τ k.succ) (f (Fin.cons i₀ j₁)) i₁ (ζ i₁) with hF
        have hFm : ∀ i₀, Measurable (F i₀) := fun i₀ ↦ Finset.measurable_prod _ fun i₁ _ ↦
          (measurable_chessCopy _ (hf _) i₁).comp (measurable_pi_apply i₁)
        have hFC : ∀ i₀ ζ, ‖F i₀ ζ‖ ≤ C ^ ((2 * N) ^ d) := fun i₀ ζ ↦ by
          have := norm_prod_le_pow_card
            (g := fun i₁ ↦ chessCopy (fun k ↦ τ k.succ) (f (Fin.cons i₀ j₁)) i₁ (ζ i₁)) (C := C)
            fun i₁ ↦ norm_chessCopy_le _ (hC _) _ _
          rwa [card_pi_zmod] at this
        have hτ₀' : ∀ x, τ₀ (τ₀ x) = x := fun x ↦ funext fun i₁ ↦ by simp [hτ₀, hτ]
        have key := norm_integral_prod_pow_le_complex (μ := μ.map splitHead) (τ := τ₀) hτ₀'
          (measurePreserving_shift_map_splitHead hper)
          (measurePreserving_genReflection_map_splitHead hrefl)
          (isReflectionPositiveOn_map_splitHead (hpos 0)) hFm hFC
        have hBL : ∫ ω', ∏ i₀, F i₀ (ω' i₀) ∂(μ.map splitHead) = A j₁ := by
          rw [integral_map_splitHead_complex (g := fun ω' ↦ ∏ i₀, F i₀ (ω' i₀))
            (Finset.measurable_prod _ fun i₀ _ ↦ (hFm i₀).comp (measurable_pi_apply i₀))]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          simp only [hF, splitHead_apply, hτ₁, hg, chessCopy, tauPow_coordInvolution,
            splitTail_apply, map_prod]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i₁ _ ↦ ?_
          split_ifs <;> rfl
        have hBR : ∀ j₀, ∫ ω', ∏ i₀, (if Even i₀.val then F j₀ (ω' i₀)
              else conj (F j₀ (τ₀ (ω' i₀)))) ∂(μ.map splitHead) = R (Fin.cons j₀ j₁) := by
          intro j₀
          rw [integral_map_splitHead_complex
            (g := fun ω' ↦ ∏ i₀, (if Even i₀.val then F j₀ (ω' i₀)
              else conj (F j₀ (τ₀ (ω' i₀)))))
            (Finset.measurable_prod _ fun i₀ _ ↦ by
              split_ifs
              · exact (hFm j₀).comp (measurable_pi_apply i₀)
              · exact Complex.continuous_conj.measurable.comp
                  ((hFm j₀).comp (τ₀.measurable.comp (measurable_pi_apply i₀))))]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          exact prod_chessCopy_splitHead (τ := τ) (f (Fin.cons j₀ j₁)) ω
        rw [hBL] at key
        simp only [hBR] at key
        exact key
      calc ‖∫ ω, ∏ i, f i (ω i) ∂μ‖ ^ ((2 * N) ^ (d + 1))
          = (‖∫ ω, ∏ i, f i (ω i) ∂μ‖ ^ ((2 * N) ^ d)) ^ (2 * N) := by rw [pow_succ, pow_mul]
        _ ≤ (∏ j₁, ‖A j₁‖) ^ (2 * N) := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hA _
        _ = ∏ j₁, ‖A j₁‖ ^ (2 * N) := (Finset.prod_pow _ _ _).symm
        _ ≤ ∏ j₁, ∏ j₀, ‖R (Fin.cons j₀ j₁)‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun j₁ _ ↦ hB j₁
        _ = ∏ j, ‖R j‖ := by rw [prod_cons (fun j ↦ ‖R j‖), Finset.prod_comm]

variable {E : Type*} [MeasurableSpace E] {d : ℕ}
  {μ : Measure ((Fin (d + 1) → ZMod (2 * N)) → E)} {τ : Fin (d + 1) → E ≃ᵐ E}

/-- **The chessboard values are nonnegative**: `∏_i f^{[i]} ∘ σ_i` is, viewed on
`(E^{Λ₁})^{Λ₀}`, of the form `conj (h ∘ r̃_1) · h`, by reflection positivity in the direction
`0`. -/
theorem integral_prod_chessCopy_nonneg (hτ : ∀ k x, τ k (τ k x) = x)
    (hpos : IsReflectionPositiveOn μ (genReflectionAt N τ 0).toFun (torusPosAt N 0))
    {f : E → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    0 ≤ ∫ ω, ∏ i, chessCopy τ f i (ω i) ∂μ := by
  set τ₀ := coordInvolution (Fin d → ZMod (2 * N)) (τ 0) with hτ₀
  set F : ZMod (2 * N) → ((Fin d → ZMod (2 * N)) → E) → ℂ := fun _ ζ ↦
    ∏ i₁, chessCopy (fun k ↦ τ k.succ) f i₁ (ζ i₁) with hF
  have hFm : ∀ i₀, Measurable (F i₀) := fun i₀ ↦ Finset.measurable_prod _ fun i₁ _ ↦
    (measurable_chessCopy _ hf i₁).comp (measurable_pi_apply i₁)
  have hFC : ∀ i₀ ζ, ‖F i₀ ζ‖ ≤ C ^ ((2 * N) ^ d) := fun i₀ ζ ↦ by
    have := norm_prod_le_pow_card
      (g := fun i₁ ↦ chessCopy (fun k ↦ τ k.succ) f i₁ (ζ i₁)) (C := C)
      fun i₁ ↦ norm_chessCopy_le _ hC _ _
    rwa [card_pi_zmod] at this
  have hτ₀' : ∀ x, τ₀ (τ₀ x) = x := fun x ↦ funext fun i₁ ↦ by simp [hτ₀, hτ]
  have h := integral_prod_conj_spinIterate_nonneg (μ := μ.map splitHead) (τ := τ₀) hτ₀'
    (isReflectionPositiveOn_map_splitHead hpos) hFm hFC 0
  rw [integral_map_splitHead_complex
    (g := fun ω' ↦ ∏ i₀, (if Even i₀.val then F 0 (ω' i₀) else conj (F 0 (τ₀ (ω' i₀)))))
    (Finset.measurable_prod _ fun i₀ _ ↦ by
      split_ifs
      · exact (hFm 0).comp (measurable_pi_apply i₀)
      · exact Complex.continuous_conj.measurable.comp
          ((hFm 0).comp (τ₀.measurable.comp (measurable_pi_apply i₀))))] at h
  refine h.trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)))
  exact prod_chessCopy_splitHead (τ := τ) f ω

/-- **The chessboard estimate for complex observables** (Georgii (17.11) with the antilinear
reflection). Let `Λ = (ℤ/2N)^d`, `d ≥ 1`, and `μ` a finite measure on `E^Λ` which is periodic,
invariant under the generalized reflections `r̃_k` built from involutions `τ_k` of `E`, and
reflection positive for them in the complex sense (`RandomField.IsReflectionPositiveOn`). Then for
bounded measurable `f_i : E → ℂ`,
`‖μ(∏_i f_i ∘ σ_i)‖^{|Λ|} ≤ ∏_j μ(∏_i f_j^{[i]} ∘ σ_i)`, where `f_j^{[i]} = chessCopy τ f_j i` is
`f_j ∘ τ^i` at the sites of even parity and its conjugate at the odd ones; the factors on the
right are nonnegative reals (`integral_prod_chessCopy_nonneg`). -/
theorem norm_integral_prod_pow_le_pi_complex [IsFiniteMeasure μ] (hτ : ∀ k x, τ k (τ k x) = x)
    (hper : ∀ j, MeasurePreserving (shift E j).toFun μ μ)
    (hrefl : ∀ k, MeasurePreserving (genReflectionAt N τ k).toFun μ μ)
    (hpos : ∀ k, IsReflectionPositiveOn μ (genReflectionAt N τ k).toFun (torusPosAt N k))
    {f : (Fin (d + 1) → ZMod (2 * N)) → E → ℂ} (hf : ∀ i, Measurable (f i)) {C : ℝ}
    (hC : ∀ i x, ‖f i x‖ ≤ C) :
    ‖∫ ω, ∏ i, f i (ω i) ∂μ‖ ^ ((2 * N) ^ (d + 1))
      ≤ ∏ j, (∫ ω, ∏ i, chessCopy τ (f j) i (ω i) ∂μ).re :=
  (norm_integral_prod_pow_le_pi_norm_complex (d + 1) E μ τ hτ hper hrefl hpos f hf C hC).trans
    (le_of_eq (Finset.prod_congr rfl fun j _ ↦
      (Complex.re_eq_norm.2 (integral_prod_chessCopy_nonneg hτ (hpos 0) (hf j) (hC j))).symm))

end ChessboardPi

/-! ### Blocks -/

section Blocks

variable {E : Type*} [MeasurableSpace E] {N ℓ d : ℕ} [NeZero N]

lemma isReflectionPositiveOn_map_blockView {μ : Measure ((Fin d → ZMod (2 * (N * ℓ))) → E)}
    {τ : Fin d → E ≃ᵐ E}
    (hpos : ∀ k, IsReflectionPositiveOn μ (genReflectionAt (N * ℓ) τ k).toFun
      (torusPosAt (N * ℓ) k)) (k : Fin d) :
    IsReflectionPositiveOn (μ.map blockView) (genReflectionAt N (blockReflAt ℓ τ) k).toFun
      (torusPosAt N k) :=
  IsReflectionPositiveOn.of_map measurable_blockView (Transformation.measurable_toFun _)
    (fun ω ↦ (blockView_genReflectionAt τ k ω).symm) fun G hG hb ↦
      hpos k (G ∘ blockView) (hG.comp (measurable_blockView_cylinderEvents k))
        (hb.imp fun _ hC _ ↦ hC _)

variable {μ : Measure ((Fin (d + 1) → ZMod (2 * (N * ℓ))) → E)} {τ : Fin (d + 1) → E ≃ᵐ E}

omit [NeZero N] in
lemma integral_map_blockView_complex
    {g : ((Fin (d + 1) → ZMod (2 * N)) → (Fin (d + 1) → Fin ℓ) → E) → ℂ} (hg : Measurable g) :
    ∫ ω', g ω' ∂(μ.map blockView) = ∫ ω, g (blockView ω) ∂μ :=
  integral_map measurable_blockView.aemeasurable hg.aestronglyMeasurable

/-- The chessboard values of functions of blocks are nonnegative. -/
theorem integral_prod_chessCopy_blockView_nonneg (hτ : ∀ k x, τ k (τ k x) = x)
    (hpos : ∀ k, IsReflectionPositiveOn μ (genReflectionAt (N * ℓ) τ k).toFun
      (torusPosAt (N * ℓ) k))
    {f : ((Fin (d + 1) → Fin ℓ) → E) → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    0 ≤ ∫ ω, ∏ i, chessCopy (blockReflAt ℓ τ) f i (blockView ω i) ∂μ := by
  have h := integral_prod_chessCopy_nonneg (μ := μ.map blockView) (τ := blockReflAt ℓ τ)
    (fun k ζ ↦ blockReflAt_blockReflAt hτ k ζ) (isReflectionPositiveOn_map_blockView hpos 0) hf hC
  rwa [integral_map_blockView_complex
    (g := fun ω' ↦ ∏ i, chessCopy (blockReflAt ℓ τ) f i (ω' i)) (Finset.measurable_prod _
      fun i _ ↦ (measurable_chessCopy _ hf i).comp (measurable_pi_apply i))] at h

/-- **The chessboard estimate for complex functions of blocks.** Let `μ` be a finite measure on
`E^{(ℤ/2Nℓ)^d}`, `d ≥ 1`, periodic and, for every direction `k`, invariant under and reflection
positive (in the complex sense) for the reflection `r̃_k` between the sites built from an
involution `τ_k` of `E`. Then for bounded measurable `f_ι : E^{block} → ℂ`,
`‖μ(∏_ι f_ι(ω*_ι))‖^{(2N)^d} ≤ ∏_j μ(∏_ι f_j^{[ι]}(ω*_ι))`, `ω*_ι = blockView ω ι`, the copies
`f_j^{[ι]}` being carried by the block reflections and conjugated at the blocks of odd parity. -/
theorem norm_integral_prod_blockView_pow_le_complex [IsFiniteMeasure μ]
    (hτ : ∀ k x, τ k (τ k x) = x) (hper : ∀ j, MeasurePreserving (shift E j).toFun μ μ)
    (hrefl : ∀ k, MeasurePreserving (genReflectionAt (N * ℓ) τ k).toFun μ μ)
    (hpos : ∀ k, IsReflectionPositiveOn μ (genReflectionAt (N * ℓ) τ k).toFun
      (torusPosAt (N * ℓ) k))
    {f : (Fin (d + 1) → ZMod (2 * N)) → ((Fin (d + 1) → Fin ℓ) → E) → ℂ}
    (hf : ∀ i, Measurable (f i)) {C : ℝ} (hC : ∀ i x, ‖f i x‖ ≤ C) :
    ‖∫ ω, ∏ i, f i (blockView ω i) ∂μ‖ ^ ((2 * N) ^ (d + 1)) ≤
      ∏ j, (∫ ω, ∏ i, chessCopy (blockReflAt ℓ τ) (f j) i (blockView ω i) ∂μ).re := by
  have h := norm_integral_prod_pow_le_pi_complex (μ := μ.map blockView) (τ := blockReflAt ℓ τ)
    (fun k ζ ↦ blockReflAt_blockReflAt hτ k ζ) (measurePreserving_shift_map_blockView hper)
    (measurePreserving_genReflectionAt_map_blockView hrefl)
    (isReflectionPositiveOn_map_blockView hpos) hf hC
  rwa [integral_map_blockView_complex (g := fun ω' ↦ ∏ i, f i (ω' i))
      (Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)),
    Finset.prod_congr rfl fun j _ ↦ congrArg Complex.re
      (integral_map_blockView_complex
        (g := fun ω' ↦ ∏ i, chessCopy (blockReflAt ℓ τ) (f j) i (ω' i))
        (Finset.measurable_prod _ fun i _ ↦
          (measurable_chessCopy _ (hf j) i).comp (measurable_pi_apply i)))] at h

end Blocks

end MeasureTheory.GibbsMeasure
