/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferTwoSpace

/-!
# Block kernels on two disjoint unions over the same pieces

Two families of mirror spaces `Z' q`, `Z q` and of Fock blocks `Φ' q`, `Φ q` over the SAME
pieces `q : O`, related piece by piece by measure-preserving maps `ρ q : Z' q ≃ᵐ Z q` and
bijections `f q : Φ' q ≃ Φ q`. A block kernel from the piece `a` to the piece `b` of the second
family which is the block `(a, b)` of the first read through `ρ`, `f` and unimodular signs has the
same Schatten norms at every exponent
(`MeasureTheory.schattenNorm_transferOp_sigmaKernel_eq_of_sigmaCongrRight`).

This is the case `κ = id` of `MeasureTheory.schattenNorm_transferOp_sigmaKernel_eq_of_sigmaCongr`
stated without a bijection of the pieces (`MeasurableEquiv.sigmaCongrRight`): a base change
`κ = Equiv.refl O` inside the dependent types `Z (κ a)` is avoided. It transports a slab operator
between two class systems of mirrors that agree on the classes of the slab and differ elsewhere
([LP1] `prop:unequal-slabs`, proof L4297–4299, archived `QED3/OLD/…/LPM1.tex`, e9825ce: the slab
operator depends on the levels of the slab, not on the class system presenting the chain).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2
  `eq:slab-operator-rules`; archived `QED3/OLD/…/LPM1.tex` §10.
-/

@[expose] public section

open scoped Matrix

namespace MeasureTheory

section SigmaCongrRight

variable {O : Type*} {Z Z' : O → Type*} [∀ q, MeasurableSpace (Z q)]
  [∀ q, MeasurableSpace (Z' q)] {S : Type*} [MeasurableSpace S] {ν : Measure S}
  {Φ Φ' : O → Type*} [MeasurableSpace (Σ q, Φ q)] [Countable (Σ q, Φ q)]
  [MeasurableSingletonClass (Σ q, Φ q)] [MeasurableSpace (Σ q, Φ' q)] [Countable (Σ q, Φ' q)]
  [MeasurableSingletonClass (Σ q, Φ' q)] [DecidableEq O] [∀ q, Zero (Z q)] [∀ q, Zero (Z' q)]

omit [MeasurableSpace S]
  [MeasurableSpace (Σ q, Φ q)] [Countable (Σ q, Φ q)] [MeasurableSingletonClass (Σ q, Φ q)]
  [MeasurableSpace (Σ q, Φ' q)] [Countable (Σ q, Φ' q)]
  [MeasurableSingletonClass (Σ q, Φ' q)] in
/-- **The block kernels of two families over the same pieces**, entrywise: the block `(a, b)` of
the second family is the block `(a, b)` of the first read through the maps `ρ` of the pieces and
the relabelings `f` of the Fock blocks, with the signs `σ_B` of the lower and `σ_A` of the upper
Fock states. -/
theorem sigmaKernel_eq_mul_mul_of_sigmaCongrRight (ρ : ∀ c, Z' c ≃ᵐ Z c) (f : ∀ c, Φ' c ≃ Φ c)
    (σA σB : ∀ c, Φ' c → ℂ) {a b : O} {E : Z a → S → Z b → Matrix (Φ a) (Φ b) ℂ}
    {E' : Z' a → S → Z' b → Matrix (Φ' a) (Φ' b) ℂ}
    (hrel : ∀ z w z' K K'', E' z w z' K K'' =
      σB a K * E (ρ a z) w (ρ b z') (f a K) (f b K'') * σA b K'')
    (x : Σ q, Z' q) (w : S) (x' : Σ q, Z' q) (I' I : Σ q, Φ' q) :
    sigmaKernel a b (fun z w z' ↦ (Matrix.sigmaBlock a b (E' z w z'))ᵀ) x w x' I' I =
      σA I'.1 I'.2 * sigmaKernel a b (fun z w z' ↦ (Matrix.sigmaBlock a b (E z w z'))ᵀ)
        ⟨x.1, ρ x.1 x.2⟩ w ⟨x'.1, ρ x'.1 x'.2⟩ ⟨I'.1, f I'.1 I'.2⟩ ⟨I.1, f I.1 I.2⟩ *
          σB I.1 I.2 := by
  obtain ⟨c, z⟩ := x
  obtain ⟨c', z'⟩ := x'
  obtain ⟨d', K''⟩ := I'
  obtain ⟨d, K⟩ := I
  by_cases hc : c = a ∧ c' = b
  · obtain ⟨rfl, rfl⟩ := hc
    rw [sigmaKernel_mk, sigmaKernel_mk, Matrix.transpose_apply, Matrix.transpose_apply]
    by_cases hd : d = c ∧ d' = c'
    · obtain ⟨rfl, rfl⟩ := hd
      rw [Matrix.sigmaBlock_apply_mk, Matrix.sigmaBlock_apply_mk, hrel]
      ring
    · simp only [Matrix.sigmaBlock, Matrix.of_apply, hd, dite_false, mul_zero, zero_mul]
  · rw [sigmaKernel_of_not _ _ _ hc, sigmaKernel_of_not _ _ _ hc]
    simp

variable (ζ : ∀ q, Measure (Z q)) (ζ' : ∀ q, Measure (Z' q)) [∀ q, SigmaFinite (ζ q)]
  [∀ q, SigmaFinite (ζ' q)] [Finite O]

omit [DecidableEq O] [∀ q, Zero (Z q)] [∀ q, Zero (Z' q)] [∀ q, SigmaFinite (ζ q)] in
/-- **The relabeling of the mirror data over the same pieces is measure preserving**
(`MeasurePreserving.sigmaCongrRight`, counting measure on the Fock blocks). -/
theorem measurePreserving_sigmaCongrRight_prodCongr_ofCountable (ρ : ∀ c, Z' c ≃ᵐ Z c)
    (hρ : ∀ c, MeasurePreserving (ρ c) (ζ' c) (ζ c)) (f : ∀ c, Φ' c ≃ Φ c) :
    MeasurePreserving ((MeasurableEquiv.sigmaCongrRight ρ).prodCongr
        (MeasurableEquiv.ofCountable (Equiv.sigmaCongrRight f)))
      ((Measure.sigma ζ').prod (Measure.count : Measure (Σ q, Φ' q)))
      ((Measure.sigma ζ).prod (Measure.count : Measure (Σ q, Φ q))) :=
  (MeasurePreserving.sigmaCongrRight ρ hρ).prod
    (MeasurableEquiv.measurePreserving_count (MeasurableEquiv.ofCountable _))

/-- **Block kernels over the same pieces, Schatten norms**: if the block `(a, b)` of the second
family is the block `(a, b)` of the first read through measure-preserving maps `ρ` of the pieces,
relabelings `f` of the Fock blocks and unimodular signs `σ_A`, `σ_B`
(`sigmaKernel_eq_mul_mul_of_sigmaCongrRight`), the two block operators have the same Schatten
norms at every exponent (`schattenNorm_transferOp_eq_of_relabel`), with no integrability
hypothesis. -/
theorem schattenNorm_transferOp_sigmaKernel_eq_of_sigmaCongrRight (ρ : ∀ c, Z' c ≃ᵐ Z c)
    (hρ : ∀ c, MeasurePreserving (ρ c) (ζ' c) (ζ c)) (f : ∀ c, Φ' c ≃ Φ c)
    (σA σB : ∀ c, Φ' c → ℂ) (hσA : ∀ c K, ‖σA c K‖ = 1) (hσB : ∀ c K, ‖σB c K‖ = 1) {a b : O}
    {E : Z a → S → Z b → Matrix (Φ a) (Φ b) ℂ} {E' : Z' a → S → Z' b → Matrix (Φ' a) (Φ' b) ℂ}
    (hrel : ∀ z w z' K K'', E' z w z' K K'' =
      σB a K * E (ρ a z) w (ρ b z') (f a K) (f b K'') * σA b K'') (p : ℝ) :
    (transferOp ν (Measure.sigma ζ')
        (sigmaKernel a b fun z w z' ↦ (Matrix.sigmaBlock a b (E' z w z'))ᵀ)).schattenNorm p =
      (transferOp ν (Measure.sigma ζ)
        (sigmaKernel a b fun z w z' ↦ (Matrix.sigmaBlock a b (E z w z'))ᵀ)).schattenNorm p :=
  schattenNorm_transferOp_eq_of_relabel
    ((MeasurableEquiv.sigmaCongrRight ρ).prodCongr
      (MeasurableEquiv.ofCountable (Equiv.sigmaCongrRight f)))
    ((MeasurableEquiv.sigmaCongrRight ρ).prodCongr
      (MeasurableEquiv.ofCountable (Equiv.sigmaCongrRight f)))
    (measurePreserving_sigmaCongrRight_prodCongr_ofCountable ζ ζ' ρ hρ f)
    (measurePreserving_sigmaCongrRight_prodCongr_ofCountable ζ ζ' ρ hρ f) _ _
    ((measurable_of_countable fun I : Σ q, Φ' q ↦ σA I.1 I.2).comp measurable_snd)
    (fun _ ↦ hσA _ _) ((measurable_of_countable fun I : Σ q, Φ' q ↦ σB I.1 I.2).comp measurable_snd)
    (fun _ ↦ hσB _ _)
    (fun x w x' I' I ↦ sigmaKernel_eq_mul_mul_of_sigmaCongrRight ρ f σA σB hrel x w x' I' I) p

end SigmaCongrRight

end MeasureTheory
