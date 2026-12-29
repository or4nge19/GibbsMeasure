/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSubstitutionCopyLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverDiracPrimitiveCopy

/-!
# The first family `G₁` of the first localization along the common lift at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13261–13262 at `k ≥ 1` ("It identifies
every `M_k(X, B_i(t))`, `X ⊆ U_i`"): the first family
`G₁(σ, X) = ⟨Ψ̄, M(X, B + Z) Ψ⟩ - ⟨Ψ̄, M(X, B) Ψ⟩` on the unit labels, read under the signed
generator map `copyFirstLegMap`.

* `Extraction.map_copyFirstLegMap_gaussianForm_fromBlocks`: a quadratic form on the unit labels
  goes to the quadratic form of the copy, when the matrix of the top torus is the signed pullback
  of that of the smaller torus (`copySign` of the unit copy at the row and at the column).
* `Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_zero`: the clause `i = 0` of the
  ingredient `hV`, REDUCED to that matrix identity for `M_k` at two connections.
* `OddCover.latticeFermionSign_mul_latticeFermionSign_mul_eq_fermionSign`: for odd `J` the sign
  `σ_N(z) σ_{J N}(z)` of the copy is the antiperiodic sign of the cover at the reduction of `z`.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

namespace OddCover

/-- **For odd `J` the sign of the copy is the antiperiodic sign of the cover** ([CV1, §4.1]: the
antiperiodic characters at the sides `N` and `J N` agree for odd `J`): for a covering site `z`,
`σ_N(z) σ_{J N}(z)` is `fermionSign` of the reduction of `z` to `(ℤ/J N)^ι` (`⌊z/N⌋ = J ⌊z/(J N)⌋ +
⌊(z mod J N)/N⌋` and `J + 1` is even). -/
theorem latticeFermionSign_mul_latticeFermionSign_mul_eq_fermionSign {ι : Type*} [Fintype ι]
    {J N : ℕ} [NeZero J] [NeZero N] (hJ : Odd J) (z : ι → ℤ) :
    latticeFermionSign N z * latticeFermionSign (J * N) z =
      fermionSign J N (latticeProj (J * N) z) := by
  obtain ⟨j, hj⟩ := hJ
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have key : ∀ μ, z μ / (N : ℤ) + z μ / ((J * N : ℕ) : ℤ) =
      (((latticeProj (J * N) z μ).val / N : ℕ) : ℤ) +
        2 * ((j + 1) * (z μ / ((J * N : ℕ) : ℤ))) := by
    intro μ
    have hv : (((latticeProj (J * N) z μ).val : ℕ) : ℤ) = z μ % ((J * N : ℕ) : ℤ) :=
      ZMod.val_intCast (z μ)
    rw [Int.natCast_ediv, hv]
    have he := Int.emod_add_mul_ediv (z μ) ((J * N : ℕ) : ℤ)
    have hz : z μ = z μ % ((J * N : ℕ) : ℤ) + (N : ℤ) * (J * (z μ / ((J * N : ℕ) : ℤ))) := by
      rw [Nat.cast_mul] at he ⊢
      linear_combination -he
    have hd : z μ / (N : ℤ) = z μ % ((J * N : ℕ) : ℤ) / N + J * (z μ / ((J * N : ℕ) : ℤ)) := by
      conv_lhs => rw [hz]
      rw [Int.add_mul_ediv_left _ _ hN]
    rw [hd, hj]
    push_cast
    ring
  simp only [latticeFermionSign, fermionSign]
  rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun μ _ ↦ key μ, Finset.sum_add_distrib, Int.negOnePow_add,
    ← Finset.mul_sum, Int.negOnePow_two_mul, mul_one, ← Nat.cast_sum,
    Int.cast_negOnePow_natCast]

end OddCover

namespace Extraction

open OddCover

variable {N₁ N₂ Nu₁ Nu₂ sc : ℕ} {Bu B : Finset (Fin 3 → ℤ)} {s : Type*}

/-- PREMISE, said first: `hM`, the matrix `M₂` of the top torus is the signed pullback of `M₁`,
`M₂(a, a') = σ(a) σ(a') M₁(r a, r a')` with `r` the reduction of the unit sites and `σ` the sign
`copySign` of the copy of `B_u` (zero off the copy).
**A quadratic form on the unit labels along the signed generator map** (the unit-label block of
`gaussianForm` in the first family `G₁`, NLM1 eq:rgnl-G1; QED3.tex 31a47c5 l.13261–13262 at
`k ≥ 1`): `copyFirstLegMap` carries `-⟨Ψ̄, M₁ Ψ⟩` on the unit labels of the smaller torus to
`-⟨Ψ̄, M₂ Ψ⟩` on the unit labels of the top torus (`copyFirstLegMap_eq_pairMap`,
`map_pairMap_gaussianForm`). -/
theorem map_copyFirstLegMap_gaussianForm_fromBlocks [NeZero N₁] [NeZero N₂] [NeZero Nu₁]
    [NeZero Nu₂] (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) [Fintype s]
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))]
    (M₁ : Matrix ((Fin 3 → ZMod Nu₁) × s) ((Fin 3 → ZMod Nu₁) × s) ℂ)
    (M₂ : Matrix ((Fin 3 → ZMod Nu₂) × s) ((Fin 3 → ZMod Nu₂) × s) ℂ)
    (hM : ∀ a a' : (Fin 3 → ZMod Nu₂) × s, M₂ a a' =
      copySign Nu₁ Nu₂ Bu a.1 * copySign Nu₁ Nu₂ Bu a'.1 *
        M₁ (torusReduce (Fin 3) hNu a.1, a.2) (torusReduce (Fin 3) hNu a'.1, a'.2)) :
    map (copyFirstLegMap hN hNu Bu B sc s)
        (gaussianForm (fromBlocks M₁ 0 0 0 : Matrix (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))
          (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁)) ℂ)) =
      gaussianForm (fromBlocks M₂ 0 0 0 : Matrix (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))
        (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂)) ℂ) := by
  classical
  rw [copyFirstLegMap_eq_pairMap, map_pairMap_gaussianForm]
  congr 1
  ext l l'
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, copyFirstLegMap_apply,
    Pi.single_apply, toLex_inj, Prod.mk.injEq, and_true, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  rcases l with a | x | π <;> rcases l' with a' | x' | π' <;> simp [fromBlocks, hM]
  ring

/-- PREMISES, said first: `hM`, `hMZ`, the local Dirac primitive `M_k(X₂, ·)` of the top torus is
the signed pullback of `M_k(X₁, ·)` of the smaller torus (signs `copySign` of the copy of `B_u`,
zero off the copy), at the connections `A_i + 𝒞_i` and at `A_i + 𝒞_i + Z_i(s'_i)`
(`weakenedDiracPrimitive_apply_eq_signed_of_cover`, `Renormalization/DiracPrimitiveSignedCover`,
is that identity on two tori over a covering polymer).
**The first family `G₁` along the signed generator map** (NLM1 eq:rgnl-G1; QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13261–13262 at `k ≥ 1`): `copyFirstAlgMap` carries
`G₁(σ₁, X₁) = ⟨Ψ̄, M(X₁, B₁ + Z₁) Ψ⟩ - ⟨Ψ̄, M(X₁, B₁) Ψ⟩` of the smaller torus to `G₁(σ₂, X₂)` of
the top torus. This is the clause `i = 0` of the ingredient `hV` of
`map_chamberFiniteActivity_copyLift`, REDUCED to the two matrix identities (not discharged). -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_zero {n L K₁ K₂ K₁' K₂' : ℕ} [NeZero n]
    [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero K₁] [NeZero K₂] (hN : N₁ ∣ N₂) [DecidableEq s]
    [Fintype s] {Bc₁ Bc₂ : Type*} [DecidableEq Bc₁] [DecidableEq Bc₂]
    [LinearOrder (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (n * N₂) sc s (Fin 3 → ZMod N₂))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p₁ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * N₁))) (p₂ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * N₂)))
    (β₁ : (Fin 3 → ZMod (n * N₁)) → Fin 3 → ZMod N₁)
    (β₂ : (Fin 3 → ZMod (n * N₂)) → Fin 3 → ZMod N₂) (m : ℝ) (Γ : Matrix s s ℂ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (n * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * N₁)) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (n * N₂)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * N₂)) × SignedPerm (Fin 3) → ℂ))
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (ψ₁ : (CubicalCell (Fin 3 → ZMod (n * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (ψ₂ : (CubicalCell (Fin 3 → ZMod (n * N₂)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₂) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (V V' : Matrix s s ℂ)
    (Z₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ)
    (A₁ C₁ : LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ)
    (A₂ C₂ : LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ)
    (E₁ : Finset (Fin 3 → ZMod K₁) →
      (LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (E₂ : Finset (Fin 3 → ZMod K₂) →
      (LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod K₁) →
      ExteriorAlgebra ℂ (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod K₂) →
      ExteriorAlgebra ℂ (FirstLeg (n * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (X₁ : Finset (Fin 3 → ZMod K₁)) (X₂ : Finset (Fin 3 → ZMod K₂))
    (σ₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁) → ℂ)
    (σ₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂) → ℂ)
    (hM : ∀ e e' : (Fin 3 → ZMod N₂) × s,
      weakenedDiracCell (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' ℓ₁ (A₂ + C₂) X₂ e e' =
        copySign N₁ N₂ Bu e.1 * copySign N₁ N₂ Bu e'.1 *
          weakenedDiracCell (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' ℓ₁ (A₁ + C₁) X₁
            (torusReduce (Fin 3) hN e.1, e.2) (torusReduce (Fin 3) hN e'.1, e'.2))
    (hMZ : ∀ e e' : (Fin 3 → ZMod N₂) × s,
      weakenedDiracCell (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' ℓ₁
          (A₂ + C₂ + Z₂ fun i ↦ σ₂ (.inl i)) X₂ e e' =
        copySign N₁ N₂ Bu e.1 * copySign N₁ N₂ Bu e'.1 *
          weakenedDiracCell (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' ℓ₁
            (A₁ + C₁ + Z₁ fun i ↦ σ₁ (.inl i)) X₁
            (torusReduce (Fin 3) hN e.1, e.2) (torusReduce (Fin 3) hN e'.1, e'.2)) :
    copyFirstAlgMap (mul_dvd_mul_left n hN) hN Bu B sc s
        (map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ V V' Z₁ A₁ C₁ E₁ y₁ 0 X₁
            σ₁)) =
      map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ V V' Z₂ A₂ C₂ E₂ y₂ 0 X₂
          σ₂) := by
  rw [copyFirstAlgMap_map_inr]
  refine congrArg _ ?_
  simp only [weakenedFirstFamily, Matrix.cons_val_zero, map_sub]
  rw [map_copyFirstLegMap_gaussianForm_fromBlocks (mul_dvd_mul_left n hN) hN _ _ hM,
    map_copyFirstLegMap_gaussianForm_fromBlocks (mul_dvd_mul_left n hN) hN _ _ hMZ]

end Extraction

end AbelianGauge
