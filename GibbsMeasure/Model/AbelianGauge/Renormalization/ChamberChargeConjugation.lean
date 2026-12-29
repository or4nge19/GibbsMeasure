/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationPairKernel
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LocalSubstitution
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSubvolume

/-!
# The charge conjugation of the chamber local terms

The local interaction terms `I(X) = 𝓔^r(X) - 1_{X = □} m' ⟨ψ̄, ψ⟩_□` of NLM1's vertex `𝒱(X)`
(QED3.tex:12414–12421 at 31a47c5) are charge symmetric, `Cg I(X; -ζ) = I(X; ζ)` (the part of the
symmetry of `𝒱` asserted at :12422–12423 carried by the old generators), for the charge
conjugation `Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ` of the first-localization generators
(`legSpinSubst firstLegChart`, QED3.tex:8637–8644) with RN1's `𝖢 = iγ₂` (QED3.tex:8533–8537),
when the incoming activity lies in `K_k^{x,ℂ}`: the premise `hi` of
`isChargeConjugate_fluctuationActivity_of_val_eq` at the chamber data.

* `IsChargeConjugate.map_sum`: the requirement passes to finite sums over polymers.
* `map_monomialSubst_diagBilin_one`: a monomial charge conjugation with `c_β² = 1` fixes the mass
  form; `IsChargeConjugate.localInteraction`: hence it keeps the charge requirement of the local
  terms.
* `IsChargeConjugate.map_extendByZero_inr`: the extension by zero from the chamber legs carries
  the chamber charge requirement to the first-localization one.
* `smul_chamberGamma_one_mul_self`, `smul_chamberGamma_one_apply_eq_zero`,
  `smul_chamberGamma_one_apply_mul_self`: RN1's `𝖢 = iγ₂` squares to `-1`, is monomial on the
  graph of `sumCongr (swap 0 1) (swap 0 1)`, with entries `±1` there.
* `isChargeConjugate_localInteraction_remainderFamily`,
  `isChargeConjugate_localInteraction_of_mem_chamberActivitySpace`: the local terms built from the
  remainder of the extension of `𝓔 ∈ K_k^{x,ℂ}` are charge symmetric on the connection domain.
* `ExteriorAlgebra.transpose_mul_shiftRows`, `legSpinSubst_comp_pairMap_shiftRows_conj`,
  `evalMatrix_one_kronecker_mul_mul`, `barWeakenedSharpShift_eq_mul_mul`,
  `legSpinSubst_comp_pairMap_shiftRows_weakenedSharpShift_neg`: the sharp shifts of `G₂`, `G₃` at
  `-B` are carried by `Cg` to those at `B` (QED3.tex:12392–12393).
* `IsChargeConjugate.univ_of_eq_add`,
  `isChargeConjugate_univ_remainderFamily_of_mem_chamberActivitySpace`,
  `map_legSpinSubst_localInteraction_zero_chamber`: the premises `hE`, `hy` below at the chamber.
* `map_legSpinSubst_localInteraction_neg_chamber`,
  `map_legSpinSubst_sum_firstActivity_add_localInteraction_neg_chamber`: the premise `ha` of
  `isChargeConjugate_fluctuationActivity_of_val_eq` at the chamber spinors (reduction to `hE`,
  `hy`).
* `map_legSpinSubst_weakenedFirstFamily_neg`, `map_legSpinSubst_firstActivity_neg` (reduction of
  `Cg E_{≤3}(X; -A, -𝒞, -ζ) = E_{≤3}(X; A, 𝒞, ζ)`, QED3.tex:12400–12404, to the charge of `𝓔`
  and of the mass term on all connection pairs).
* `legSpinSubst_swap_single`, `map_legSpinSubst_swap_gaussianForm`: `Cg` on a generator and on a
  quadratic form `-⟨ψ̄, D ψ⟩` (anticommuting the transformed legs).
* `map_legSpinSubst_gaussianForm_weakenedDiracCell_neg` (`_chamber`): `Cg ⟨Ψ̄, M(X, -B) Ψ⟩ =
  ⟨Ψ̄, M(X, B) Ψ⟩` (QED3.tex:12394, :12397–12398), the quadratic forms of the first family `G₁`.
* `legSpinSubst_apply_eq_sum`, `legSpinSubst_swap_comp_pairMap`: the spin–bar substitution is
  `(1 ⊗ M)ᵀ` read through the chart on each bar; with the bar swap it intertwines `pairMap P Q` and
  `pairMap P' Q'` when `(1 ⊗ C')ᵀ Q = P' (1 ⊗ C')ᵀ` and `(1 ⊗ C)ᵀ P = Q' (1 ⊗ C)ᵀ`.
* `ExteriorAlgebra.transpose_mul_substRows`: `Gᵀ substRows U T = substRows U T' Gᵀ` when `G` keeps
  `U` and its complement and `T G = G T'` on the rows of `U`.
* `submatrix_firstLegChart_one_kronecker`, `substitutionRows_eq_fromBlocks`,
  `substitutionRows_barRow`: `1 ⊗ C` on the first-localization legs is block diagonal, and the
  barred rows `C' T C` give the substitution rows `(1 ⊗ C') R (1 ⊗ C)`.
* `legSpinSubst_comp_localSubstitutionMap_barRow`,
  `legSpinSubst_comp_reconstructionSubstitutionMap_neg` (`_chamber`),
  `map_legSpinSubst_reconstructionSubstitution_neg`: `Cg sub_{Y,-B} = sub_{Y,B} Cg`
  (QED3.tex:10938–10939).
* `isChargeConjugate_chamberFluctuationLogarithm_of_val_eq` (reduction of eq:rgnl-charge-symmetry
  at the chamber data, QED3.tex:12405–12494, to the lift identity of the local terms): every
  premise of `isChargeConjugate_fluctuationActivity_of_val_eq` but the value of the continuous lifts
  is discharged at the chamber blocks and the source's polymer families.
* Two incoming families (`Cg 𝓔'(X; -ζ) = 𝓔(X; ζ)`) in
  `map_legSpinSubst_localInteraction_neg_chamber`, `map_legSpinSubst_weakenedFirstFamily_neg`,
  `map_legSpinSubst_firstActivity_neg` and
  `map_legSpinSubst_sum_firstActivity_add_localInteraction_neg_chamber` (`𝓔' = 𝓔` is the charge
  symmetry).
* `weakenedDiracCell_add_of_period`, `weakenedSharpShift_add_of_period`,
  `barWeakenedSharpShift_add_of_period`, `weakenedFluctuationField_add_of_period`,
  `barWeakenedFluctuationField_add_of_period`, `reconstructionSubstitutionMap_add_of_period`,
  `weakenedFirstFamily_add_of_period`, `AffineSignedPerm.expPhaseC_add_of_map_eq_zero`: a period `D`
  of the fermion readings (`ψ_c`, `e^{iqB}`, `τ`, `τ_k`, `U_B`) is a period of every fermion object;
  the first families at `(A + D, 𝒞; 𝓔)` are those at `(A, 𝒞; 𝓔(· + D))`.
* `map_legSpinSubst_sum_firstActivity_add_localInteraction_add_neg_chamber`,
  `gaussianMoment_weakenedFluctuationField_add_neg_vertex`,
  `isChargeConjugate_chamberFluctuationLogarithm_add_of_val_eq`: the charge reduction at a shifted
  first connection (activity at `(𝒜 + D₀, 𝒞)`, fermions at `𝒜 + D₀ + 𝒞`, `2 D₀` a period of the
  readings) — the antiperiodic chain at `D₀ = A_χ` (ChamberAntiperiodicCharge); the unshifted
  reduction is its case `D₀ = 0`.

## References

* [NL1] *Nonlinear localization*, `QED3/Submanuscripts/NL1/NLM1.tex`; QED3.tex 31a47c5,
  :12414–12421 (the vertex `𝒱(X)` and its local terms), :12422–12423 (its charge symmetry),
  :10930–10949 (eq:rg-step-substitution-covariances and its check).
* [RN1] *Renormalization step*, `QED3/Submanuscripts/RN1/RNM1.tex`, §2.1–2.2.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Extraction

/-- **The charge requirement passes to sums over polymers**: `Cg ∑_{X ∈ 𝒳} 𝓔(X; -ζ) =
∑_{X ∈ 𝒳} 𝓔(X; ζ)` on the domain. -/
theorem IsChargeConjugate.map_sum {C D G : Type*} [AddCommGroup D] {cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)}
    {dom : Set D} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsChargeConjugate cg dom E) (𝒳 : Finset (Finset C)) {ζ : D} (hζ : ζ ∈ dom) :
    map cg (∑ X ∈ 𝒳, E X (-ζ)) = ∑ X ∈ 𝒳, E X ζ := by
  rw [_root_.map_sum]
  exact sum_congr rfl fun X _ ↦ hE X ζ hζ

/-- **A charge requirement on a symmetric domain holds everywhere** for a family `F = E + c` whose
part `E` is charge conjugate on the domain and vanishes off it (an extension by zero), when the
domain contains `0`: off the domain both `E(X; ζ)` and `E(X; -ζ)` vanish, and `Cg c = c` is the
requirement at `ζ = 0`. -/
theorem IsChargeConjugate.univ_of_eq_add {C D G : Type*} [AddCommGroup D]
    {cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom : Set D} {F E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    {c : Finset C → ExteriorAlgebra ℂ (G → ℂ)} (hF : IsChargeConjugate cg dom F)
    (hFE : ∀ X ζ, F X ζ = E X ζ + c X) (hE : IsChargeConjugate cg dom E) (h0 : (0 : D) ∈ dom)
    (hneg : ∀ ζ ∈ dom, -ζ ∈ dom) (hz : ∀ X, ∀ ζ ∉ dom, E X ζ = 0) :
    IsChargeConjugate cg Set.univ F := by
  intro X ζ _
  by_cases hζ : ζ ∈ dom
  · exact hF X ζ hζ
  · have hζ' : -ζ ∉ dom := fun h ↦ hζ (by simpa using hneg _ h)
    have hc : map cg (c X) = c X := by
      have h1 := hF X 0 h0
      have h2 := hE X 0 h0
      rw [neg_zero] at h1 h2
      rw [hFE, map_add, h2] at h1
      exact add_left_cancel h1
    rw [hFE, hFE, hz X ζ hζ, hz X (-ζ) hζ', map_add, map_zero, hc]

section LocalInteraction

variable {G C V s D : Type*} [Finite G] [LinearOrder G] [DecidableEq C] [Fintype V] [Fintype s]
  [DecidableEq s] {cube : V → C} {ψ ψb : V × s → G} [AddCommGroup D]

/-- **A monomial charge conjugation with `c_β² = 1` fixes the mass form** ([RN1,
eq:rg-extraction-matrix-symmetries], second line, at `A = 1`): for the substitution of
`map_monomialSubst_diagBilin`, `Cg ⟨ψ̄, ψ⟩_X = ⟨ψ̄, ψ⟩_X`. -/
theorem map_monomialSubst_diagBilin_one (τ : G ≃ G) (lam : G → ℂ) (π : s ≃ s) (c : s → ℂ)
    (hc : ∀ β, c β * c β = 1) (hτψ : ∀ a, τ (ψ a) = ψb (a.1, π a.2))
    (hτψb : ∀ a, τ (ψb a) = ψ (a.1, π a.2)) (hlψ : ∀ a, lam (ψ a) = c a.2)
    (hlψb : ∀ a, lam (ψb a) = -c a.2) (ν : ℝ) (X : Finset C) :
    map (monomialSubst τ lam) (diagBilin cube ψ ψb ν 1 X) = diagBilin cube ψ ψb ν 1 X := by
  rw [map_monomialSubst_diagBilin τ lam π c hτψ hτψb hlψ hlψb]
  refine congrArg (fun A ↦ diagBilin cube ψ ψb ν A X) ?_
  ext γ' γ
  rw [Matrix.of_apply]
  by_cases h : γ' = γ
  · subst h
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, hc]
  · rw [Matrix.one_apply_ne fun e ↦ h (π.symm.injective e).symm, Matrix.one_apply_ne h, mul_zero]

/-- **The local terms keep the charge requirement** (QED3.tex:12414–12423 at 31a47c5, the
old-generator part of the symmetry of `𝒱(X)`): for a monomial charge conjugation with `c_β² = 1`,
if `𝓔` is charge conjugate then so are the local terms `I(X) = 𝓔(X) - [|X| = 1] m ⟨ψ̄, ψ⟩_X`. -/
theorem IsChargeConjugate.localInteraction {τ : G ≃ G} {lam : G → ℂ} {dom : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsChargeConjugate (monomialSubst τ lam) dom E) (π : s ≃ s) (c : s → ℂ)
    (hc : ∀ β, c β * c β = 1) (hτψ : ∀ a, τ (ψ a) = ψb (a.1, π a.2))
    (hτψb : ∀ a, τ (ψb a) = ψ (a.1, π a.2)) (hlψ : ∀ a, lam (ψ a) = c a.2)
    (hlψb : ∀ a, lam (ψb a) = -c a.2) (ν : ℝ) (m : ℂ) :
    IsChargeConjugate (monomialSubst τ lam) dom fun X ζ ↦
      localInteraction cube ψ ψb ν m (fun Y ↦ E Y ζ) X := fun X ζ hζ ↦ by
  dsimp only [AbelianGauge.localInteraction]
  rw [map_sub, hE X ζ hζ]
  split_ifs
  · rw [map_smul, map_monomialSubst_diagBilin_one τ lam π c hc hτψ hτψb hlψ hlψb]
  · rw [map_zero]

end LocalInteraction

section FirstLeg

variable {N sc : ℕ} {s B₁ : Type*}

/-- **The extension by zero carries the chamber charge requirement to the first localization**:
if `𝓔` is charge conjugate for `chamberChargeConj C`, its extension by zero from the chamber legs
is charge conjugate for `Cg` at `firstLegChart`
(`legSpinSubst_firstLegChart_comp_extendByZero_inr`). -/
theorem IsChargeConjugate.map_extendByZero_inr [Fintype s] {Cc D : Type*} [AddCommGroup D]
    {C : Matrix s s ℂ} {dom : Set D}
    {E : Finset Cc → D → ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)}
    (hE : IsChargeConjugate (chamberChargeConj C) dom E) :
    IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1) ![C, -C]) dom fun X ζ ↦
      map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁))) (E X ζ) :=
  hE.map_of_comp (legSpinSubst_firstLegChart_comp_extendByZero_inr _ _)

variable [Fintype s] [DecidableEq s] [Fintype B₁] [NeZero N] [LinearOrder (FirstLeg N sc s B₁)]

/-- **The local terms of the first localization are charge symmetric** (QED3.tex:12414–12423 at
31a47c5): for a monomial `C` with `C_{β, π β}² = 1` and a
family `E` on the first-localization generators that is charge conjugate for
`Cg = legSpinSubst firstLegChart (swap 0 1) ![C, -C]` on a domain containing `0`, the local terms
`I(X) = (R E)(X) - [|X| = 1] m ⟨ψ̄, ψ⟩_X` of its normalized remainder are charge conjugate
(`IsChargeConjugate.remainderFamily`, `IsChargeConjugate.localInteraction`). -/
theorem isChargeConjugate_localInteraction_remainderFamily {Cc D : Type*} [DecidableEq Cc]
    [AddCommGroup D] {C : Matrix s s ℂ} (π : s ≃ s) (hC : ∀ β γ, γ ≠ π β → C β γ = 0)
    (hc : ∀ β, C β (π β) * C β (π β) = 1) {dom : Set D} (h0 : (0 : D) ∈ dom)
    {E : Finset Cc → D → ExteriorAlgebra ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hE : IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1) ![C, -C]) dom E)
    (cube : ChamberSite N → Cc) (𝒮 : Finset (Finset Cc)) (ν : ℝ)
    (σs : Finset Cc → ChamberSite N → ℂ) (m : ℂ) :
    IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1) ![C, -C]) dom fun X ζ ↦
      localInteraction cube (ordinaryGen N sc s B₁ 0) (ordinaryGen N sc s B₁ 1) ν m
        (fun Y ↦ remainderFamily cube (ordinaryGen N sc s B₁ 0) (ordinaryGen N sc s B₁ 1) 𝒮 ν σs
          0 E Y ζ) X := by
  rw [legSpinSubst_swap_eq_monomialSubst firstLegChart π hC] at hE ⊢
  exact (hE.remainderFamily h0 ordinaryGen_one_ne_zero π (fun β ↦ C β (π β)) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) 𝒮 ν σs).localInteraction π _ hc (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) ν m

end FirstLeg

section Chamber

/-- **RN1's `𝖢 = iγ₂` squares to `-1`** (QED3.tex:8533–8537 at 31a47c5: `𝖢ᵀ = 𝖢⁻¹ = -𝖢`), so
`Cg` is an involution (`legSpinSubst_swap_involutive`). -/
theorem smul_chamberGamma_one_mul_self :
    (Complex.I • chamberGamma 1) * (Complex.I • chamberGamma 1) = -1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, chamberGamma_mul_self, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul]

/-- **RN1's `𝖢 = iγ₂` is monomial** on the graph of the permutation swapping the two components
of each block (`fromBlocks_smul_pauli_one_eq_zero`). -/
theorem smul_chamberGamma_one_apply_eq_zero (β γ : Fin 2 ⊕ Fin 2)
    (h : γ ≠ Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1) β) :
    (Complex.I • chamberGamma 1) β γ = 0 := by
  rw [chamberGamma, Matrix.fromBlocks_smul, smul_zero, smul_neg, ← neg_smul]
  exact fromBlocks_smul_pauli_one_eq_zero _ _ β γ h

/-- **The entries of `𝖢 = iγ₂` on its graph are `±1`**: `𝖢_{β, π β}² = 1`, so `Cg` fixes the
mass form (`map_monomialSubst_diagBilin_one`). -/
theorem smul_chamberGamma_one_apply_mul_self (β : Fin 2 ⊕ Fin 2) :
    (Complex.I • chamberGamma 1) β (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1) β) *
      (Complex.I • chamberGamma 1) β (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1) β) =
        1 := by
  rcases β with i | i <;> fin_cases i <;> simp [chamberGamma, Matrix.pauli]

variable {n N M K : ℕ} [NeZero n] [NeZero N]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {B₁ : Type*} [Fintype B₁]
  [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁)]

/-- **The chamber local terms are charge symmetric** (the premise `hi` of
`isChargeConjugate_fluctuationActivity_of_val_eq` at the chamber data, term by term;
QED3.tex:12414–12423 at 31a47c5): for `𝓔 ∈ K_k^{x,ℂ}` and a positive charge, the
local terms `I(X) = (R 𝓔')(X) - [|X| = 1] m ⟨ψ̄, ψ⟩_X` of the normalized remainder of the extension
`𝓔'` of `𝓔` by zero to the first-localization generators are charge conjugate on the connection
domain, for `Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ` with RN1's `𝖢 = iγ₂` on all first-localization
generators (`firstLegChart`). -/
theorem isChargeConjugate_localInteraction_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ}
    (he : 0 < e) {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀)
    (cube : ChamberSite (n * N) → Fin 3 → ZMod K) (𝒮 : Finset (Finset (Fin 3 → ZMod K))) (ν : ℝ)
    (σs : Finset (Fin 3 → ZMod K) → ChamberSite (n * N) → ℂ) (m : ℂ) :
    IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
      (connectionDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦
      localInteraction cube (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) ν m
        (fun Y ↦ remainderFamily cube (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
          (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
          (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ)) Y ζ) X :=
  isChargeConjugate_localInteraction_remainderFamily _ smul_chamberGamma_one_apply_eq_zero
    smul_chamberGamma_one_apply_mul_self
    (zero_mem_connectionDomain n N (connectionThreshold_pos he 1) (connectionThreshold_pos he 2)
      (connectionThreshold_pos he 3) (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _))
    ((mem_chamberActivitySpace_iff.1 h𝓔).2.2.1.map_extendByZero_inr) cube 𝒮 ν σs m

/-- **The remainder of the extended chamber activity is charge conjugate on all connection
pairs** (the premise `hE` of `map_legSpinSubst_firstActivity_neg` at the chamber data): for
`𝓔 ∈ K_k^{x,ℂ}` and a positive charge, the normalized remainder `𝓔^r = R 𝓔'` of the extension `𝓔'`
of `𝓔` by zero (off the symmetric connection domain, and to the first-localization generators)
satisfies `Cg 𝓔^r(X; -ζ) = 𝓔^r(X; ζ)` for every `ζ` (`IsChargeConjugate.remainderFamily`,
`IsChargeConjugate.univ_of_eq_add`, `neg_mem_connectionDomain`), `Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ`. -/
theorem isChargeConjugate_univ_remainderFamily_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ}
    (he : 0 < e) {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀)
    (cube : ChamberSite (n * N) → Fin 3 → ZMod K) (𝒮 : Finset (Finset (Fin 3 → ZMod K))) (ν : ℝ)
    (σs : Finset (Fin 3 → ZMod K) → ChamberSite (n * N) → ℂ) :
    IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) Set.univ
      (remainderFamily cube (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ))) := by
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)) ∈
      connectionDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain n N (connectionThreshold_pos he 1)
      (connectionThreshold_pos he 2) (connectionThreshold_pos he 3) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _)
  have hE := (mem_chamberActivitySpace_iff.1 h𝓔).2.2.1.map_extendByZero_inr (B₁ := B₁)
  have hR : IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
      (connectionDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (remainderFamily cube (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ))) := by
    have hE' := hE
    rw [legSpinSubst_swap_eq_monomialSubst firstLegChart _ smul_chamberGamma_one_apply_eq_zero]
      at hE' ⊢
    exact hE'.remainderFamily h0 ordinaryGen_one_ne_zero _
      (fun β ↦ (Complex.I • chamberGamma 1) β (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1) β))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) 𝒮 ν σs
  refine hR.univ_of_eq_add (c := fun X ↦ remainder cube
    (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
    (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs (fun Y ↦ map
      (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (n * N) (n * M)
        (Fin 2 ⊕ Fin 2) → FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 Y 0))
    X 0) (fun X ζ ↦ ?_) hE h0 (fun ζ hζ ↦ neg_mem_connectionDomain hζ)
    (fun X ζ hζ ↦ by simp [extendFamily, hζ])
  have := remainder_sub_remainder cube (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
    (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs (fun Y ↦ map
      (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (n * N) (n * M)
        (Fin 2 ⊕ Fin 2) → FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 Y 0))
    X (map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (n * N) (n * M)
        (Fin 2 ⊕ Fin 2) → FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ)) 0
  rw [sub_zero] at this
  exact eq_add_of_sub_eq this

omit [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] [Fintype B₁] in
/-- **The mass term `-[|X| = 1] m ⟨ψ̄, ψ⟩_X` is charge symmetric** (the premise `hy` of
`map_legSpinSubst_firstActivity_neg`, the first-step vertex of `G₃`; QED3.tex:12397–12399 at
31a47c5) for RN1's `𝖢 = iγ₂` (`c_β² = 1`, `map_monomialSubst_diagBilin_one`). -/
theorem map_legSpinSubst_localInteraction_zero_chamber [Finite B₁] {Cc : Type*} [DecidableEq Cc]
    (cube : ChamberSite (n * N) → Cc) (ν : ℝ) (m : ℂ) (X : Finset Cc) :
    map (legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
        (localInteraction cube (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
          (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) ν m 0 X) =
      localInteraction cube (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) ν m 0 X := by
  have := Fintype.ofFinite B₁
  have h : IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) (Set.univ : Set Unit)
      (fun (_ : Finset Cc) (_ : Unit) ↦
        (0 : ExteriorAlgebra ℂ (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ ×ₗ Fin 2 → ℂ))) :=
    fun _ _ _ ↦ map_zero _
  rw [legSpinSubst_swap_eq_monomialSubst firstLegChart _ smul_chamberGamma_one_apply_eq_zero]
    at h ⊢
  exact (h.localInteraction _ _ smul_chamberGamma_one_apply_mul_self (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ν m) X () trivial

end Chamber

/-- **The local terms keep the charge symmetry on all connection pairs** (QED3.tex:12414–12423 at
31a47c5): for RN1's `𝖢 = iγ₂` on the first-localization legs, if `Cg 𝓔'(X; -ζ) = 𝓔(X; ζ)` for
every `ζ`, then `Cg I'(X; -ζ) = I(X; ζ)` for `I(X) = 𝓔(X) - [|X| = 1] m ⟨ψ̄, ψ⟩_X` and `I'` the
same with `𝓔'` (the mass form is charge symmetric). At `𝓔' = 𝓔` this is the charge symmetry of
the local terms; two families enter at the antiperiodic character, where the activity argument and
the fermion connection differ by the seam. -/
theorem map_legSpinSubst_localInteraction_neg_chamber {N sc : ℕ} [NeZero N] {B₁ : Type*}
    [Finite B₁] [LinearOrder (FirstLeg N sc (Fin 2 ⊕ Fin 2) B₁)] {Cc D : Type*} [DecidableEq Cc]
    [AddCommGroup D] {E' E : Finset Cc → D → ExteriorAlgebra ℂ
      (FirstLeg N sc (Fin 2 ⊕ Fin 2) B₁ ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ, map (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) (E' X (-ζ)) = E X ζ)
    (cube : ChamberSite N → Cc) (ν : ℝ) (m : ℂ) (ζ : D) (X : Finset Cc) :
    map (legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
        (localInteraction cube (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 0)
          (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 1) ν m (fun Y ↦ E' Y (-ζ)) X) =
      localInteraction cube (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 1) ν m (fun Y ↦ E Y ζ) X := by
  have := Fintype.ofFinite B₁
  have hc : map (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
      (localInteraction cube (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 1) ν m (fun _ ↦ 0) X) =
      localInteraction cube (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 1) ν m (fun _ ↦ 0) X := by
    have h : IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) (Set.univ : Set D)
        (fun (_ : Finset Cc) (_ : D) ↦
          (0 : ExteriorAlgebra ℂ (FirstLeg N sc (Fin 2 ⊕ Fin 2) B₁ ×ₗ Fin 2 → ℂ))) :=
      fun _ _ _ ↦ map_zero _
    rw [legSpinSubst_swap_eq_monomialSubst firstLegChart _ smul_chamberGamma_one_apply_eq_zero]
      at h ⊢
    exact (h.localInteraction _ _ smul_chamberGamma_one_apply_mul_self (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) ν m) X ζ trivial
  simp only [AbelianGauge.localInteraction, zero_sub, map_neg, neg_inj] at hc
  simp only [AbelianGauge.localInteraction]
  rw [map_sub, hc, hE]

end AbelianGauge.Extraction

namespace AbelianGauge.Extraction

open Matrix
open scoped Kronecker

section SpinBarPair

variable {L Λ s : Type*} [Fintype s]

/-- **The spin–bar substitution as a matrix on each bar**: `(S v)(ξ, ω) = ∑_l (1 ⊗ M ω')_{e l, e ξ}
v(l, ω')`, `ω' = τ⁻¹ ω`, i.e. `(1 ⊗ M ω')ᵀ` read through the spin chart `e`. -/
theorem legSpinSubst_apply_eq_sum [Fintype L] [Finite Λ] [DecidableEq Λ] (e : L ≃ Λ × s)
    (τ : Equiv.Perm (Fin 2)) (M : Fin 2 → Matrix s s ℂ) (v : L ×ₗ Fin 2 → ℂ) (g : L ×ₗ Fin 2) :
    legSpinSubst e τ M v g = ∑ l, ((1 : Matrix Λ Λ ℂ) ⊗ₖ M (τ.symm (ofLex g).2)).submatrix e e
      l (ofLex g).1 * v (toLex (l, τ.symm (ofLex g).2)) := by
  have := Fintype.ofFinite Λ
  rw [legSpinSubst_apply, ← Equiv.sum_comp e.symm]
  simp only [submatrix_apply, Equiv.apply_symm_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, sum_const_zero, sum_ite_eq',
    mem_univ, ite_true]

/-- **The bar-swapping spin substitution intertwines two pair substitutions**: for
`Cg = legSpinSubst e (swap 0 1) ![C, C']` (`Cg ψ = (1 ⊗ C)ᵀ ψ̄`, `Cg ψ̄ = (1 ⊗ C')ᵀ ψ` on the
coefficients), `Cg ∘ pairMap P Q = pairMap P' Q' ∘ Cg` as soon as `(1 ⊗ C')ᵀ Q = P' (1 ⊗ C')ᵀ`
and `(1 ⊗ C)ᵀ P = Q' (1 ⊗ C)ᵀ`. -/
theorem legSpinSubst_swap_comp_pairMap [Fintype L] [Finite Λ] [DecidableEq Λ] (e : L ≃ Λ × s)
    (C C' : Matrix s s ℂ) {P Q P' Q' : Matrix L L ℂ}
    (hP : (((1 : Matrix Λ Λ ℂ) ⊗ₖ C').submatrix e e)ᵀ * Q =
      P' * (((1 : Matrix Λ Λ ℂ) ⊗ₖ C').submatrix e e)ᵀ)
    (hQ : (((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)ᵀ * P =
      Q' * (((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)ᵀ) :
    legSpinSubst e (Equiv.swap 0 1) ![C, C'] ∘ₗ pairMap P Q =
      pairMap P' Q' ∘ₗ legSpinSubst e (Equiv.swap 0 1) ![C, C'] := by
  have hp : ∀ (P Q : Matrix L L ℂ) (v : L ×ₗ Fin 2 → ℂ) (c : Fin 2) (k : L),
      pairMap P Q v (toLex (k, c)) = ∑ j, ![P, Q] c k j * v (toLex (j, c)) := fun P Q v c k ↦ by
    simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply,
      blockDiagonal_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp toLex]
    fin_cases c <;> simp [Fintype.sum_prod_type]
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  obtain ⟨⟨ξ, ω⟩, rfl⟩ := toLex.surjective g
  simp only [LinearMap.comp_apply]
  fin_cases ω
  · have key := congrFun (show (((1 : Matrix Λ Λ ℂ) ⊗ₖ C').submatrix e e)ᵀ *ᵥ
        (Q *ᵥ fun j ↦ v (toLex (j, 1))) = P' *ᵥ ((((1 : Matrix Λ Λ ℂ) ⊗ₖ C').submatrix e e)ᵀ *ᵥ
          fun j ↦ v (toLex (j, 1))) by rw [mulVec_mulVec, hP, ← mulVec_mulVec]) ξ
    simp only [mulVec, dotProduct, transpose_apply] at key
    simp only [legSpinSubst_apply_eq_sum, hp, ofLex_toLex, Equiv.symm_swap, Fin.zero_eta,
      Fin.isValue, Equiv.swap_apply_left, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact key
  · have key := congrFun (show (((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)ᵀ *ᵥ
        (P *ᵥ fun j ↦ v (toLex (j, 0))) = Q' *ᵥ ((((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)ᵀ *ᵥ
          fun j ↦ v (toLex (j, 0))) by rw [mulVec_mulVec, hQ, ← mulVec_mulVec]) ξ
    simp only [mulVec, dotProduct, transpose_apply] at key
    simp only [legSpinSubst_apply_eq_sum, hp, ofLex_toLex, Equiv.symm_swap, Fin.mk_one,
      Fin.isValue, Equiv.swap_apply_right, Matrix.cons_val_zero]
    exact key

/-- **The bar-swapping spin substitution on a generator**: `Cg e_{(j, c)} =
∑_ξ (1 ⊗ M c)_{e j, e ξ} e_{(ξ, swap c)}` for `M = ![C, C']`. -/
theorem legSpinSubst_swap_single [Fintype L] [DecidableEq L] [Finite Λ] [DecidableEq Λ]
    (e : L ≃ Λ × s) (C C' : Matrix s s ℂ) (j : L) (c : Fin 2) :
    legSpinSubst e (Equiv.swap 0 1) ![C, C'] (Pi.single (toLex (j, c)) 1) =
      ∑ ξ, ((1 : Matrix Λ Λ ℂ) ⊗ₖ ![C, C'] c).submatrix e e j ξ •
        (Pi.single (toLex (ξ, Equiv.swap 0 1 c)) 1 : L ×ₗ Fin 2 → ℂ) := by
  funext g
  obtain ⟨⟨ξ, ω⟩, rfl⟩ := toLex.surjective g
  rw [legSpinSubst_apply_eq_sum]
  simp only [ofLex_toLex, Equiv.symm_swap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  fin_cases c <;> fin_cases ω <;> simp

/-- **The bar-swapping spin substitution on a quadratic form**: anticommuting the two transformed
legs, `Cg (-⟨ψ̄, D ψ⟩) = -⟨ψ̄, D' ψ⟩` with `D' = -(1 ⊗ C)ᵀ Dᵀ (1 ⊗ C')` read through the chart. -/
theorem map_legSpinSubst_swap_gaussianForm [Fintype L] [LinearOrder L] [Finite Λ]
    [DecidableEq Λ] (e : L ≃ Λ × s) (C C' : Matrix s s ℂ) (D : Matrix L L ℂ) :
    map (legSpinSubst e (Equiv.swap 0 1) ![C, C']) (gaussianForm D) =
      gaussianForm (-((((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)ᵀ * Dᵀ *
        ((1 : Matrix Λ Λ ℂ) ⊗ₖ C').submatrix e e)) := by
  have h0 := legSpinSubst_swap_single e C C' (c := 0)
  have h1 := legSpinSubst_swap_single e C C' (c := 1)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at h0 h1
  have hac : ∀ ξ η : L, ι ℂ (Pi.single (toLex (ξ, 0)) 1 : L ×ₗ Fin 2 → ℂ) *
      ι ℂ (Pi.single (toLex (η, 1)) 1 : L ×ₗ Fin 2 → ℂ) =
        -(ι ℂ (Pi.single (toLex (η, 1)) 1 : L ×ₗ Fin 2 → ℂ) *
          ι ℂ (Pi.single (toLex (ξ, 0)) 1 : L ×ₗ Fin 2 → ℂ)) :=
    fun ξ η ↦ eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  have hperm : ∀ f : L → L → L → L → ExteriorAlgebra ℂ (L ×ₗ Fin 2 → ℂ),
      ∑ i, ∑ j, ∑ η, ∑ ξ, f i j η ξ = ∑ η, ∑ ξ, ∑ i, ∑ j, f i j η ξ := fun f ↦
    calc ∑ i, ∑ j, ∑ η, ∑ ξ, f i j η ξ = ∑ i, ∑ η, ∑ j, ∑ ξ, f i j η ξ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ η, ∑ i, ∑ j, ∑ ξ, f i j η ξ := Finset.sum_comm
      _ = ∑ η, ∑ i, ∑ ξ, ∑ j, f i j η ξ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ η, ∑ ξ, ∑ i, ∑ j, f i j η ξ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp only [gaussianForm, map_neg, map_sum, map_smul, map_mul, map_apply_ι, h0, h1,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hac, smul_neg,
    Finset.sum_neg_distrib, neg_neg, Finset.smul_sum, smul_smul, Matrix.neg_apply, neg_smul,
    Matrix.mul_apply, transpose_apply, Finset.sum_smul]
  refine (hperm _).trans (Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun ξ _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  ring

end SpinBarPair

end AbelianGauge.Extraction

namespace ExteriorAlgebra

open Matrix

variable {R κ : Type*} [CommRing R] [DecidableEq κ] [Fintype κ]

/-- **A substitution of rows conjugated by a matrix keeping the substituted labels**: if `G` maps
`U` to `U` and its complement to its complement (`G j l ≠ 0 → (j ∈ U ↔ l ∈ U)`) and
`T G = G T'` on the rows of `U`, then `Gᵀ substRows U T = substRows U T' Gᵀ`. -/
theorem transpose_mul_substRows {G : Matrix κ κ R} {U : Finset κ} {T T' : Matrix κ κ R}
    (hU : ∀ j l, G j l ≠ 0 → (j ∈ U ↔ l ∈ U))
    (hT : ∀ j ∈ U, ∀ k, (T * G) j k = (G * T') j k) :
    Gᵀ * substRows U T = substRows U T' * Gᵀ := by
  ext k j
  simp only [Matrix.mul_apply, transpose_apply, substRows, of_apply]
  by_cases hj : j ∈ U
  · simp only [hj, ite_true]
    rw [show ∑ l, G l k * T j l = (T * G) j k by
      simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hT j hj k,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : G j l = 0
    · simp [hl]
    · rw [ite_eq_left_iff.2 fun h ↦ absurd ((hU j l hl).1 hj) h, mul_comm]
  · simp only [hj, ite_false, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Fintype.sum_eq_single k fun l hl ↦ ?_]
    · by_cases h : G j k = 0
      · simp [h]
      · simp [show k ∉ U from fun hk ↦ hj ((hU j k h).2 hk)]
    · by_cases h : G j l = 0
      · simp [h]
      · simp only [show l ∉ U from fun hl' ↦ hj ((hU j l h).2 hl'), ite_false,
          ite_mul, one_mul, zero_mul]
        exact ite_eq_right_iff.2 fun e ↦ absurd e.symm hl

/-- **A shift of rows conjugated by a matrix keeping the shifted labels**: as
`transpose_mul_substRows`, `Gᵀ shiftRows U T = shiftRows U T' Gᵀ`. -/
theorem transpose_mul_shiftRows {G : Matrix κ κ R} {U : Finset κ} {T T' : Matrix κ κ R}
    (hU : ∀ j l, G j l ≠ 0 → (j ∈ U ↔ l ∈ U))
    (hT : ∀ j ∈ U, ∀ k, (T * G) j k = (G * T') j k) :
    Gᵀ * shiftRows U T = shiftRows U T' * Gᵀ := by
  ext k j
  simp only [Matrix.mul_apply, transpose_apply, shiftRows, of_apply, mul_add, add_mul,
    Matrix.one_apply,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  by_cases hj : j ∈ U
  · simp only [hj, ite_true]
    rw [show ∑ l, G l k * T j l = (T * G) j k by
      simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hT j hj k,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : G j l = 0
    · simp [hl]
    · rw [ite_eq_left_iff.2 fun h ↦ absurd ((hU j l hl).1 hj) h, mul_comm]
  · simp only [hj, ite_false, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
    by_cases hl : G j l = 0
    · simp [hl]
    · simp [show l ∉ U from fun hl' ↦ hj ((hU j l hl).2 hl')]

end ExteriorAlgebra

namespace AbelianGauge.Extraction

open Matrix AffineSignedPerm
open scoped Kronecker

section SpinBarShift

variable {L Λ s : Type*} [Fintype s]

/-- **The bar-swapping spin substitution intertwines two shifts with conjugated barred rows**: for
`C C' = 1`, `Cg = legSpinSubst e (swap 0 1) ![C, C']` and a set `U` of legs closed under the spin
of the chart, `Cg ∘ pairMap (shiftRows U T) (shiftRows U (K' T' K)) =
pairMap (shiftRows U T') (shiftRows U (K' T K)) ∘ Cg`, `K = 1 ⊗ C`, `K' = 1 ⊗ C'`. -/
theorem legSpinSubst_comp_pairMap_shiftRows_conj [DecidableEq s] [Fintype L] [DecidableEq L]
    [Finite Λ] [DecidableEq Λ] (e : L ≃ Λ × s) {C C' : Matrix s s ℂ} (hCC : C * C' = 1)
    (U : Finset L)
    (hU : ∀ j l, (e j).1 = (e l).1 → (j ∈ U ↔ l ∈ U)) (T T' : Matrix L L ℂ) :
    legSpinSubst e (Equiv.swap 0 1) ![C, C'] ∘ₗ pairMap (shiftRows U T)
        (shiftRows U (((1 : Matrix Λ Λ ℂ) ⊗ₖ C').submatrix e e * T' *
          ((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)) =
      pairMap (shiftRows U T') (shiftRows U (((1 : Matrix Λ Λ ℂ) ⊗ₖ C').submatrix e e * T *
          ((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)) ∘ₗ
        legSpinSubst e (Equiv.swap 0 1) ![C, C'] := by
  have := Fintype.ofFinite Λ
  have hK : ∀ D D' : Matrix s s ℂ, ((1 : Matrix Λ Λ ℂ) ⊗ₖ D).submatrix e e *
      ((1 : Matrix Λ Λ ℂ) ⊗ₖ D').submatrix e e =
      ((1 : Matrix Λ Λ ℂ) ⊗ₖ (D * D')).submatrix e e := fun D D' ↦ by
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  have hK1r : ∀ X : Matrix L L ℂ, X * ((1 : Matrix Λ Λ ℂ) ⊗ₖ (1 : Matrix s s ℂ)).submatrix e e =
      X := fun X ↦ by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hK1l : ∀ X : Matrix L L ℂ, ((1 : Matrix Λ Λ ℂ) ⊗ₖ (1 : Matrix s s ℂ)).submatrix e e * X =
      X := fun X ↦ by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hUK : ∀ (D : Matrix s s ℂ) (j l : L), ((1 : Matrix Λ Λ ℂ) ⊗ₖ D).submatrix e e j l ≠ 0 →
      (j ∈ U ↔ l ∈ U) := fun D j l h ↦ hU j l (by
    by_contra hne
    simp [kroneckerMap_apply, Matrix.one_apply, hne] at h)
  refine legSpinSubst_swap_comp_pairMap e C C' ?_ ?_
  · refine transpose_mul_shiftRows (hUK C') fun j _ k ↦ ?_
    rw [Matrix.mul_assoc (_ * _), hK, hCC, hK1r]
  · refine transpose_mul_shiftRows (hUK C) fun j _ k ↦ ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hK, hCC, hK1l]

end SpinBarShift

section SubstitutionCharge

variable {N sc : ℕ} {s B₁ : Type*}

theorem firstLegChart_inl (a : B₁ × s) :
    firstLegChart (N := N) (sc := sc) (Sum.inl a) = (Sum.inl a.1, a.2) := rfl

theorem firstLegChart_inr_inl (c : ChamberSite N × s) :
    firstLegChart (sc := sc) (B₁ := B₁) (Sum.inr (Sum.inl c)) = (Sum.inr (Sum.inl c.1), c.2) := rfl

theorem firstLegChart_inr_inr (r : HolderPair N sc × s) :
    firstLegChart (B₁ := B₁) (Sum.inr (Sum.inr r)) = (Sum.inr (Sum.inr r.1), r.2) := rfl

/-- **`1 ⊗ C` on the first-localization legs is block diagonal**: read through `firstLegChart`, it
is `1 ⊗ C` on the unit, the ordinary and the Hölder legs. -/
theorem submatrix_firstLegChart_one_kronecker [DecidableEq B₁] (C : Matrix s s ℂ) :
    ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
        (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ C).submatrix firstLegChart
        firstLegChart =
      fromBlocks ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ C) 0 0
        (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ C) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ C)) := by
  ext j k
  rcases j with a | ⟨c, σ⟩ | ⟨r, σ⟩ <;> rcases k with b | ⟨c', σ'⟩ | ⟨r', σ'⟩ <;>
    simp [firstLegChart_inl, firstLegChart_inr_inl, firstLegChart_inr_inr, kroneckerMap_apply,
      Matrix.one_apply]

/-- **The substitution rows in blocks**: only the unit rows are nonzero; they carry `T₁` on the
ordinary legs and `T₂` on the boundary pairs of the last bond. -/
theorem substitutionRows_eq_fromBlocks (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
    (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    substitutionRows (sc := sc) p T₁ T₂ = fromBlocks 0 (of fun a ξ ↦ Sum.elim (fun c ↦ T₁ a c)
      (fun πα : HolderPair N sc × s ↦ if πα.1.1.2 = chamberNeighbor p πα.1.1.1 (Fin.last 3) then
        T₂ a (πα.1.1.1, πα.2) else 0) ξ) 0 0 := by
  ext j k
  rcases j with a | ξ <;> rcases k with b | ξ' <;> rfl

/-- **The substitution rows of barred rows**: for `T̄ = (1 ⊗ C') T (1 ⊗ C)` (`barRow`), the rows
on the first-localization legs are `(1 ⊗ C') R (1 ⊗ C)`, `R` those of `T` (the spin factors pass
the boundary-pair selection, which keeps the spin). -/
theorem substitutionRows_barRow [NeZero N] [Fintype s] [Fintype B₁] [DecidableEq B₁]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (C C' : Matrix s s ℂ)
    (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    substitutionRows (sc := sc) p (barRow C C' T₁) (barRow C C' T₂) =
      ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ C').submatrix firstLegChart
          firstLegChart * substitutionRows p T₁ T₂ *
        ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ C).submatrix firstLegChart
          firstLegChart := by
  rw [submatrix_firstLegChart_one_kronecker, submatrix_firstLegChart_one_kronecker,
    substitutionRows_eq_fromBlocks, substitutionRows_eq_fromBlocks, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [zero_mul, mul_zero, add_zero, zero_add, Matrix.zero_mul, Matrix.mul_zero]
  congr 1
  ext a ξ
  rcases ξ with c | πα
  · simp [barRow, Matrix.mul_apply, Fintype.sum_sum_type, kroneckerMap_apply, Matrix.one_apply]
  · simp [barRow, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply]

/-- **`Cg` intertwines the local substitutions with barred rows** (the check of QED3.tex:10948–10949
at 31a47c5, `T_Y(-B) 𝖢 = 𝖢 T̄_Y(B)` and its barred version, for general rows): for `C C' = 1`,
`Cg = legSpinSubst firstLegChart (swap 0 1) ![C, C']` and a set `U` of unit labels closed under
the spin, the substitution with rows `T₁, T₂` and barred rows `C' T₁' C`, `C' T₂' C` is carried by
`Cg` to the substitution with rows `T₁', T₂'` and barred rows `C' T₁ C`, `C' T₂ C`. -/
theorem legSpinSubst_comp_localSubstitutionMap_barRow [NeZero N] [Fintype s] [DecidableEq s]
    [Fintype B₁] [DecidableEq B₁] [DecidableEq (FirstLeg N sc s B₁)]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {C C' : Matrix s s ℂ} (hCC : C * C' = 1)
    (U : Finset (B₁ × s)) (hU : ∀ a a' : B₁ × s, a.1 = a'.1 → (a ∈ U ↔ a' ∈ U))
    (T₁ T₂ T₁' T₂' : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    legSpinSubst firstLegChart (Equiv.swap 0 1) ![C, C'] ∘ₗ
        localSubstitutionMap (sc := sc) p U T₁ T₂ (barRow C C' T₁') (barRow C C' T₂') =
      localSubstitutionMap (sc := sc) p U T₁' T₂' (barRow C C' T₁) (barRow C C' T₂) ∘ₗ
        legSpinSubst firstLegChart (Equiv.swap 0 1) ![C, C'] := by
  have hK : ∀ D D' : Matrix s s ℂ, ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
      (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ D).submatrix firstLegChart firstLegChart *
      ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
      (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ D').submatrix firstLegChart firstLegChart =
      ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
      (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ (D * D')).submatrix firstLegChart
        firstLegChart := fun D D' ↦ by
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  have hK1r : ∀ X : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ,
      X * ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
        (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ (1 : Matrix s s ℂ)).submatrix
          firstLegChart firstLegChart = X := fun X ↦ by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hK1l : ∀ X : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ,
      ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
        (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ (1 : Matrix s s ℂ)).submatrix
          firstLegChart firstLegChart * X = X := fun X ↦ by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hUK : ∀ (D : Matrix s s ℂ) (j l : FirstLeg N sc s B₁),
      ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
        (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ D).submatrix firstLegChart firstLegChart
          j l ≠ 0 →
        (j ∈ U.map Function.Embedding.inl ↔ l ∈ U.map Function.Embedding.inl) := by
    intro D j l h
    rw [submatrix_firstLegChart_one_kronecker] at h
    rcases j with a | ξ <;> rcases l with a' | ξ'
    · have ha : a.1 = a'.1 := by
        by_contra hne
        simp [kroneckerMap_apply, Matrix.one_apply, hne] at h
      simpa using hU a a' ha
    · simp at h
    · simp at h
    · simp
  unfold localSubstitutionMap
  refine legSpinSubst_swap_comp_pairMap firstLegChart C C' ?_ ?_
  · refine ExteriorAlgebra.transpose_mul_substRows (hUK C') fun j _ k ↦ ?_
    rw [substitutionRows_barRow, Matrix.mul_assoc (_ * _), hK, hCC, hK1r]
  · refine ExteriorAlgebra.transpose_mul_substRows (hUK C) fun j _ k ↦ ?_
    rw [substitutionRows_barRow, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hK, hCC, hK1l]

end SubstitutionCharge

/-- **The phases do not see a connection in the kernel of the phase map**: `τ D = 0` gives
`e^{i q τ (C + D)} = e^{i q τ C}`. -/
theorem _root_.AffineSignedPerm.expPhaseC_add_of_map_eq_zero {L V : Type*} (q : ℝ)
    {τ : (L → ℂ) →ₗ[ℂ] (V → ℂ)} {D : L → ℂ} (hτ : τ D = 0) (C : L → ℂ) :
    expPhaseC q τ (C + D) = expPhaseC q τ C := by
  funext v
  refine Units.ext ?_
  simp only [coe_expPhaseC, map_add, hτ, add_zero]

section ReconstructionCharge

variable {L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]

/-- **[NL1, eq:rg-step-substitution-covariances], third line: `Cg sub_{Y,-B} = sub_{Y,B} Cg`**
(QED3.tex:10938–10939 at 31a47c5) at the reconstruction substitution of level `k`, for every `Y`,
`b`, `μ`, `h`, `q` and complex connection `A`, the barred rows of `sub` being `C' T_Y(-A) C`
with `C C' = 1` (the source's `C⁻¹ T_Y(-A) C`), and `Cg = legSpinSubst firstLegChart (swap 0 1)
![C, C']` on all first-localization generators. At RN1's `C = 𝖢 = iγ₂`, `C' = -𝖢`
(`legSpinSubst_comp_reconstructionSubstitutionMap_neg_chamber`) this is the rule `Cg ψ = 𝖢 ψ̄`,
`Cg ψ̄ = -𝖢 ψ` of :8637–8644; on the unit generators `Ψ, Ψ̄` the source does not print `Cg`, and
this is the action under which its identity holds. The source's check `T_Y(-B) 𝖢 = 𝖢 T̄_Y(B)`
(:10948–10949) holds by the definition of the barred rows; the unit labels over `Y` are closed
under the spin. -/
theorem legSpinSubst_comp_reconstructionSubstitutionMap_neg {sc : ℕ}
    [DecidableEq (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))]
    (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * N'))) (γ : Fin (2 + 1) → Matrix s s ℂ)
    (w : Fin (2 + 2) → ℝ) (ρ : ℝ) {C C' : Matrix s s ℂ} (hCC : C * C' = 1)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b μ h q : ℝ)
    (A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ) :
    legSpinSubst firstLegChart (Equiv.swap 0 1) ![C, C'] ∘ₗ
        reconstructionSubstitutionMap (sc := sc) p γ w ρ C C' Y b μ h q (-A) =
      reconstructionSubstitutionMap (sc := sc) p γ w ρ C C' Y b μ h q A ∘ₗ
        legSpinSubst firstLegChart (Equiv.swap 0 1) ![C, C'] := by
  unfold reconstructionSubstitutionMap
  rw [neg_neg]
  exact legSpinSubst_comp_localSubstitutionMap_barRow p hCC _
    (fun a a' h ↦ by simp [unitLabelsOver, h]) _ _ _ _

/-- **`Cg sub_{Y,-B} = sub_{Y,B} Cg` on the exterior algebra** (QED3.tex:10938–10939 at 31a47c5),
the algebra maps of `legSpinSubst_comp_reconstructionSubstitutionMap_neg`. -/
theorem map_legSpinSubst_reconstructionSubstitution_neg {sc : ℕ}
    [DecidableEq (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))]
    (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * N'))) (γ : Fin (2 + 1) → Matrix s s ℂ)
    (w : Fin (2 + 2) → ℝ) (ρ : ℝ) {C C' : Matrix s s ℂ} (hCC : C * C' = 1)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b μ h q : ℝ)
    (A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ)
    (x : ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2 → ℂ)) :
    map (legSpinSubst firstLegChart (Equiv.swap 0 1) ![C, C'])
        (map (reconstructionSubstitutionMap (sc := sc) p γ w ρ C C' Y b μ h q (-A)) x) =
      map (reconstructionSubstitutionMap (sc := sc) p γ w ρ C C' Y b μ h q A)
        (map (legSpinSubst firstLegChart (Equiv.swap 0 1) ![C, C']) x) := by
  rw [← AlgHom.comp_apply, map_comp_map, legSpinSubst_comp_reconstructionSubstitutionMap_neg p γ
    w ρ hCC, ← map_comp_map, AlgHom.comp_apply]

/-- **RN1's `𝖢 = iγ₂` has inverse `-𝖢`** (QED3.tex:8533–8537 at 31a47c5). -/
theorem smul_chamberGamma_one_mul_neg :
    (Complex.I • chamberGamma 1) * -(Complex.I • chamberGamma 1) = 1 := by
  rw [Matrix.mul_neg, smul_chamberGamma_one_mul_self, neg_neg]

/-- **[NL1, eq:rg-step-substitution-covariances], third line, at RN1's `𝖢 = iγ₂`**
(QED3.tex:10938–10939 at 31a47c5): `Cg sub_{Y,-B} = sub_{Y,B} Cg` for the chamber spins, the
barred rows `𝖢⁻¹ T_Y(-A) 𝖢` and `Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ` (:8637–8644) on all
first-localization generators. -/
theorem legSpinSubst_comp_reconstructionSubstitutionMap_neg_chamber {L k N' sc : ℕ} [NeZero L]
    [NeZero N'] [DecidableEq (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin (2 + 1) → ZMod N'))]
    (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * N')))
    (γ : Fin (2 + 1) → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin (2 + 2) → ℝ) (ρ : ℝ)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b μ h q : ℝ)
    (A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ) :
    legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)] ∘ₗ
        reconstructionSubstitutionMap (sc := sc) p γ w ρ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) Y b μ h q (-A) =
      reconstructionSubstitutionMap (sc := sc) p γ w ρ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) Y b μ h q A ∘ₗ
        legSpinSubst firstLegChart (Equiv.swap 0 1)
          ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)] :=
  legSpinSubst_comp_reconstructionSubstitutionMap_neg p γ w ρ smul_chamberGamma_one_mul_neg Y b μ
    h q A

/-- **A period of the link field and of the nested phases is a period of `sub_{Y,B}`**: if
`e^{iq(A + D)} = e^{iqA}` for every `A` and FBM1's phase map vanishes on `D` (`τ_k D = 0`), the
reconstruction substitution at `A + D` is that at `A` (both rows, barred and unbarred). At the
antiperiodic character `D = 2 A_χ` (`expLinkC_add_seam_add_seam`, `nestedPhaseMap_seam_eq_zero`). -/
theorem reconstructionSubstitutionMap_add_of_period {sc : ℕ}
    [DecidableEq (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))]
    (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * N'))) (γ : Fin (2 + 1) → Matrix s s ℂ)
    (w : Fin (2 + 2) → ℝ) (ρ : ℝ) (C C' : Matrix s s ℂ)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b μ h q : ℝ)
    {D : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ}
    (hl : ∀ A, expLinkC q (A + D) = expLinkC q A)
    (hn : nestedPhaseMap p L k ZMod.torusLift D = 0)
    (A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ) :
    reconstructionSubstitutionMap (sc := sc) p γ w ρ C C' Y b μ h q (A + D) =
      reconstructionSubstitutionMap (sc := sc) p γ w ρ C C' Y b μ h q A := by
  have hp : ∀ A', nestedPhase p q (A' + D) = nestedPhase p q A' := fun A' ↦ by
    funext c
    exact congrFun (expPhaseC_add_of_map_eq_zero q hn A') (c, 1)
  have hl' : expLinkC q (-(A + D)) = expLinkC q (-A) := by
    rw [expLinkC_neg, expLinkC_neg, hl]
  have hp' : nestedPhase p q (-(A + D)) = nestedPhase p q (-A) := by
    rw [← hp (-(A + D)), neg_add, neg_add_cancel_right]
  unfold reconstructionSubstitutionMap
  rw [hl, hp, hl', hp']

end ReconstructionCharge

end AbelianGauge.Extraction

namespace AbelianGauge

open Matrix Extraction AffineSignedPerm LatticeGauge
open scoped Kronecker

section FirstFamilyCharge

/-- **The first family `G₁` keeps the charge symmetry**, its quadratic form at one connection
(QED3.tex:12394 at 31a47c5: `M_k(X, -B)ᵀ = 𝖢⁻¹ M_k(X, B) 𝖢`, and :12397–12398: "anticommuting the
two transformed legs verifies the bilinear and mass-form identities"): for a charge conjugation
matrix `𝖢 = V` with `V V' = 1`, `Vᵀ = V'`, `V'² = -1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = ±Γ`,
blocks of `N₁ ≠ 0` chamber sites and the coarse phases `R_B = e^{iqτ_c B}` of any linear `τ_c`
(the source's `U_B(z', z)` at `τ_c = τ(z', z)`; `R_{-B} = R_B⁻¹`, `expPhaseC_neg`),
`Cg ⟨Ψ̄, M(X, -B) Ψ⟩ = ⟨Ψ̄, M(X, B) Ψ⟩` on the unit generators
(`Cg = legSpinSubst firstLegChart (swap 0 1) ![V, V']`, `transpose_weakenedDiracPrimitive_inv`). -/
theorem map_legSpinSubst_gaussianForm_weakenedDiracCell_neg {n Nc K sc : ℕ} [NeZero n]
    [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
    (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (π : B₁ → Bc) (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (q a b' : ℝ) (ℓ₁ : ℕ)
    [NeZero ℓ₁] [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ) (hVt : Vᵀ = V') (hV'V' : V' * V' = -1)
    {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) | β₁ v.1 = e} = N₁)
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (X : Finset (Fin 3 → ZMod K)) :
    map (legSpinSubst firstLegChart (Equiv.swap 0 1) ![V, V'])
        (gaussianForm (fromBlocks (weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π
          (expPhaseC q τc) q a b' ℓ₁ (-B) X) 0 0 0 :
            Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ)) =
      gaussianForm (fromBlocks (weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc)
        q a b' ℓ₁ B X) 0 0 0 :
          Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ) := by
  have hM : (weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' ℓ₁ (-B) X)ᵀ =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') *
        weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' ℓ₁ B X *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) := by
    have e1 : (fun c ↦ (-B) (LatticeLink.equivCubicalCell.symm c)) =
        -(fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) := rfl
    have h := transpose_weakenedDiracPrimitive_inv γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
      cubeNeighbours π (expPhaseC q τc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) hV hγV hΓV hN0 hN X
    rw [weakenedDiracCell, weakenedDiracCell, e1, expLinkC_neg, expPhaseC_neg, expPhaseC_neg]
    exact h
  have hVt' : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V)ᵀ = (1 : Matrix B₁ B₁ ℂ) ⊗ₖ V' := by
    rw [← kroneckerMap_transpose, transpose_one, hVt]
  rw [map_legSpinSubst_swap_gaussianForm, submatrix_firstLegChart_one_kronecker,
    submatrix_firstLegChart_one_kronecker]
  congr 1
  simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, fromBlocks_neg, neg_zero, hM, hVt']
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hV'V',
    Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one, Matrix.mul_one,
    kronecker_neg, one_kronecker_one, Matrix.neg_mul, Matrix.one_mul, neg_neg]

/-- **`Cg ⟨Ψ̄, M(X, -B) Ψ⟩ = ⟨Ψ̄, M(X, B) Ψ⟩` for the three-dimensional chamber spinors**
(QED3.tex:12394, :12397–12398 at 31a47c5) with RN1's `𝖢 = iγ₂` (`chamberChargeConj_spec`), for
blocks of `N₁ ≠ 0` chamber sites, at the coarse phases `e^{iqτ_c B}` of any linear `τ_c`. -/
theorem map_legSpinSubst_gaussianForm_weakenedDiracCell_neg_chamber {n Nc K sc : ℕ} [NeZero n]
    [NeZero Nc] [NeZero K] (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁]
    [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
    (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (π : B₁ → Bc) (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (q a b' : ℝ) (ℓ₁ : ℕ)
    [NeZero ℓ₁] [LinearOrder (FirstLeg (n * Nc) sc (Fin 2 ⊕ Fin 2) B₁)] {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) | β₁ v.1 = e} = N₁)
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (X : Finset (Fin 3 → ZMod K)) :
    map (legSpinSubst firstLegChart (Equiv.swap 0 1)
          ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
        (gaussianForm (fromBlocks (weakenedDiracCell (sc := sc) chamberGamma w ρ p L β₁ m
          chamberGammaFive τ π (expPhaseC q τc) q a b' ℓ₁ (-B) X) 0 0 0 :
            Matrix (FirstLeg (n * Nc) sc (Fin 2 ⊕ Fin 2) B₁)
              (FirstLeg (n * Nc) sc (Fin 2 ⊕ Fin 2) B₁) ℂ)) =
      gaussianForm (fromBlocks (weakenedDiracCell (sc := sc) chamberGamma w ρ p L β₁ m
        chamberGammaFive τ π (expPhaseC q τc) q a b' ℓ₁ B X) 0 0 0 :
          Matrix (FirstLeg (n * Nc) sc (Fin 2 ⊕ Fin 2) B₁)
            (FirstLeg (n * Nc) sc (Fin 2 ⊕ Fin 2) B₁) ℂ) := by
  obtain ⟨-, -, -, hC, -, hCt, hCC, hCC', hγC, hΓC, -⟩ := chamberChargeConj_spec
  have hγ : (fun μ : Fin 3 ↦ fromBlocks (Matrix.pauli μ) 0 0 (-Matrix.pauli μ)) =
      chamberGamma := rfl
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      chamberGammaFive := rfl
  rw [hγ] at hC hγC
  rw [hC] at hCt hCC hCC' hγC hΓC
  rw [hΓ] at hΓC
  exact map_legSpinSubst_gaussianForm_weakenedDiracCell_neg chamberGamma w ρ p L β₁ m
    chamberGammaFive τ π τc q a b' ℓ₁ hCC hγC (Or.inr hΓC) hCt (by rw [neg_mul_neg, hCC']) hN0 hN
      B X

end FirstFamilyCharge

end AbelianGauge

namespace AffineSignedPerm

open Matrix
open scoped Kronecker

/-- **The evaluation matrix of a spin-conjugated field**: if the Hölder rows commute with the spin
action, `E((1 ⊗ V') H (1 ⊗ V)) = (1 ⊗ V)ᵀ E(H) (1 ⊗ V')ᵀ` (the last on the ordinary and the Hölder
legs). -/
theorem evalMatrix_one_kronecker_mul_mul {C B Q s : Type*} [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q] [Fintype s]
    (H : Matrix (C × s) (B × s) ℂ)
    (δ : Matrix (Q × s) (C × s) ℂ) {V V' : Matrix s s ℂ}
    (hδ : δ * ((1 : Matrix C C ℂ) ⊗ₖ V') = ((1 : Matrix Q Q ℂ) ⊗ₖ V') * δ) :
    evalMatrix (((1 : Matrix C C ℂ) ⊗ₖ V') * H * ((1 : Matrix B B ℂ) ⊗ₖ V)) δ =
      ((1 : Matrix B B ℂ) ⊗ₖ V)ᵀ * evalMatrix H δ *
        fromBlocks ((1 : Matrix C C ℂ) ⊗ₖ V')ᵀ 0 0 ((1 : Matrix Q Q ℂ) ⊗ₖ V')ᵀ := by
  rw [evalMatrix, evalMatrix, mul_fromCols, fromCols_mul_fromBlocks]
  simp only [Matrix.mul_zero, add_zero, zero_add, transpose_mul, Matrix.mul_assoc]
  have hδt := congrArg transpose hδ
  rw [transpose_mul, transpose_mul] at hδt
  rw [hδt]

end AffineSignedPerm

namespace AbelianGauge

open Matrix Extraction AffineSignedPerm LatticeGauge Parametrix ChamberDirac
open scoped Kronecker

section SharpShiftCharge

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The barred sharp shift is the conjugated shift at `-B`**:
`J̄^#(s''; B', B) = 𝖢⁻¹ J^#(s''; -B', -B) 𝖢` on the first-localization legs, from
`H̄_k(s'', B) = 𝖢⁻¹ H_k(s'', -B) 𝖢` (the definition, QED3.tex:11384 at 31a47c5; `V = 𝖢`,
`V' = 𝖢⁻¹`) and the Hölder rows commuting with the spins (`holderQuotient_mul_one_kronecker`);
no condition on `V`, `V'`; at the coarse phases `e^{iqτ_c B}` of any linear `τ_c`, whose inverses
are the phases at `-B` (`expPhaseC_neg`). -/
theorem barWeakenedSharpShift_eq_mul_mul (V V' : Matrix s s ℂ)
    (B' B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ V V' B' B
      s'' =
      ((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
          (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ V').submatrix
          firstLegChart firstLegChart *
        weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ (-B') (-B)
          s'' *
        ((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
          (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ V).submatrix
          firstLegChart firstLegChart := by
  have hz : ∀ A : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      expLinkC q (fun c ↦ (-A) (LatticeLink.equivCubicalCell.symm c)) =
        (expLinkC q fun c ↦ A (LatticeLink.equivCubicalCell.symm c))⁻¹ := fun A ↦
    expLinkC_neg q _
  have hψ : ∀ A : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      expPhaseC q τ (fun c ↦ (-A) (LatticeLink.equivCubicalCell.symm c)) =
        (expPhaseC q τ fun c ↦ A (LatticeLink.equivCubicalCell.symm c))⁻¹ := fun A ↦
    expPhaseC_neg q τ _
  have hψc : ∀ A : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      expPhaseC q τc (fun c ↦ (-A) (LatticeLink.equivCubicalCell.symm c)) =
        (expPhaseC q τc fun c ↦ A (LatticeLink.equivCubicalCell.symm c))⁻¹ := fun A ↦
    expPhaseC_neg q τc _
  rw [submatrix_firstLegChart_one_kronecker, submatrix_firstLegChart_one_kronecker,
    barWeakenedSharpShift, weakenedSharpShift, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  rw [hz, hψ, hψc, hz, hψ, hψc, barWeakenedMeanField, barWeakenedMeanField,
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ V'),
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ V'),
    ← Matrix.sub_mul, ← Matrix.mul_sub, transpose_mul, transpose_mul, transpose_transpose,
    fromBlocks_transpose, transpose_transpose, transpose_transpose, transpose_zero,
    transpose_zero, Matrix.mul_assoc]

/-- **The sharp shifts of the first families keep the charge symmetry** (the shift part of the
first-localization symmetry, QED3.tex:12392–12393 at 31a47c5: `H_k(s'', -B) 𝖢 = 𝖢 H̄_k(s'', B)`,
`H̄_k(s'', -B) 𝖢 = 𝖢 H_k(s'', B)`, at the shifts `ψ^# ↦ ψ^# + J^# Ψ` of eq:rgnl-G2, eq:rgnl-G3,
:11541–11548): for `V V' = 1`, `Cg = legSpinSubst firstLegChart (swap 0 1) ![V, V']` carries the
shift at `(-B', -B)` to the shift at `(B', B)`. -/
theorem legSpinSubst_comp_pairMap_shiftRows_weakenedSharpShift_neg
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)] {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (B' B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    legSpinSubst firstLegChart (Equiv.swap 0 1) ![V, V'] ∘ₗ
        pairMap (shiftRows activityLegSet
          (weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ (-B')
            (-B) s''))
          (shiftRows activityLegSet (barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π
            (expPhaseC q τc) q a b' α ℓ₁ V V' (-B') (-B) s'')) =
      pairMap (shiftRows activityLegSet
          (weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ B' B
            s''))
          (shiftRows activityLegSet (barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π
            (expPhaseC q τc) q a b' α ℓ₁ V V' B' B s'')) ∘ₗ
        legSpinSubst firstLegChart (Equiv.swap 0 1) ![V, V'] := by
  rw [barWeakenedSharpShift_eq_mul_mul, barWeakenedSharpShift_eq_mul_mul, neg_neg, neg_neg]
  refine legSpinSubst_comp_pairMap_shiftRows_conj firstLegChart hV activityLegSet
    (fun j l h ↦ ?_) _ _
  rcases j with a | ⟨c, σ⟩ | ⟨r, σ⟩ <;> rcases l with a' | ⟨c', σ'⟩ | ⟨r', σ'⟩ <;>
    simp_all [activityLegSet, firstLegChart_inl, firstLegChart_inr_inl, firstLegChart_inr_inr]

/-- **The first families keep the charge symmetry** (reduction of the first-localization
symmetry, QED3.tex:12388–12399 at 31a47c5, to the charge of the incoming activity and of the mass
term on ALL connection pairs; the chamber discharge, for `𝓔` extended by zero off the symmetric
connection domain, is owed: Divergences NLM1-8.1-M′): for a charge conjugation matrix `𝖢 = V`
(`V V' = 1`, `Vᵀ = V'`, `V'² = -1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = ±Γ`) and blocks of `N₁ ≠ 0`
chamber sites, `Cg G_i(σ, X; -A, -𝒞, Z) = G_i(σ, X; A, 𝒞, -Z)` for the three first families
(eq:rgnl-G1–eq:rgnl-G3, :11538–11548; `-Z` is the photon field of the reflected box coordinates,
`weakenedBasisFluctuation_piCongrRight_iccNeg`), when `Cg 𝓔(X; -ζ) = 𝓔(X; ζ)` for every `ζ` and
`Cg y(X) = y(X)`. `G₁` by `map_legSpinSubst_gaussianForm_weakenedDiracCell_neg`, the shifts of
`G₂`, `G₃` by `legSpinSubst_comp_pairMap_shiftRows_weakenedSharpShift_neg`. Two incoming
families: `Cg G_i(σ, X; -A, -𝒞, Z; 𝓔') = G_i(σ, X; A, 𝒞, -Z; 𝓔)` when `Cg 𝓔'(X; -ζ) = 𝓔(X; ζ)`
(`𝓔' = 𝓔` is the statement above). -/
theorem map_legSpinSubst_weakenedFirstFamily_neg [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    {K' : ℕ} {V V' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ) (hVt : Vᵀ = V') (hV'V' : V' * V' = -1)
    {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) | β₁ v.1 = e} = N₁)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    {E' : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (hE : ∀ X ζ, map (legSpinSubst firstLegChart (Equiv.swap 0 1) ![V, V']) (E' X (-ζ)) =
      E X ζ)
    (hy : ∀ X, map (legSpinSubst firstLegChart (Equiv.swap 0 1) ![V, V']) (y X) = y X)
    (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ) :
    map (legSpinSubst firstLegChart (Equiv.swap 0 1) ![V, V'])
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf (-A) (-Cc)
          E' y i X σ) =
      weakenedFirstFamily γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ V V' (-Zf) A Cc E y i X
        σ := by
  have hB : -A + -Cc = -(A + Cc) := (neg_add A Cc).symm
  have hBZ : -A + -Cc + Zf (fun i ↦ σ (.inl i)) =
      -(A + Cc + (-Zf) (fun i ↦ σ (.inl i))) := by
    rw [Pi.neg_apply]; abel
  have hAZ : (-A + Zf (fun i ↦ σ (.inl i)), -Cc) = -(A + (-Zf) (fun i ↦ σ (.inl i)), Cc) := by
    rw [Pi.neg_apply, Prod.neg_mk]; congr 1; abel
  have hsh := fun x ↦ congrArg (fun φ ↦ φ x) (congrArg ExteriorAlgebra.map
    (legSpinSubst_comp_pairMap_shiftRows_weakenedSharpShift_neg (sc := sc) γ w ρ p L β₁ m Γ τ π τc
      q a b' α ℓ₁ hV (A + Cc + (-Zf) (fun i ↦ σ (.inl i))) (A + Cc) fun c ↦ σ (.inr c)))
  simp only [← map_comp_map, AlgHom.comp_apply] at hsh
  fin_cases i
  · simp only [weakenedFirstFamily, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [map_sub, hBZ, hB,
      map_legSpinSubst_gaussianForm_weakenedDiracCell_neg γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ hV
        hγV hΓV hVt hV'V' hN0 hN,
      map_legSpinSubst_gaussianForm_weakenedDiracCell_neg γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ hV
        hγV hΓV hVt hV'V' hN0 hN]
  · simp only [weakenedFirstFamily, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [map_sub, hBZ, hB, hsh, hAZ, hE, ← Prod.neg_mk, hE]
  · simp only [weakenedFirstFamily, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [map_sub, hBZ, hB, hsh, hy]

end SharpShiftCharge

end AbelianGauge

namespace AbelianGauge

open Matrix Extraction AffineSignedPerm LatticeGauge Parametrix ChamberDirac
open scoped Kronecker

section SeamPeriod

variable {n Nc K K' sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (ψc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) → B₁ → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] {D : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}

/-- **A period of the readings is a period of the Dirac cells**: if the coarse phases, the link
field and the fine phases do not see `D` (`ψ_c(C + D) = ψ_c(C)`, `e^{iq(C + D)} = e^{iqC}`,
`τ D = 0`), then `M(X, B + D) = M(X, B)`. At the antiperiodic character `D = 2 A_χ`
(`expLinkC_add_seam_add_seam`, `nestedPhaseMap_seam_eq_zero`, `coarseTransportMap_seam_eq_zero`). -/
theorem weakenedDiracCell_add_of_period
    (hψ : ∀ C, ψc (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = ψc C)
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (X : Finset (Fin 3 → ZMod K)) :
    weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' ℓ₁ (B + D) X =
      weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' ℓ₁ B X := by
  have hB : (fun c ↦ (B + D) (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) +
        fun c ↦ D (LatticeLink.equivCubicalCell.symm c) := rfl
  unfold weakenedDiracCell
  rw [hB, hψ, hl, expPhaseC_add_of_map_eq_zero q hτ]

/-- **A period of the readings is a period of the `J_k^#` shifts**: under the hypotheses of
`weakenedDiracCell_add_of_period` and `U_{B + D} = U_B` on all pairs, the shift matrices of the
first families agree at `(B' + D, B + D)` and `(B', B)`, barred (`U_{-B}`) and unbarred. -/
theorem weakenedSharpShift_add_of_period
    (hψ : ∀ C, ψc (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = ψc C)
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ B c c', pairTransport q (B + D) c c' = pairTransport q B c c')
    (B' B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ (B' + D) (B + D) s'' =
      weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ B' B s'' := by
  have hB : ∀ B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      (fun c ↦ (B + D) (LatticeLink.equivCubicalCell.symm c)) =
        (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) +
          fun c ↦ D (LatticeLink.equivCubicalCell.symm c) := fun _ ↦ rfl
  unfold weakenedSharpShift
  rw [hB B', hB B, hψ, hψ, hl, hl, expPhaseC_add_of_map_eq_zero q hτ,
    expPhaseC_add_of_map_eq_zero q hτ]
  simp only [hU]

theorem barWeakenedSharpShift_add_of_period (V V' : Matrix s s ℂ)
    (hψ : ∀ C, ψc (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = ψc C)
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ B c c', pairTransport q (B + D) c c' = pairTransport q B c c')
    (B' B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' (B' + D) (B + D)
        s'' =
      barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' B' B s'' := by
  have hB : ∀ B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      (fun c ↦ (B + D) (LatticeLink.equivCubicalCell.symm c)) =
        (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) +
          fun c ↦ D (LatticeLink.equivCubicalCell.symm c) := fun _ ↦ rfl
  have hUn : ∀ (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) c c',
      pairTransport q (-(B + D)) c c' = pairTransport q (-B) c c' := fun B c c' ↦ by
    rw [← hU (-(B + D)) c c', neg_add, neg_add_cancel_right]
  unfold barWeakenedSharpShift
  rw [hB B', hB B, hψ, hψ, hl, hl, expPhaseC_add_of_map_eq_zero q hτ,
    expPhaseC_add_of_map_eq_zero q hτ]
  simp only [hUn]

/-- **A period of the readings is a period of the fluctuation fields** `W_k^#`, `W̄_k^#` (under
the hypotheses of `weakenedSharpShift_add_of_period`). -/
theorem weakenedFluctuationField_add_of_period (c' : ℝ)
    (hψ : ∀ C, ψc (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = ψc C)
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ B c c', pairTransport q (B + D) c c' = pairTransport q B c c')
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ c' (B + D) s'' =
      weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ c' B s'' := by
  have hB : (fun c ↦ (B + D) (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) +
        fun c ↦ D (LatticeLink.equivCubicalCell.symm c) := rfl
  unfold weakenedFluctuationField
  rw [hB, hψ, hl, expPhaseC_add_of_map_eq_zero q hτ]
  simp only [hU]

theorem barWeakenedFluctuationField_add_of_period (V V' : Matrix s s ℂ)
    (hψ : ∀ C, ψc (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = ψc C)
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ B c c', pairTransport q (B + D) c c' = pairTransport q B c c')
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' (B + D) s'' =
      barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' B s'' := by
  have hB : (fun c ↦ (B + D) (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) +
        fun c ↦ D (LatticeLink.equivCubicalCell.symm c) := rfl
  have hUn : ∀ c c', pairTransport q (-(B + D)) c c' = pairTransport q (-B) c c' := fun c c' ↦ by
    rw [← hU (-(B + D)) c c', neg_add, neg_add_cancel_right]
  unfold barWeakenedFluctuationField
  rw [hB, hψ, hl, expPhaseC_add_of_map_eq_zero q hτ]
  simp only [hUn]

/-- **The first families at a shifted first connection** (the decoupling of the activity argument
from the fermion connection): if `D` is a period of the readings (hypotheses of
`weakenedSharpShift_add_of_period`), then `G_i(σ, X; A + D, 𝒞; 𝓔) = G_i(σ, X; A, 𝒞; 𝓔_D)` with
`𝓔_D(X; A, 𝒞) = 𝓔(X; A + D, 𝒞)`: the fermion objects read `A + 𝒞 + D`, the activity `A + D`. -/
theorem weakenedFirstFamily_add_of_period [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    (V V' : Matrix s s ℂ)
    (hψ : ∀ C, ψc (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = ψc C)
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ B c c', pairTransport q (B + D) c c' = pairTransport q B c c')
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)) :
    weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf (A + D) Cc E y =
      weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc
        (fun X ζ ↦ E X (ζ.1 + D, ζ.2)) y := by
  funext i X σ
  have hAC : A + D + Cc = A + Cc + D := add_right_comm _ _ _
  have hZ : A + Cc + D + Zf (fun i ↦ σ (.inl i)) = A + Cc + Zf (fun i ↦ σ (.inl i)) + D :=
    add_right_comm _ _ _
  have hAZ : A + D + Zf (fun i ↦ σ (.inl i)) = A + Zf (fun i ↦ σ (.inl i)) + D :=
    add_right_comm _ _ _
  fin_cases i
  · simp only [weakenedFirstFamily, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [hAC, hZ, weakenedDiracCell_add_of_period γ w ρ p L β₁ m Γ τ π ψc q a b' ℓ₁ hψ hl hτ,
      weakenedDiracCell_add_of_period γ w ρ p L β₁ m Γ τ π ψc q a b' ℓ₁ hψ hl hτ]
  · simp only [weakenedFirstFamily, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [hAC, hZ, hAZ, weakenedSharpShift_add_of_period γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ hψ hl hτ
      hU, barWeakenedSharpShift_add_of_period γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' hψ hl hτ hU]
  · simp only [weakenedFirstFamily, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [hAC, hZ, weakenedSharpShift_add_of_period γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ hψ hl hτ
      hU, barWeakenedSharpShift_add_of_period γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' hψ hl hτ hU]

end SeamPeriod

end AbelianGauge

namespace AbelianGauge

open Matrix Extraction AffineSignedPerm LatticeGauge Parametrix ChamberDirac
open scoped Kronecker

section FirstActivityCharge

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*} [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod N') → ℂ))
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

open Classical in
/-- **Reduction of `Cg E_{≤3}(X; -A, -𝒞, -ζ) = E_{≤3}(X; A, 𝒞, ζ)`** (QED3.tex:12400–12404 at
31a47c5) to the charge of the incoming activity and of the mass term on all connection pairs
(premises `hE`, `hy`, as in `map_legSpinSubst_weakenedFirstFamily_neg`; two incoming families
`Cg 𝓔'(X; -ζ) = 𝓔(X; ζ)`, the left side at `𝓔'`): for any localization
data `(𝒳, P₀, Y')`, the first activity `E_{≤3}(Y) = ∑ᵢ sub_{Y,B} Loc Gᵢ (Y)` with the
reconstruction substitution of barred rows `V' T_Y(-A) V`, at `-ζ` and photon field `Z`, is carried
by `Cg` to that at `ζ` and `-Z` (`map_firstActivity`;
`map_legSpinSubst_reconstructionSubstitution_neg` for `Cg sub_{Y,-B} = sub_{Y,B} Cg`,
:10938–10939). -/
theorem map_legSpinSubst_firstActivity_neg
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))]
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ) (hVt : Vᵀ = V') (hV'V' : V' * V' = -1)
    {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) | β₁ v.1 = e} = N₁)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (P₀ : Finset (Fin 3 → ZMod K) → Finset (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕
      (Fin 3 → ZMod K)))
    (Y' : Finset (Fin 3 → ZMod K) → Finset (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕
      (Fin 3 → ZMod K)) → Finset (Fin 3 → ZMod K))
    (bT μT hT : ℝ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    {E' : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (hE : ∀ X ζ, map (legSpinSubst firstLegChart (Equiv.swap 0 1) ![V, V']) (E' X (-ζ)) =
      E X ζ)
    (hy : ∀ X, map (legSpinSubst firstLegChart (Equiv.swap 0 1) ![V, V']) (y X) = y X)
    (Y : Finset (Fin 3 → ZMod K)) :
    map (legSpinSubst firstLegChart (Equiv.swap 0 1) ![V, V'])
        (firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map (reconstructionSubstitutionMap p γ w
          ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q
          (fun c ↦ ((-ζ).1 + (-ζ).2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf (-ζ).1
          (-ζ).2 E' y)
          Y) =
      firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map (reconstructionSubstitutionMap p γ w
          ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q
          (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ V V' (-Zf) ζ.1 ζ.2 E
          y) Y := by
  have hA : (fun c ↦ ((-ζ).1 + (-ζ).2) (LatticeLink.equivCubicalCell.symm c)) =
      -(fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) := by
    funext c
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.add_apply, Pi.neg_apply]
    abel
  rw [hA]
  refine (map_firstActivity (ExteriorAlgebra.map
    (legSpinSubst firstLegChart (Equiv.swap 0 1) ![V, V'])).toLinearMap 𝒳 P₀ Y' _
    (fun Y ↦ (ExteriorAlgebra.map (reconstructionSubstitutionMap p γ w ρ V V'
      {x | cubeIndex sc K x ∈ Y} bT μT hT q
      (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
    (fun Y x ↦ by
      simp only [AlgHom.toLinearMap_apply]
      convert map_legSpinSubst_reconstructionSubstitution_neg p γ w ρ hV
        {x | cubeIndex sc K x ∈ Y} bT μT hT q
        (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) x)
    _ Y).trans ?_
  congr 1
  funext i X t
  exact map_legSpinSubst_weakenedFirstFamily_neg γ w ρ p L β₁ m Γ τ π τc q a b' α ℓ₁ hV hγV hΓV hVt
    hV'V' hN0 hN Zf ζ.1 ζ.2 E y hE hy i X t

end FirstActivityCharge

end AbelianGauge

namespace AbelianGauge

open Matrix Extraction AffineSignedPerm LatticeGauge Parametrix ChamberDirac
open scoped Kronecker

section VertexCharge

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] [NeZero K']
  (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*} [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod N') → ℂ))
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

open Classical in
/-- **The first-localization part of the vertex is charge symmetric at the chamber spinors**
(the premise `ha` of `isChargeConjugate_fluctuationActivity_of_val_eq`, reduction: QED3.tex:12388–
12404 at 31a47c5, `Cg E_{≤3}(X; -A, -𝒞, -ζ) = E_{≤3}(X; A, 𝒞, ζ)` with the local terms of
`𝒱(X)`, :12414–12423): for RN1's `𝖢 = iγ₂`, blocks of `N₁ ≠ 0` chamber sites, any polymer sums
and localization data, the reconstruction substitution with barred rows `𝖢⁻¹ T_Y(-A) 𝖢`, photon
fields `Z' = -Z` (`hZ`; the box reflection, `weakenedBasisFluctuation_piCongrRight_iccNeg`), and
`𝓔`, `y` charge symmetric on all connection pairs (`hE`, `hy`; at the chamber data
`isChargeConjugate_univ_remainderFamily_of_mem_chamberActivitySpace`,
`map_legSpinSubst_localInteraction_zero_chamber`):
`Cg ∑_X (E_{≤3}(X; -ζ, Z) + I(X; -ζ)) = ∑_X (E_{≤3}(X; ζ, Z') + I(X; ζ))`, for every `ζ`. Two
incoming families: the left side at `𝓔'` with `Cg 𝓔'(X; -ζ) = 𝓔(X; ζ)` (the antiperiodic
assembly, `isChargeConjugate_chamberFluctuationLogarithm_add_of_val_eq`). -/
theorem map_legSpinSubst_sum_firstActivity_add_localInteraction_neg_chamber
    [LinearOrder (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N'))] {N₁ : ℕ}
    (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) | β₁ v.1 = e} = N₁)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (P₀ : Finset (Fin 3 → ZMod K) → Finset (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕
      (Fin 3 → ZMod K)))
    (Y' : Finset (Fin 3 → ZMod K) → Finset (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕
      (Fin 3 → ZMod K)) → Finset (Fin 3 → ZMod K))
    (bT μT hT ν' : ℝ) (m' : ℂ) (cube : ChamberSite (L ^ k * N') → Fin 3 → ZMod K)
    (Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (hZ : ∀ σ', Zf' σ' = -Zf σ')
    {E' : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 →
          ℂ)}
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 →
          ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (hE : ∀ X ζ, map (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) (E' X (-ζ)) = E X ζ)
    (hy : ∀ X, map (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) (y X) = y X)
    (𝒴 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)) :
    map (legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
      (∑ X ∈ 𝒴, (firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map
          (reconstructionSubstitutionMap p chamberGamma w ρ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) {x | cubeIndex sc K x ∈ Y} bT μT hT q
            (fun c ↦ ((-ζ).1 + (-ζ).2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
          (weakenedFirstFamily chamberGamma w ρ p L β₁ m chamberGammaFive τ π (expPhaseC q τc) q a
            b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Zf (-ζ).1 (-ζ).2 E'
            y) X +
        localInteraction cube (ordinaryGen (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') 0)
          (ordinaryGen (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') 1) ν' m'
          (fun X ↦ E' X (-ζ)) X)) =
      ∑ X ∈ 𝒴, (firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map
          (reconstructionSubstitutionMap p chamberGamma w ρ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) {x | cubeIndex sc K x ∈ Y} bT μT hT q
            (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
          (weakenedFirstFamily chamberGamma w ρ p L β₁ m chamberGammaFive τ π (expPhaseC q τc) q a
            b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Zf' ζ.1 ζ.2 E
            y) X +
        localInteraction cube (ordinaryGen (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') 0)
          (ordinaryGen (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') 1) ν' m'
          (fun X ↦ E X ζ) X) := by
  obtain ⟨-, -, -, hC, -, hCt, hCC, hCC', hγC, hΓC, -⟩ := chamberChargeConj_spec
  have hγ : (fun μ : Fin 3 ↦ fromBlocks (Matrix.pauli μ) 0 0 (-Matrix.pauli μ)) =
      chamberGamma := rfl
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      chamberGammaFive := rfl
  rw [hγ] at hC hγC
  rw [hC] at hCt hCC hCC' hγC hΓC
  rw [hΓ] at hΓC
  have hZf : Zf' = -Zf := funext hZ
  rw [map_sum, hZf]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [map_add, map_legSpinSubst_firstActivity_neg chamberGamma w ρ p β₁ m chamberGammaFive τ π τc q
    a b' α ℓ₁ hCC hγC (Or.inr hΓC) hCt (by rw [neg_mul_neg, hCC']) hN0 hN 𝒳 P₀ Y' bT μT hT Zf ζ E
    y hE hy X, map_legSpinSubst_localInteraction_neg_chamber hE]

open Classical in
/-- **The vertex charge symmetry at a shifted first connection** (the premise `ha` of
`isChargeConjugate_fluctuationActivity_of_val_eq` at the antiperiodic chain: the activity argument
`(𝒜 + D₀, 𝒞)`, the fermion connection `𝒜 + D₀ + 𝒞`): if `2 D₀` is a period of the fermion
readings (`τ_c (2 D₀) = 0`, `e^{iq(C + 2D₀)} = e^{iqC}`, `τ (2 D₀) = τ_k (2 D₀) = 0`,
`U_{B + 2D₀} = U_B`) and `Cg 𝓔(X; -𝒜 + D₀, -𝒞) = 𝓔(X; 𝒜 + D₀, 𝒞)`, then the vertex at
`(-𝒜 + D₀, -𝒞)` and photon field `Z` is carried by `Cg` to that at `(𝒜 + D₀, 𝒞)` and `Z' = -Z`.
At `-ζ` the fermions read `-(𝒜 + D₀ + 𝒞) + 2 D₀`, which they do not distinguish from
`-(𝒜 + D₀ + 𝒞)` (`reconstructionSubstitutionMap_add_of_period`,
`weakenedFirstFamily_add_of_period`); the two-family form of
`map_legSpinSubst_sum_firstActivity_add_localInteraction_neg_chamber` then applies at
`𝓔' = 𝓔(· + 2 D₀)`. -/
theorem map_legSpinSubst_sum_firstActivity_add_localInteraction_add_neg_chamber
    [LinearOrder (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N'))] {N₁ : ℕ}
    (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) | β₁ v.1 = e} = N₁)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (P₀ : Finset (Fin 3 → ZMod K) → Finset (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕
      (Fin 3 → ZMod K)))
    (Y' : Finset (Fin 3 → ZMod K) → Finset (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕
      (Fin 3 → ZMod K)) → Finset (Fin 3 → ZMod K))
    (bT μT hT ν' : ℝ) (m' : ℂ) (cube : ChamberSite (L ^ k * N') → Fin 3 → ZMod K)
    (Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (hZ : ∀ σ', Zf' σ' = -Zf σ')
    (D₀ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hτc : τc (fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hl : ∀ C, expLinkC q (C + fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) =
      expLinkC q C)
    (hτ : τ (fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hnp : nestedPhaseMap p L k ZMod.torusLift
      (fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ B c c', pairTransport q (B + (D₀ + D₀)) c c' = pairTransport q B c c')
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 →
          ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (hE : ∀ X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)), map (legSpinSubst firstLegChart
        (Equiv.swap 0 1) ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
        (E X (-ζ.1 + D₀, -ζ.2)) = E X (ζ.1 + D₀, ζ.2))
    (hy : ∀ X, map (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) (y X) = y X)
    (𝒴 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)) :
    map (legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
      (∑ X ∈ 𝒴, (firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map
          (reconstructionSubstitutionMap p chamberGamma w ρ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) {x | cubeIndex sc K x ∈ Y} bT μT hT q
            (fun c ↦ ((-ζ).1 + D₀ + (-ζ).2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
          (weakenedFirstFamily chamberGamma w ρ p L β₁ m chamberGammaFive τ π (expPhaseC q τc) q a
            b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Zf ((-ζ).1 + D₀)
            (-ζ).2 E y) X +
        localInteraction cube (ordinaryGen (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') 0)
          (ordinaryGen (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') 1) ν' m'
          (fun X ↦ E X ((-ζ).1 + D₀, (-ζ).2)) X)) =
      ∑ X ∈ 𝒴, (firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map
          (reconstructionSubstitutionMap p chamberGamma w ρ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) {x | cubeIndex sc K x ∈ Y} bT μT hT q
            (fun c ↦ (ζ.1 + D₀ + ζ.2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
          (weakenedFirstFamily chamberGamma w ρ p L β₁ m chamberGammaFive τ π (expPhaseC q τc) q a
            b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Zf' (ζ.1 + D₀) ζ.2
            E y) X +
        localInteraction cube (ordinaryGen (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') 0)
          (ordinaryGen (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') 1) ν' m'
          (fun X ↦ E X (ζ.1 + D₀, ζ.2)) X) := by
  have hψ := expPhaseC_add_of_map_eq_zero q hτc
  have hA : (fun c ↦ ((-ζ).1 + D₀ + (-ζ).2) (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ ((-(ζ.1 + D₀, ζ.2)).1 + (-(ζ.1 + D₀, ζ.2)).2)
        (LatticeLink.equivCubicalCell.symm c)) +
        fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c) := by
    funext c
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.add_apply, Pi.neg_apply]
    abel
  have hfam : weakenedFirstFamily chamberGamma w ρ p L β₁ m chamberGammaFive τ π (expPhaseC q τc)
      q a b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Zf ((-ζ).1 + D₀)
      (-ζ).2 E y =
      weakenedFirstFamily chamberGamma w ρ p L β₁ m chamberGammaFive τ π (expPhaseC q τc) q a b' α
        ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Zf
        (-(ζ.1 + D₀, ζ.2)).1 (-(ζ.1 + D₀, ζ.2)).2 (fun X p ↦ E X (p.1 + (D₀ + D₀), p.2)) y := by
    have h2 : (-ζ).1 + D₀ = (-(ζ.1 + D₀, ζ.2)).1 + (D₀ + D₀) := by
      simp only [Prod.fst_neg]
      abel
    rw [h2]
    exact weakenedFirstFamily_add_of_period chamberGamma w ρ p L β₁ m chamberGammaFive τ π
      (expPhaseC q τc) q a b' α ℓ₁ _ _ hψ hl hτ hU _ _ _ _ _
  have hloc : (fun X ↦ E X ((-ζ).1 + D₀, (-ζ).2)) =
      fun X ↦ (fun X p ↦ E X (p.1 + (D₀ + D₀), p.2)) X (-(ζ.1 + D₀, ζ.2)) := by
    funext X
    refine congrArg (E X) (Prod.ext ?_ rfl)
    change (-ζ).1 + D₀ = (-(ζ.1 + D₀, ζ.2)).1 + (D₀ + D₀)
    simp only [Prod.fst_neg]
    abel
  have hE₂ : ∀ X ζ', map (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
        ((fun X p ↦ E X (p.1 + (D₀ + D₀), p.2)) X (-ζ')) = E X ζ' := fun X ζ' ↦ by
    have h3 := hE X (ζ'.1 - D₀, ζ'.2)
    dsimp only at h3
    rw [sub_add_cancel] at h3
    have h4 : (-ζ').1 + (D₀ + D₀) = -(ζ'.1 - D₀) + D₀ := by
      simp only [Prod.fst_neg]
      abel
    change ExteriorAlgebra.map _ (E X ((-ζ').1 + (D₀ + D₀), (-ζ').2)) = E X ζ'
    rw [h4]
    exact h3
  rw [hA]
  simp only [reconstructionSubstitutionMap_add_of_period p chamberGamma w ρ _ _ _ bT μT hT q hl hnp]
  rw [hfam, hloc]
  exact map_legSpinSubst_sum_firstActivity_add_localInteraction_neg_chamber w ρ p β₁ m τ π τc q a
    b' α ℓ₁ hN0 hN 𝒳 P₀ Y' bT μT hT ν' m' cube Zf Zf' hZ E y hE₂ hy 𝒴 (ζ.1 + D₀, ζ.2)

end VertexCharge

end AbelianGauge

namespace AbelianGauge

open Matrix Extraction AffineSignedPerm LatticeGauge LatticeGauge.Abelian Parametrix ChamberDirac
  EuclideanSpace MeasureTheory
open scoped Kronecker

section ChargeAssembly

variable {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The input `hcov` of the charge symmetry at a shifted first connection**: for a period
`2 D₀` of the fermion readings (`τ_c (2 D₀) = 0`, `e^{iq(C + 2D₀)} = e^{iqC}`, `τ (2 D₀) = 0`,
`U_{B + 2D₀} = U_B`), the pair expectations of the fluctuation fields at `-𝒜 + D₀ - 𝒞` are those
at `𝒜 + D₀ + 𝒞` after `Cg` (`weakenedFluctuationField_add_of_period`: the fields at
`-(𝒜 + D₀ + 𝒞) + 2 D₀` and at `-(𝒜 + D₀ + 𝒞)` agree;
`gaussianMoment_weakenedFluctuationField_neg_vertex` at `(𝒜 + D₀, 𝒞)`). -/
theorem gaussianMoment_weakenedFluctuationField_add_neg_vertex {sc K : ℕ} [NeZero K]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (w : Fin 4 → ℝ) (ρ m q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (c' : ℝ)
    (D₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (hτc : τc (fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hl : ∀ C, expLinkC q (C + fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) =
      expLinkC q C)
    (hτ : τ (fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ B c c', pairTransport q (B + (D₀ + D₀)) c c' = pairTransport q B c c')
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    (U : Finset (Fin 3 → ZMod K))
    (u v : FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ
      Fin 2 → ℂ) :
    gaussianMoment (@diagonal ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ
        (fun a b ↦ LinearOrder.toDecidableEq a b) _ fun _ ↦ ((1 : ℂˣ) : ℂ))
        [pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ (ZMod.torusCast _) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' ((-ζ).1 + D₀ + (-ζ).2)
            (Localization.vertex U))
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ (ZMod.torusCast _) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) ((-ζ).1 + D₀ + (-ζ).2) (Localization.vertex U)) u,
        pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ (ZMod.torusCast _) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' ((-ζ).1 + D₀ + (-ζ).2)
            (Localization.vertex U))
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ (ZMod.torusCast _) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) ((-ζ).1 + D₀ + (-ζ).2) (Localization.vertex U)) v] =
      gaussianMoment (@diagonal ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ
        (fun a b ↦ LinearOrder.toDecidableEq a b) _ fun _ ↦ ((1 : ℂˣ) : ℂ))
        [pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ (ZMod.torusCast _) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' (ζ.1 + D₀ + ζ.2)
            (Localization.vertex U))
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ (ZMod.torusCast _) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (ζ.1 + D₀ + ζ.2) (Localization.vertex U))
          (legSpinSubst firstLegChart (Equiv.swap 0 1)
            ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)] u),
        pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ (ZMod.torusCast _) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' (ζ.1 + D₀ + ζ.2)
            (Localization.vertex U))
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ (ZMod.torusCast _) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (ζ.1 + D₀ + ζ.2) (Localization.vertex U))
          (legSpinSubst firstLegChart (Equiv.swap 0 1)
            ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)] v)] := by
  have hψ := expPhaseC_add_of_map_eq_zero q hτc
  have h1 : (-ζ).1 + D₀ + (-ζ).2 =
      (-(ζ.1 + D₀, ζ.2)).1 + (-(ζ.1 + D₀, ζ.2)).2 + (D₀ + D₀) := by
    simp only [Prod.fst_neg, Prod.snd_neg]
    abel
  rw [h1, weakenedFluctuationField_add_of_period chamberGamma w ρ (ZMod.torusCast _) L _ m
      chamberGammaFive τ _ (expPhaseC q τc) q a b' α ℓ₁ c' hψ hl hτ hU,
    barWeakenedFluctuationField_add_of_period chamberGamma w ρ (ZMod.torusCast _) L _ m
      chamberGammaFive τ _ (expPhaseC q τc) q a b' α ℓ₁ _ _ hψ hl hτ hU]
  exact gaussianMoment_weakenedFluctuationField_neg_vertex w ρ L m q a b' α ℓ₁
    (ZMod.torusCast _) _ (fun _ ↦ rfl) τ _ τc c' (ζ.1 + D₀, ζ.2) U u v

open Classical in
/-- **The charge symmetry of `E_k^#` at a shifted first connection** (reduction of [NL1,
prop:rgnl-symmetries, eq:rgnl-charge-symmetry], QED3.tex:12405–12494 at 31a47c5, to the lift
identity `hV`; NOT the source statement, Divergences NLM1-8.1-M′): the chamber data of
`isChargeConjugate_chamberFluctuationLogarithm_of_val_eq`, read at `(𝒜 + D₀, 𝒞)`, where the fermion
objects see the connection `𝒜 + D₀ + 𝒞` and the activity `𝓔` its argument `(𝒜 + D₀, 𝒞)`. If `2 D₀`
is a period of the fermion readings (`τ_c (2 D₀) = 0`, `e^{iq(C + 2D₀)} = e^{iqC}`,
`τ (2 D₀) = τ_k (2 D₀) = 0`, `U_{B + 2D₀} = U_B` on all pairs) and
`Cg 𝓔(X; -𝒜 + D₀, -𝒞) = 𝓔(X; 𝒜 + D₀, 𝒞)` for every pair, with the legs and evenness premises of
the unshifted form and the lift values `hV` at the shifted pairs, then
`ζ ↦ E_k^#(X; ζ.1 + D₀, ζ.2)` is charge symmetric on `dom`. At `D₀ = 0` this is
`isChargeConjugate_chamberFluctuationLogarithm_of_val_eq`; at the antiperiodic character
`D₀ = A_χ` (`e^{iqα_χ} = -1`) it is the chain's `E_k^#`, whose fermions read `𝒜 + A_χ + 𝒞` and
whose activity `𝓔^r(· - A_χ)` is charge symmetric when `𝓔^r` is
(`isChargeConjugate_chamberActivityLogarithm_of_val_eq`, ChamberAntiperiodicCharge). The vertex and
the pair expectations at `-ζ` read the fermions at `-(𝒜 + D₀ + 𝒞) + 2 D₀`
(`map_legSpinSubst_sum_firstActivity_add_localInteraction_add_neg_chamber`,
`gaussianMoment_weakenedFluctuationField_add_neg_vertex`); the rest is the unshifted assembly. -/
theorem isChargeConjugate_chamberFluctuationLogarithm_add_of_val_eq
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ) (ρ m : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (hM : 2 * L ≤ M) (c' bT μT hT ν' : ℝ) (m' : ℂ)
    (D₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (hτc : τc (fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hl : ∀ C, expLinkC q (C + fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) =
      expLinkC q C)
    (hτ : τ (fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hnp : nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift
      (fun c ↦ (D₀ + D₀) (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ B c c', pairTransport q (B + (D₀ + D₀)) c c' = pairTransport q B c c')
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (hE : ∀ X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)),
      map (legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) (E X (-ζ.1 + D₀, -ζ.2)) =
        E X (ζ.1 + D₀, ζ.2))
    (hy : ∀ X, map (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) (y X) = y X)
    (hEl : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Sum.inr ''
      {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ}))
    (hyl : ∀ X, y X ∈ supportAlg ℂ (Sum.inr ''
      {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ}))
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)))
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hV : ∀ ζ, ζ ∈ dom ∨ -ζ ∈ dom → ∀ (Y : 𝒴)
      (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀),
      ExteriorAlgebra.WeightedEven.val _ (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (ExteriorAlgebra.WeightedEven.liftContinuous
          (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g)) (fun z ↦
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c'
            (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E y
            𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ))
            (ζ.1 + D₀, ζ.2) Y) z) =
        chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E y
          𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ))
          (ζ.1 + D₀, ζ.2) Y) :
    IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) dom
      (fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ (torusBlockIndex L (M * K'))
          (expPhaseC q τc)
        q a b' α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν'
        m' E y 𝒳 bE p₀ wW wl 𝒴 Λ X (ζ.1 + D₀, ζ.2)) := by
  obtain rfl : 𝒳 = univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected := Finset.ext fun X ↦ by simp [h𝒳c X]
  obtain rfl : 𝒴 = univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected := Finset.ext fun X ↦ by simp [h𝒴c X]
  obtain rfl : Λ = univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected := Finset.ext fun X ↦ by simp [hΛc X]
  have hsc : 2 * (L * L ^ k) ≤ L ^ k * M := by
    calc 2 * (L * L ^ k) = L ^ k * (2 * L) := by ring
      _ ≤ L ^ k * M := Nat.mul_le_mul_left _ hM
  have hn : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hp₀ : 0 < p₀ := Fact.out
  have hcg : ((LinearEquiv.ofInvolutive (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)])
      (legSpinSubst_swap_involutive _ smul_chamberGamma_one_mul_self) :
        (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ]
        (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)) :
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)) =
      legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)] :=
    LinearMap.ext fun _ ↦ rfl
  have e : ∀ (U : Finset (Fin 3 → ZMod (L * K')))
      (g : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
        ((((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ×
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))),
      ∑ t ∈ univ.filter fun t : (univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
          ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (X : Set (Fin 3 → ZMod (L * K')))).Connected) ↦ (t : Finset _) ⊆ U, g t =
        ∑ Y ∈ (univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
          ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (X : Set (Fin 3 → ZMod (L * K')))).Connected) with Y ⊆ U, g Y := fun U g ↦ by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_coe_sort _ fun Y ↦ if Y ⊆ U then g Y else 0
  suffices key : IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) dom
      (fluctuationActivity (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2)) wl wW
        (Ω := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          Set.Icc (-p₀) p₀) (fun _ ↦ 1) (fun _ ↦ ProbabilityTheory.boxGaussian p₀)
        (Subtype.val : (univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
          ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (X : Set (Fin 3 → ZMod (L * K')))).Connected) → Finset (Fin 3 → ZMod (L * K')))
        (fun ζ Y ↦ WeightedEven.liftContinuous _ _ fun z ↦
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c'
            (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E y
            (univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
              ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
                (X : Set (Fin 3 → ZMod (L * K')))).Connected)
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ))
            (ζ.1 + D₀, ζ.2) Y)
        (univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
          ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (X : Set (Fin 3 → ZMod (L * K')))).Connected)) by
    intro X ζ hζ
    have k2 := key X ζ hζ
    unfold fluctuationActivity at k2
    unfold chamberFluctuationLogarithm fluctuationActivity
    beta_reduce at k2 ⊢
    exact k2
  rw [← hcg]
  refine isChargeConjugate_fluctuationActivity_of_val_eq wl wW (fun _ ↦ 1)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀)
    (LinearEquiv.ofInvolutive _ (legSpinSubst_swap_involutive _ smul_chamberGamma_one_mul_self))
    Subtype.val (fun t ↦ ?_) _ _ (fun Y hY ↦ (mem_filter.1 hY).2)
    (fun ζ Φ t ↦ chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
      (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ (torusBlockIndex L (M * K'))
        (expPhaseC q τc) q
      a b' α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E
      y (univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected)
      (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (Φ c : ℝ))
      (ζ.1 + D₀, ζ.2) t) hV
    (fun ζ U ↦ pairMap (weakenedFluctuationField (sc := L ^ k * M) chamberGamma w ρ
        (ZMod.torusCast _) L (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
        (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' (ζ.1 + D₀ + ζ.2)
          (Localization.vertex U))
      (barWeakenedFluctuationField (sc := L ^ k * M) chamberGamma w ρ (ZMod.torusCast _) L
        (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ (torusBlockIndex L (M * K'))
          (expPhaseC q τc)
        q a b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
        (ζ.1 + D₀ + ζ.2) (Localization.vertex U)))
    (fun ζ U Φ ↦ ∑ X ∈ (univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) with X ⊆ U,
      (firstActivity (univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
          ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (X : Set (Fin 3 → ZMod (L * K')))).Connected)
        (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
        (fun Y ↦ (ExteriorAlgebra.map (reconstructionSubstitutionMap (ZMod.torusCast _) chamberGamma
          w ρ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
          {x | cubeIndex (L ^ k * M) (L * K') x ∈ Y} bT μT hT q
          (fun c ↦ (ζ.1 + D₀ + ζ.2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
        (weakenedFirstFamily chamberGamma w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ (torusBlockIndex L (M * K'))
            (expPhaseC q τc)
          q a b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (Φ c : ℝ)) (ζ.1 + D₀)
          ζ.2 E y)
          X +
      localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) ν' m' (fun X ↦ E X (ζ.1 + D₀, ζ.2)) X))
    (fun ζ U ↦ ∑ X ∈ (univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) with X ⊆ U,
      localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) ν' m' (fun X ↦ E X (ζ.1 + D₀, ζ.2)) X)
    (fun ζ U Φ ↦ Subalgebra.sum_mem _ fun X _ ↦ add_mem
      (by
        have h := firstActivity_reconstruction_mem_even (γ := chamberGamma) (w := w) (ρ := ρ)
          (p := ZMod.torusCast _) (β₁ := torusBlockIndex (L ^ k) (L * (M * K'))) (m := m)
          (Γ := chamberGammaFive) (τ := τ) (π := torusBlockIndex L (M * K')) (ψc := expPhaseC q τc)
          (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁)
          (𝒳 := univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
            ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
              (X : Set (Fin 3 → ZMod (L * K')))).Connected)
          (V := Complex.I • chamberGamma 1) (V' := -(Complex.I • chamberGamma 1))
          (Zf := weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (Φ c : ℝ))
          (A := ζ.1 + D₀) (Cc := ζ.2) hEe hye bT μT hT X
        unfold reconstructionSubstitution at h
        convert h)
      (localInteraction_mem_even (fun X ↦ hEe X (ζ.1 + D₀, ζ.2)) m' X))
    (fun ζ U ↦ Subalgebra.sum_mem _ fun X _ ↦
      localInteraction_mem_even (fun X ↦ hEe X (ζ.1 + D₀, ζ.2)) m' X)
    (Homeomorph.piCongrRight fun _ ↦ ProbabilityTheory.iccNeg p₀)
    (ProbabilityTheory.measurePreserving_piCongrRight_iccNeg hp₀)
    (fun ζ _ U Φ ↦ (e U _).trans (sum_chamberFiniteActivity_filter_subset_torusBlocks chamberGamma
      w ρ m chamberGammaFive τ (expPhaseC q τc) q a b' α ℓ₁ hn hsc c' (Complex.I • chamberGamma 1)
      (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E y _ (ζ.1 + D₀, ζ.2) hEl hyl U))
    (fun ζ _ U u v ↦ by
      exact gaussianMoment_weakenedFluctuationField_add_neg_vertex w ρ m q a b' α ℓ₁ τ τc c' D₀
        hτc hl hτ hU ζ U u v)
    (fun ζ _ U Φ ↦ by
      rw [hcg]
      exact map_legSpinSubst_sum_firstActivity_add_localInteraction_add_neg_chamber w ρ
        (ZMod.torusCast _) _ m τ _ τc q a b' α ℓ₁ (N₁ := (L ^ k) ^ 3 * 48)
        (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (NeZero.ne L))) (by norm_num))
        (card_filter_torusBlockIndex_chamberSite (L ^ k) (L * (M * K'))) _ _ _ bT μT hT ν' m' _
        _ _ (fun σ' ↦ weakenedBasisFluctuation_piCongrRight_iccNeg k bE Φ σ') D₀ hτc hl hτ hnp hU
        E y hE hy _ ζ)
    (fun ζ _ U ↦ by
      rw [hcg, map_sum]
      exact Finset.sum_congr rfl fun X _ ↦ map_legSpinSubst_localInteraction_neg_chamber
        (E' := fun X p ↦ E X (p.1 + D₀, p.2)) (E := fun X p ↦ E X (p.1 + D₀, p.2))
        (fun X p ↦ hE X p) _ ν' m' ζ X)
  obtain ⟨⟨x, hx⟩⟩ := (mem_filter.1 t.2).2.nonempty
  exact ⟨x, hx⟩

open Classical in
/-- **The charge symmetry of `E_k^#` at the chamber data** (reduction of [NL1,
prop:rgnl-symmetries, eq:rgnl-charge-symmetry], QED3.tex:12405–12494 at 31a47c5, to the lift
identity `hV`; NOT the source statement, Divergences NLM1-8.1-M′): at the chamber generators
(`γ = chamberGamma`, `Γ = γ₅`, RN1's `𝖢 = iγ₂` and `𝖢⁻¹ = -𝖢` on the barred rows), the reduction
`torusCast`, the unit blocks `torusBlockIndex (L^k)`, the coarse blocks `torusBlockIndex L`, cubes
of side `L^k M` with `M ≥ 2 L`, the fine and coarse phases `e^{iqτ B}`, `e^{iqτ_c B}` of any
linear `τ`, `τ_c` (at the source frame `τ = τ_k`, `τ_c = τ(z', z)`: the source's `H_k^#`,
QED3.tex:7618–7657), the source's polymer families (all connected polymers in both
localizations and in the Mayer expansion, QED3.tex:12012–12024, prescribed by membership) and the
box laws `boxGaussian p₀`:
let the activities `E`, `y` be charge symmetric for every connection pair, have legs admissible
for their polymer, and be even (at the chamber activity `𝓔^r` and the mass term these are
`isChargeConjugate_univ_remainderFamily_of_mem_chamberActivitySpace`,
`map_legSpinSubst_localInteraction_zero_chamber`,
`remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace`,
`localInteraction_zero_mem_supportAlg_isActivityLeg`, `remainderFamily_mem_even`,
`localInteraction_mem_even`). If the continuous lifts of the local terms have the values `F(z, Y)`
on `dom ∪ -dom` (`hV`; at the norm-chain constants and `dom = R̃_k^- × 𝔛_k` it is the first
clause of `…_le_chamber`, `val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation`,
discharged in `…_le_connected`, ChamberScaledCorrectionSymmetry), then
`Cg E_k^#(X; -ζ) = E_k^#(X; ζ)` on `dom`, `Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ`: the subvolume
substitution (`sum_chamberFiniteActivity_filter_subset_torusBlocks`), the pair expectations
(`gaussianMoment_weakenedFluctuationField_neg_vertex`), the vertex
(`map_legSpinSubst_sum_firstActivity_add_localInteraction_neg_chamber`, with the box reflection
`weakenedBasisFluctuation_piCongrRight_iccNeg`, `measurePreserving_piCongrRight_iccNeg`) and the
local terms (`map_legSpinSubst_localInteraction_neg_chamber`) enter
`isChargeConjugate_fluctuationActivity_of_val_eq`. It is the case `D₀ = 0` of
`isChargeConjugate_chamberFluctuationLogarithm_add_of_val_eq`. -/
theorem isChargeConjugate_chamberFluctuationLogarithm_of_val_eq
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ) (ρ m : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (hM : 2 * L ≤ M) (c' bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (hE : ∀ X ζ, map (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) (E X (-ζ)) = E X ζ)
    (hy : ∀ X, map (legSpinSubst firstLegChart (Equiv.swap 0 1)
      ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) (y X) = y X)
    (hEl : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Sum.inr ''
      {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ}))
    (hyl : ∀ X, y X ∈ supportAlg ℂ (Sum.inr ''
      {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ}))
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)))
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hV : ∀ ζ, ζ ∈ dom ∨ -ζ ∈ dom → ∀ (Y : 𝒴)
      (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀),
      ExteriorAlgebra.WeightedEven.val _ (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (ExteriorAlgebra.WeightedEven.liftContinuous
          (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g)) (fun z ↦
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c'
            (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E y
            𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) z) =
        chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E y
          𝒳
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) :
    IsChargeConjugate (legSpinSubst firstLegChart (Equiv.swap 0 1)
        ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)]) dom
      (chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τ (torusBlockIndex L (M * K'))
          (expPhaseC q τc)
        q a b' α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν'
        m' E y 𝒳 bE p₀ wW wl 𝒴 Λ) := by
  have hz : (fun c ↦ ((0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) + 0)
      (LatticeLink.equivCubicalCell.symm c)) = 0 := by
    funext c
    simp
  have key := isChargeConjugate_chamberFluctuationLogarithm_add_of_val_eq w ρ m τ τc q a b' α ℓ₁
    hM c' bT μT hT ν' m' 0 (by rw [hz]; exact map_zero _) (fun C ↦ by rw [hz, add_zero])
    (by rw [hz]; exact map_zero _) (by rw [hz]; exact map_zero _)
    (fun B c c' ↦ by rw [add_zero, add_zero]) E y
    (fun X ζ ↦ by rw [add_zero, add_zero]; exact hE X ζ) hy hEl hyl hEe hye bE p₀ wW wl h𝒳c h𝒴c
    hΛc (fun ζ hζ Y z ↦ by rw [add_zero]; exact hV ζ hζ Y z)
  intro X ζ hζ
  have k := key X ζ hζ
  beta_reduce at k
  rw [add_zero, add_zero] at k
  exact k

end ChargeAssembly

end AbelianGauge
