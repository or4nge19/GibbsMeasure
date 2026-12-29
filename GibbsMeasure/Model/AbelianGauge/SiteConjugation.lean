/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ArrayTiltDenominator
public import GibbsMeasure.Model.AbelianGauge.CoordinateChessboard
public import GibbsMeasure.Model.ChamberDirac.Chirality

/-!
# The on-site conjugation of the chamber fields and the reality of the chamber functional

The Grassmann reflection with the identity map of the chamber sites, `siteConj J`
(`ψ_α(y) ↦ -∑_β ψ̄_β(y) J_{βα}`, `ψ̄_α(y) ↦ -∑_β J_{αβ} ψ_β(y)`, coefficients conjugated,
products reversed), conjugates the chamber functional at a chirality `γ₅` of a Hermitian family
`γ`. The chamber Dirac matrix is real for the conjugation by `1 ⊗ γ₅`,
`(1 ⊗ γ₅) 𝒟ᴴ (1 ⊗ γ₅) = 𝒟` (FBM1 (dirac-realpart),
`one_kronecker_mul_chamberDirac_mul_one_kronecker_eq_conjTranspose`), so
`Z[siteConj γ₅ ∘ G] = conj Z[G]` for every integrand `G`, at the same gauge field (no `A ↦ -A`),
and the same for the tilted functional at every real tilt. No evenness of the tilt is used.

* `siteConj`: the on-site conjugation; `siteConj_eq_map_pairMap_reverse`: it is the substitution
  `pairMap (-(1 ⊗ Jᵀ)) (-(1 ⊗ J))` of the conjugated reversal; `berezin_siteConj`:
  `∫ siteConj J ξ = conj ∫ ξ` for `J² = 1`; `siteConj_mul_of_mem_even_left`.
* `siteConj_exp_gaussianForm_chamberDirac`: `siteConj γ₅ e^{-S(u)} = e^{-S(u)}`.
* `chamberFunctional_siteConj`, `tiltedValue_siteConj`: the reality identities.
* `chamberFunctional_smul_psi_mul_psiBar`, `chamberFunctional_siteConj_bilinear_witness`,
  `tiltedValue_siteConj_bilinear_witness`: at the Pauli doubling with `γ₅ = (0 1; 1 0)` and the
  fermion bilinear `(𝒟_A ψ)_a ψ̄_a`, both sides are nonzero (`Z[1] > 0`, tilted value `1`).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L1156–1167 (the
  reflected Berezin integral and functional, at a mirror; here at the identity map of the sites).
* FBM1: *Chamber fermion locality and local integration*, §2.1 (dirac-realpart).
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra AffineSignedPerm MeasureTheory
open scoped Kronecker

namespace AbelianGauge

/-! ### The on-site conjugation -/

section SiteConj

variable {n : ℕ} {X : Type*} [DecidableEq X] [Fintype X] {s : Type*} [Fintype s]
  [DecidableEq s]

/-- **The on-site conjugation of the chamber fields** with spin matrix `J`: the Grassmann
reflection with the identity map of the chamber sites, `reverse ∘ mapSemilinear Θ₀`,
`Θ₀ ψ_α(y) = -∑_β ψ̄_β(y) J_{βα}`, `Θ₀ ψ̄_α(y) = -∑_β J_{αβ} ψ_β(y)`. Antilinear, reversing
products. -/
def siteConj (J : Matrix s s ℂ) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ]
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) where
  toFun x := CliffordAlgebra.reverse (mapSemilinear (grassmannReflection id J) x)
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [mapSemilinear_smul, map_smul]

theorem siteConj_apply (J : Matrix s s ℂ)
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    siteConj J x = CliffordAlgebra.reverse (mapSemilinear (grassmannReflection id J) x) :=
  rfl

theorem siteConj_one (J : Matrix s s ℂ) :
    siteConj J (1 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) =
      1 := by
  rw [siteConj_apply, map_one, CliffordAlgebra.reverse.map_one]

/-- **The on-site conjugation is a substitution of the conjugated reversal**:
`siteConj J ξ = pairMap (-(1 ⊗ Jᵀ)) (-(1 ⊗ J)) (reverse (pairConj ξ))`. -/
theorem siteConj_eq_map_pairMap_reverse (J : Matrix s s ℂ)
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    siteConj J x = map (pairMap
      (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Jᵀ))
      (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ J)))
      (CliffordAlgebra.reverse (mapSemilinear pairConj x)) := by
  have hGR := grassmannReflection_eq_relabel_pairMap_pairConj
    (Equiv.refl (X × SignedPerm (Fin (n + 1)))) (fun _ ↦ rfl) J
  have hrel : (relabel ((Equiv.refl (X × SignedPerm (Fin (n + 1)))).prodCongr
      (Equiv.refl s))).toLinearMap = (LinearMap.id :
        (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) :=
    LinearMap.ext fun _ ↦ rfl
  have hmap : mapSemilinear (grassmannReflection id J) x =
      map (pairMap
        (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Jᵀ))
        (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ J)))
        (mapSemilinear pairConj x) := by
    change mapSemilinear (grassmannReflection (Equiv.refl (X × SignedPerm (Fin (n + 1)))) J) x = _
    rw [hGR, hrel, LinearMap.id_comp, ← mapSemilinear_comp, RingHom.comp_apply,
      mapSemilinear_eq_map]
    all_goals rfl
  rw [siteConj_apply, hmap, ← map_reverse]

/-- The on-site conjugation keeps the even elements. -/
theorem siteConj_mem_even (J : Matrix s s ℂ)
    {x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    siteConj J x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) := by
  have h := mapSemilinear_mem_even (grassmannReflection id J) hx
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at h ⊢
  exact (CliffordAlgebra.reverse_mem_evenOdd_iff _).2 h

/-- The on-site conjugation is multiplicative on products with an even left factor. -/
theorem siteConj_mul_of_mem_even_left (J : Matrix s s ℂ)
    {x y : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    siteConj J (x * y) = siteConj J x * siteConj J y := by
  rw [siteConj_apply, map_mul, CliffordAlgebra.reverse.map_mul, ← siteConj_apply,
    ← siteConj_apply]
  exact Subalgebra.mem_center_iff.1 (even_le_center (siteConj_mem_even J hx)) _

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **The on-site conjugation conjugates the Berezin integral** (QED3.tex 31a47c5 L1156–1158 at
the identity map of the sites): `∫ siteConj J ξ = conj ∫ ξ` for `J² = 1`, the sign of the reversal
cancelling that of the exchange `ψ ↔ ψ̄`, and `det(-1 ⊗ Jᵀ) det(-1 ⊗ J) = 1`. -/
theorem berezin_siteConj {J : Matrix s s ℂ} (hJ : J * J = 1)
    (ξ : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    berezin (Pi.basisFun ℂ _) (siteConj J ξ) = star (berezin (Pi.basisFun ℂ _) ξ) := by
  rw [siteConj_eq_map_pairMap_reverse, berezin_map_pairMap,
    berezin_reverse_mapSemilinear_pairConj]
  convert one_mul (star (berezin (Pi.basisFun ℂ _) ξ)) using 2
  convert det_neg_one_kronecker_transpose_mul_det_neg_one_kronecker
    (ι := X × SignedPerm (Fin (n + 1))) hJ

variable [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The on-site conjugation fixes the Gaussian of the chamber action** at a chirality `γ₅` of a
Hermitian family (`γ₅² = 1`, `γ₅ γ_μ γ₅ = -γ_μ`): `siteConj γ₅ e^{-S(u)} = e^{-S(u)}`, since
`(1 ⊗ γ₅) 𝒟ᴴ (1 ⊗ γ₅) = 𝒟` (FBM1 (dirac-realpart)). -/
theorem siteConj_exp_gaussianForm_chamberDirac {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) {γ₅ : Matrix s s ℂ} (h₅ : γ₅ * γ₅ = 1)
    (hanti : ∀ μ, γ₅ * γ μ * γ₅ = -γ μ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    siteConj γ₅ (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M u))) =
      IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M u)) := by
  have hT : (-((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      γ₅ᵀ))ᵀ = -((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
        γ₅) := by
    rw [transpose_neg, ← kroneckerMap_transpose, transpose_one, transpose_transpose]
  have hKK : (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ γ₅ *
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ γ₅) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, h₅, one_kronecker_one]
  have key : ∀ {K D E : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ}, K * K = 1 → K * D * K = E → -K * E * -K = D :=
    fun {K D E} hK h ↦ by
      have e : K * (K * D * K) * K = K * K * D * (K * K) := by simp only [Matrix.mul_assoc]
      simp only [neg_mul, mul_neg, neg_neg]
      rw [← h, e, hK, Matrix.one_mul, Matrix.mul_one]
  rw [siteConj_eq_map_pairMap_reverse, reverse_mapSemilinear_exp_gaussianForm,
    IsNilpotent.map_exp (isNilpotent_gaussianForm _), map_pairMap_gaussianForm, hT,
    key hKK (one_kronecker_mul_chamberDirac_mul_one_kronecker_eq_conjTranspose p w ρ M u hγ h₅
      hanti)]

/-- **The reality of the chamber functional under the on-site conjugation**: for a Hermitian
family `γ` with a chirality `γ₅` (`γ₅² = 1`, `γ₅ γ_μ γ₅ = -γ_μ`) and every Grassmann-valued
integrand `G`, `Z[c ↦ siteConj γ₅ (G c)] = conj Z[G]`, at the same gauge field: the fermion form
is real at fixed `A`, `(1 ⊗ γ₅) 𝒟_Aᴴ (1 ⊗ γ₅) = 𝒟_A`. -/
theorem chamberFunctional_siteConj {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) {γ₅ : Matrix s s ℂ} (h₅ : γ₅ * γ₅ = 1)
    (hanti : ∀ μ, γ₅ * γ μ * γ₅ = -γ μ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ siteConj γ₅ (G c)) =
      starRingEnd ℂ (chamberFunctional p γ w ρ M τ r G) := by
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, starRingEnd_apply, ← berezin_siteConj h₅,
    siteConj_mul_of_mem_even_left γ₅ (exp_gaussianForm_mem_even _),
    siteConj_exp_gaussianForm_chamberDirac p hγ h₅ hanti]

/-- **The reality of the tilted functional under the on-site conjugation**: for a real character
expression `V` of the field strength (`lift cV = V`) and every real tilt `t`,
`μ^t(c ↦ siteConj γ₅ (G c)) = conj μ^t(G)`; the weight `e^{tV(F)}` is real. -/
theorem tiltedValue_siteConj {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    {γ₅ : Matrix s s ℂ} (h₅ : γ₅ * γ₅ = 1) (hanti : ∀ μ, γ₅ * γ μ * γ₅ = -γ μ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)
    (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F = V F) (t : ℝ)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    tiltedValue p γ w ρ M τ r cV t (fun c ↦ siteConj γ₅ (G c)) =
      starRingEnd ℂ (tiltedValue p γ w ρ M τ r cV t G) := by
  have hE : ∀ F, starRingEnd ℂ (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _
      RandomField.charMonoidHom cV) F) = NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _
        RandomField.charMonoidHom cV) F := fun F ↦ by
    have h : NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
        F = (Real.exp (t * V F) : ℂ) := by
      rw [BoundedContinuousFunction.exp_apply, BoundedContinuousFunction.smul_apply, hV,
        smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [h, Complex.conj_ofReal]
  have hnum : (fun c ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _
      RandomField.charMonoidHom cV) (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c) •
        siteConj γ₅ (G c)) = fun c ↦ siteConj γ₅ (NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
            (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c) • G c) :=
    funext fun c ↦ by rw [map_smulₛₗ, hE]
  have hden : (fun c ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _
      RandomField.charMonoidHom cV) (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c) •
        (1 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) =
      fun c ↦ siteConj γ₅ (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _
        RandomField.charMonoidHom cV) (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c) •
          (1 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :=
    funext fun c ↦ by rw [map_smulₛₗ, hE, siteConj_one]
  rw [tiltedValue, tiltedValue, map_div₀, hnum,
    chamberFunctional_siteConj p hγ h₅ hanti w ρ M τ r]
  congr 1
  exact (congrArg (chamberFunctional p γ w ρ M τ r) hden).trans
    (chamberFunctional_siteConj p hγ h₅ hanti w ρ M τ r _)

end SiteConj

/-! ### Witnesses at a fermion bilinear -/

section Witness

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {t : Type*}
  [DecidableEq t] [Fintype t] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (t ⊕ t))]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix (t ⊕ t) (t ⊕ t) ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- **The functional of the bilinear `(𝒟_A ψ)_a ψ̄_a` is the partition function**, against every
bosonic weight `g`: `Z[g · (𝒟_A ψ)_a ψ̄_a] = Z[g]` (the equation of motion of `ψ̄`,
`berezin_exp_gaussianForm_sum_psi_mul`). -/
theorem chamberFunctional_smul_psi_mul_psiBar (r : ℝ)
    (a : (X × SignedPerm (Fin (n + 1))) × (t ⊕ t))
    (g : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ g c •
      ((∑ j, chamberDirac p γ w ρ M (τ * linkField c) a j •
        ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
          (toLex (j, 0)))) *
        ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
          (toLex (a, 1))))) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ g c • 1) := by
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only
  rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, berezin_exp_gaussianForm_sum_psi_mul,
    CliffordAlgebra.contractLeft_ι, Pi.basisFun_apply, LinearMap.proj_apply, Pi.single_eq_same,
    map_one]

/-- **Witness of the reality identity at a fermion bilinear**: at the Pauli doubling
`γ = diag(σ, -σ)` with the chirality `γ₅ = (0 1; 1 0)` and the bilinear `(𝒟_A ψ)_a ψ̄_a`, the
identity holds and both sides are nonzero (`Z[(𝒟_A ψ)_a ψ̄_a] = Z[1] > 0`). -/
theorem chamberFunctional_siteConj_bilinear_witness {σ : Fin (n + 1) → Matrix t t ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {r : ℝ} (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (a : (X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) :
    chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r (fun c ↦
        siteConj (fromBlocks 0 1 1 0)
          ((∑ j, chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M (τ * linkField c) a j •
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (j, 0)))) *
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (a, 1))))) =
      starRingEnd ℂ (chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r
        fun c ↦ (∑ j, chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (τ * linkField c) a j •
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (j, 0)))) *
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (a, 1)))) ∧
    starRingEnd ℂ (chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r
        fun c ↦ (∑ j, chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (τ * linkField c) a j •
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (j, 0)))) *
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (a, 1)))) ≠ 0 := by
  have hid := chamberFunctional_siteConj p (fun μ ↦ (hσ μ).fromBlocks (by simp) (hσ μ).neg)
    fromBlocks_zero_one_one_zero_mul_self
    (fun μ ↦ fromBlocks_zero_one_one_zero_mul_fromBlocks_neg_mul (σ μ)) w ρ M τ r
    (fun c ↦ (∑ j, chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
      (τ * linkField c) a j •
        ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
          (toLex (j, 0)))) *
        ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
          (toLex (a, 1))))
  refine ⟨hid, ?_⟩
  have h1 := chamberFunctional_smul_psi_mul_psiBar p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
    τ r a fun _ ↦ 1
  simp only [one_smul] at h1
  rw [h1, map_ne_zero]
  exact chamberFunctional_one_ne_zero p w ρ M τ hσ hr hσσ hw hρ

open scoped ComplexOrder in
/-- **Witness of the tilted reality identity at a fermion bilinear**: at the Pauli doubling with
`γ₅ = (0 1; 1 0)`, every real character expression `V` and every tilt `s ≥ 0`, the tilted value
of `(𝒟_A ψ)_a ψ̄_a` is `1`, and the identity holds; both sides are `1`. -/
theorem tiltedValue_siteConj_bilinear_witness {σ : Fin (n + 1) → Matrix t t ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {r : ℝ} (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F = V F) {s : ℝ}
    (hs : 0 ≤ s) (a : (X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) :
    tiltedValue p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r cV s (fun c ↦
        siteConj (fromBlocks 0 1 1 0)
          ((∑ j, chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M (τ * linkField c) a j •
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (j, 0)))) *
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (a, 1))))) =
      starRingEnd ℂ (tiltedValue p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r cV s
        fun c ↦ (∑ j, chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (τ * linkField c) a j •
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (j, 0)))) *
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (a, 1)))) ∧
    tiltedValue p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r cV s
        (fun c ↦ (∑ j, chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (τ * linkField c) a j •
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (j, 0)))) *
            ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2)
              (toLex (a, 1)))) = 1 := by
  refine ⟨tiltedValue_siteConj p (fun μ ↦ (hσ μ).fromBlocks (by simp) (hσ μ).neg)
    fromBlocks_zero_one_one_zero_mul_self
    (fun μ ↦ fromBlocks_zero_one_one_zero_mul_fromBlocks_neg_mul (σ μ)) w ρ M τ r cV hV s _, ?_⟩
  have hK : ∀ F, |V F| ≤ ‖AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV‖ := fun F ↦ by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hV]
    exact BoundedContinuousFunction.norm_coe_le_norm _ F
  rw [tiltedValue, chamberFunctional_smul_psi_mul_psiBar p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))]
  exact div_self (chamberFunctional_exp_pos p w ρ M τ hσ hr hσσ hw hρ cV hV hK hs).ne'

end Witness

end AbelianGauge
