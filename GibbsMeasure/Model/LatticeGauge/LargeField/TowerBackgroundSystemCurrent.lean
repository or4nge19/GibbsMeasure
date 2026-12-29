/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerBackgroundSystemBare

/-!
# The identity (3.119) = (3.120) for the background system of the new-average chart

T. Bałaban, CMP 99 (1985), 389, p. 419 (PDF p. 419): "Let us now apply the second identity (3.117)
to the right-hand side of (3.119). It gives the equality" `⟨A, Δ_π A⟩ = ⟨A, ΔA⟩ − ⟨A, Δ′_π A⟩`
(3.120), where (3.119) is `⟨A, Δ_π A⟩ = ⟨A − DG′RD*A, Δ(A − DG′RD*A)⟩`. Said first: every
statement here is a REDUCTION whose premise, named first, is the second identity of (3.117),
`⟨A − Dλ, Δ(A − Dλ)⟩ = ⟨A, ΔA⟩ − ⟨i[λ(b₋), A(b)] − i[A(b), R_bλ(b₊)] − i[λ(b₋), (Dλ)(b)], J⟩`
(PDF p. 419, for every gauge function `λ`); (3.117) is not shown here.

* `BackgroundSystem.hessian_sub_currentOperator_eq_of_actionForm_sub_gradient`: on any background
  system with no vanishing bond weight, (3.117) in the operators of the system gives
  `Δ − Δ′_π = 𝖲ᵀ Δ 𝖲`, `𝖲 = 1 − D𝖵`, `𝖵 = 𝖦′𝖱Dᵀ`: the operator form of (3.119) = (3.120), by
  polarisation;
* `towerBackgroundSystem_actionForm_sub_gradient`: for the system of the new-average chart at a
  unitary background `U₀`, (3.117) for the region action of `Ω₀` at `U₀`, with `J` the first-order
  coefficient of that action ((3.11)–(3.12), PDF p. 392), is (3.117) in the operators of the
  system;
* `towerBackgroundSystem_hessian_sub_currentOperator_eq`: `Δ − Δ′_π = 𝖲ᵀ Δ 𝖲` for that system;
* `towerBackgroundSystem_hessian_sub_currentOperator_apply_gradient_eq_zero`: for that system on a
  domain sequence of separation at least `1`, where `Δ'_a` is a unit, `(Δ − Δ′_π) D χ = 0` for
  every `χ` with `Q′ χ = 0` (PDF p. 419: "The quadratic form is invariant with respect to gauge
  transformations determined by λ ∈ N(Q′)"): the hypothesis `hπ` of the gauge clause of the
  physical lift (`BackgroundSystem.meanComplement_comp_gradientTranspose_comp_physicalLift`).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

namespace BackgroundSystem

variable {n σ β τ ρ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ]
  [Fintype ρ] (S : BackgroundSystem n σ β τ ρ)

omit [Fintype ρ] in
/-- Said first: a REDUCTION; the premise `h317`, CMP 99b (3.117) (PDF p. 419) in the operators of
the system, `(A − Dλ, Δ(A − Dλ)) = (A, ΔA) − 𝔮_𝐉(A, λ)` for every bond field `A` and every
scalar field `λ`, is named first and is not shown here.

**The identity (3.119) = (3.120) in operator form**: with no bond weight zero,
`Δ − Δ′_π[𝐉] = 𝖲ᵀ Δ 𝖲` (CMP 99b PDF p. 419: (3.117) applied to the right side of (3.119)). At
`λ = 𝖵A` the premise reads `(𝖲A, Δ 𝖲A) = (A, ΔA) − (A, Δ′_π A)`; both sides are symmetric
operators, so they agree by polarisation and the nondegeneracy of the pairing. -/
theorem hessian_sub_currentOperator_eq_of_actionForm_sub_gradient
    (h317 : ∀ (A : β → tracelessSubmodule n) (χ : σ → tracelessSubmodule n),
      S.actionForm (A - S.gradient χ) (A - S.gradient χ) =
        S.actionForm A A - (S.currentBondForm A χ + S.currentSiteForm χ χ))
    (hβ : ∀ b, S.bondWeight b ≠ 0) :
    S.hessian - S.currentOperator =
      pairingTranspose S.bondWeight S.bondWeight S.gaugeComplement ∘ₗ S.hessian ∘ₗ
        S.gaugeComplement := by
  have hq : ∀ X : β → tracelessSubmodule n,
      S.actionForm (S.gaugeComplement X) (S.gaugeComplement X) =
        S.actionForm X X - (S.currentBondForm.compl₂ S.gaugeLift +
          S.currentSiteForm.compl₁₂ S.gaugeLift S.gaugeLift) X X := fun X ↦ by
    simpa only [gaugeComplement, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.compl₁₂_apply] using
      h317 X (S.gaugeLift X)
  refine LinearMap.ext fun g ↦ sub_eq_zero.1 ((nondegenerate_weightedPairing hβ).2 _ fun f ↦ ?_)
  rw [map_sub, sub_eq_zero, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
    LinearMap.comp_apply, weightedPairing_pairingTranspose hβ, hessian, currentOperator,
    weightedPairing_pairingOperator hβ, weightedPairing_pairingOperator hβ,
    weightedPairing_pairingOperator hβ]
  set Bc := S.currentBondForm.compl₂ S.gaugeLift +
    S.currentSiteForm.compl₁₂ S.gaugeLift S.gaugeLift with hBc
  have h1 := hq (f + g)
  have h2 := hq f
  have h3 := hq g
  simp only [map_add, LinearMap.add_apply] at h1
  linear_combination (-(2 : ℂ)⁻¹) * h1 + (2 : ℂ)⁻¹ * h2 + (2 : ℂ)⁻¹ * h3

end BackgroundSystem

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
variable (L N K : ℕ) [NeZero L] [NeZero N]

/-- Said first: a REDUCTION; the premise `h317`, the second identity of CMP 99b (3.117) (PDF
p. 419) for the action `S = regionActionIn L N K Ω (Ω 0) U₀` of `Ω₀` at the unitary background
`U₀`, `d²S(0)(A − Dλ, A − Dλ) = d²S(0)(A, A) − dS(0)(κ)` with
`κ(b) = i[λ(b₋), A(b)] − i[A(b), R_bλ(b₊)] − i[λ(b₋), (Dλ)(b)]`, `R_b = Ad U₀(b)`, is named first
and is not shown here; the premise `hJ` says that `J` is the first-order coefficient of `S` at `0`,
`dS(0) X = ∑_b ξ^d ½ tr (X(b) J(b))` ((3.11)–(3.12), PDF p. 392). The pairing is that of the system
(`½ tr`, weight `ξ^d`, `ξ = L^{-K}`).

**(3.117) in the operators of the system of the new-average chart**: under the two premises,
`(A − Dλ, Δ(A − Dλ)) = (A, ΔA) − 𝔮_𝐉(A, λ)` for `towerBackgroundSystem L N K Ω U₀ J`, the current
form `𝔮_𝐉` being the sum of its bond and site parts; this is the premise of
`BackgroundSystem.hessian_sub_currentOperator_eq_of_actionForm_sub_gradient`. -/
theorem towerBackgroundSystem_actionForm_sub_gradient (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ)
    (h317 : ∀ (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
      (χ : ↥(Ω 0) → tracelessSubmodule n),
      fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀))) 0
          (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ)
          (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ) =
        fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀))) 0 A A -
          fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0 (fun b ↦
            toTraceless n (Complex.I •
              (((χ (innerBondStart _ b) : Matrix n n ℂ) * A b -
                  (A b : Matrix n n ℂ) * χ (innerBondStart _ b)) -
                ((A b : Matrix n n ℂ) * tracelessConj n (U₀ b.1 : Matrix n n ℂ)
                    (χ (innerBondEnd _ b)) -
                  (tracelessConj n (U₀ b.1 : Matrix n n ℂ) (χ (innerBondEnd _ b)) :
                    Matrix n n ℂ) * A b) -
                ((χ (innerBondStart _ b) : Matrix n n ℂ) *
                    regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
                      (Unitary.toUnits ∘ U₀) χ b -
                  (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
                      (Unitary.toUnits ∘ U₀) χ b : Matrix n n ℂ) *
                    χ (innerBondStart _ b))))))
    (hJ : ∀ X : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n,
      fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0 X =
        ∑ b, ((levelSpacing L K ^ Fintype.card ι : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * ((X b : Matrix n n ℂ) * J b.1).trace))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (χ : ↥(Ω 0) → tracelessSubmodule n) :
    (towerBackgroundSystem L N K Ω U₀ J).actionForm
        (A - (towerBackgroundSystem L N K Ω U₀ J).gradient χ)
        (A - (towerBackgroundSystem L N K Ω U₀ J).gradient χ) =
      (towerBackgroundSystem L N K Ω U₀ J).actionForm A A -
        ((towerBackgroundSystem L N K Ω U₀ J).currentBondForm A χ +
          (towerBackgroundSystem L N K Ω U₀ J).currentSiteForm χ χ) := by
  have htr : ∀ X Y : Matrix n n ℂ, (X * Y - Y * X).trace = 0 := fun X Y ↦ by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  change fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀))) 0
      (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ)
      (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ) =
    fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀))) 0 A A -
      (currentBondPairing (Pi.single · 1) (Ω 0) (levelSpacing L K ^ Fintype.card ι)
          (Unitary.toUnits ∘ U₀) J A χ +
        currentSitePairing (Pi.single · 1) (Ω 0) (levelSpacing L K ^ Fintype.card ι)
          (levelSpacing L K) (Unitary.toUnits ∘ U₀) J χ χ)
  rw [h317, hJ]
  congr 1
  simp only [currentBondPairing, currentSitePairing, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.BilinForm.flip_apply,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.proj_apply, commutatorPairing_apply,
    smul_eq_mul, Function.comp_apply, Unitary.val_toUnits_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero (by
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sub, htr, htr, htr, sub_self, sub_zero,
      smul_zero])]
  simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  ring

/-- Said first: a REDUCTION; the premise `h317`, the second identity of CMP 99b (3.117) (PDF
p. 419) for the action of `Ω₀` at `U₀` (as in `towerBackgroundSystem_actionForm_sub_gradient`), is
named first and is not shown here; `hJ` says that `J` is the first-order coefficient of that
action at `0` ((3.11)–(3.12), PDF p. 392).

**The identity (3.119) = (3.120) for the system of the new-average chart at the current of its
background**: `Δ − Δ′_π[𝐉] = 𝖲ᵀ Δ 𝖲` for `towerBackgroundSystem L N K Ω U₀ J` (CMP 99b PDF
p. 419), the hypothesis `hS` of
`BackgroundSystem.hessian_sub_currentOperator_apply_gradient_eq_zero` for this system. -/
theorem towerBackgroundSystem_hessian_sub_currentOperator_eq (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ)
    (h317 : ∀ (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
      (χ : ↥(Ω 0) → tracelessSubmodule n),
      fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀))) 0
          (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ)
          (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ) =
        fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀))) 0 A A -
          fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0 (fun b ↦
            toTraceless n (Complex.I •
              (((χ (innerBondStart _ b) : Matrix n n ℂ) * A b -
                  (A b : Matrix n n ℂ) * χ (innerBondStart _ b)) -
                ((A b : Matrix n n ℂ) * tracelessConj n (U₀ b.1 : Matrix n n ℂ)
                    (χ (innerBondEnd _ b)) -
                  (tracelessConj n (U₀ b.1 : Matrix n n ℂ) (χ (innerBondEnd _ b)) :
                    Matrix n n ℂ) * A b) -
                ((χ (innerBondStart _ b) : Matrix n n ℂ) *
                    regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
                      (Unitary.toUnits ∘ U₀) χ b -
                  (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
                      (Unitary.toUnits ∘ U₀) χ b : Matrix n n ℂ) *
                    χ (innerBondStart _ b))))))
    (hJ : ∀ X : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n,
      fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0 X =
        ∑ b, ((levelSpacing L K ^ Fintype.card ι : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * ((X b : Matrix n n ℂ) * J b.1).trace)) :
    (towerBackgroundSystem L N K Ω U₀ J).hessian -
        (towerBackgroundSystem L N K Ω U₀ J).currentOperator =
      pairingTranspose (towerBackgroundSystem L N K Ω U₀ J).bondWeight
          (towerBackgroundSystem L N K Ω U₀ J).bondWeight
          (towerBackgroundSystem L N K Ω U₀ J).gaugeComplement ∘ₗ
        (towerBackgroundSystem L N K Ω U₀ J).hessian ∘ₗ
          (towerBackgroundSystem L N K Ω U₀ J).gaugeComplement :=
  (towerBackgroundSystem L N K Ω U₀ J).hessian_sub_currentOperator_eq_of_actionForm_sub_gradient
    (towerBackgroundSystem_actionForm_sub_gradient L N K Ω U₀ J h317 hJ)
    (towerBackgroundSystem_weights_ne_zero Ω U₀ J).2.1

/-- Said first: a REDUCTION; the premise `h317`, the second identity of CMP 99b (3.117) (PDF
p. 419) for the action of `Ω₀` at `U₀` (as in `towerBackgroundSystem_actionForm_sub_gradient`), is
named first and is not shown here; `hJ` says that `J` is the first-order coefficient of that
action at `0` ((3.11)–(3.12), PDF p. 392); `Δ'_a` is asked to be a unit, and the separation of
the domain sequence to be at least `1`.

**The gauge invariance of `Δ − Δ′_π` under `λ ∈ N(Q′)` for the system of the new-average chart**
(CMP 99b PDF p. 419: "The quadratic form is invariant with respect to gauge transformations
determined by λ ∈ N(Q′)", read through (3.120)): `(Δ − Δ′_π[𝐉]) D χ = 0` for every `χ` with
`Q′ χ = 0`; the hypothesis `hπ` of the gauge clause
`BackgroundSystem.meanComplement_comp_gradientTranspose_comp_physicalLift` for this system, from
`towerBackgroundSystem_hessian_sub_currentOperator_eq` and `Dᵀ D = Δ°` on `N(Q′)`
(`towerBackgroundSystem_gradientTranspose_gradient_eq_laplacian`). -/
theorem towerBackgroundSystem_hessian_sub_currentOperator_apply_gradient_eq_zero
    (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ)
    (h317 : ∀ (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
      (χ : ↥(Ω 0) → tracelessSubmodule n),
      fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀))) 0
          (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ)
          (A - regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ) =
        fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀))) 0 A A -
          fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0 (fun b ↦
            toTraceless n (Complex.I •
              (((χ (innerBondStart _ b) : Matrix n n ℂ) * A b -
                  (A b : Matrix n n ℂ) * χ (innerBondStart _ b)) -
                ((A b : Matrix n n ℂ) * tracelessConj n (U₀ b.1 : Matrix n n ℂ)
                    (χ (innerBondEnd _ b)) -
                  (tracelessConj n (U₀ b.1 : Matrix n n ℂ) (χ (innerBondEnd _ b)) :
                    Matrix n n ℂ) * A b) -
                ((χ (innerBondStart _ b) : Matrix n n ℂ) *
                    regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
                      (Unitary.toUnits ∘ U₀) χ b -
                  (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K)
                      (Unitary.toUnits ∘ U₀) χ b : Matrix n n ℂ) *
                    χ (innerBondStart _ b))))))
    (hJ : ∀ X : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n,
      fderiv ℂ (regionActionIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀)) 0 X =
        ∑ b, ((levelSpacing L K ^ Fintype.card ι : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * ((X b : Matrix n n ℂ) * J b.1).trace))
    {M : ℕ} {ϱ : ℝ} (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 1 ≤ ϱ)
    (hΔ : IsUnit (towerBackgroundSystem L N K Ω U₀ J).scalarOperator) :
    ∀ χ, (towerBackgroundSystem L N K Ω U₀ J).scalarMean χ = 0 →
      ((towerBackgroundSystem L N K Ω U₀ J).hessian -
          (towerBackgroundSystem L N K Ω U₀ J).currentOperator)
        ((towerBackgroundSystem L N K Ω U₀ J).gradient χ) = 0 := fun _ hχ ↦
  (towerBackgroundSystem L N K Ω U₀ J).hessian_sub_currentOperator_apply_gradient_eq_zero
    (towerBackgroundSystem_hessian_sub_currentOperator_eq L N K Ω U₀ J h317 hJ) hΔ
    (fun _ h ↦ towerBackgroundSystem_gradientTranspose_gradient_eq_laplacian hΩ hϱ U₀ J h) hχ

end LatticeGauge.LargeField
