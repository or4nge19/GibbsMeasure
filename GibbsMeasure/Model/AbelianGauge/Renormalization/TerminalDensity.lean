/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Reconstruction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCompletion
public import Mathlib.Topology.Instances.Matrix

/-!
# The terminal density

At the terminal level `k` of the block renormalization the integrated density of a coarse field
is ([TP1] `eq:term-Y-density`, at zero external slot `𝔓_k(X, 0) = 0`)

  `Y_* = (det D_k(0))⁻¹ exp(-ε^v ℓ³ + ∑_X 𝔓_k(X, 𝒞)) ∫ DΨ exp(-⟨Ψ̄, D_k(B) Ψ⟩ + V)`,

where `V = -m_k ⟨ψ̄, ψ⟩ + ∑_X 𝓔_k(X)` is the even interaction (the substituted mass form and
activities: data of the trajectory) and `D_k(B) = b - b Q(B) H(B)` is the coarse block operator of
the background connection `B` (`coarseOperatorC`: `ChamberDirac.terminalCoarseMaps` of the chamber
Dirac operator `η⁻¹ ∑ᵢ Δᵢ + μ` at the complex link phases `z`, with the block average `Q` and its
reverse `Q♯` of the complex block phases `ψ`; `D_k(0)` is its value at the trivial connection).

* `terminalDensity`: `Y_*` with vacuum density `ε^v`, side `ℓ` and external scalar `∑_X 𝔓_k`;
* `terminalDensity_eq_mul_gaussianExpectation` ([TP1] `eq:term-terminal-Gaussian`): for any
  reference connection with `det D^tw ≠ 0` (the twist `D^tw = D_k(c_θ)`),
  `Y_* = e^{-ε^v ℓ³ + ∑ 𝔓} R^tw 𝔼_{C_θ}[e^{V_*}]` with `R^tw = det D^tw / det D_k(0)`,
  `C_θ = (D^tw)⁻¹` and `V_* = -⟨Ψ̄, (D_k(B) - D^tw) Ψ⟩ + V`;
* `terminalDensity_eq_mul_one_add` ([TP1] `eq:term-density-remainder`): `Y_* = e^{…} R^tw (1 + r_*)`
  with `r_* = (det D^tw)⁻¹ ∫ e^{-ψ̄ D^tw ψ} e^{V_*} - 1`, the normalized remainder of
  `AffineSignedPerm.exists_constant_contour_terminal_interaction_bounds`, at any weight;
* `continuousOn_coarseOperatorC`, `continuousOn_terminalDensity`,
  `continuousOn_terminalDensity_div_sub_one` ([TP1] Proposition 5.1, last assertion): joint
  continuity in the connection data wherever the fine block operator is invertible.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §3.2 (`eq:term-Y-density`) and Proposition 5.1 (`prop:term-remainder`).
-/

@[expose] public section

noncomputable section

open Matrix Finset ExteriorAlgebra

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Θ : Type*} [TopologicalSpace Θ] {S : Set Θ}

/-- The coarse terminal operator depends continuously on the fine operator and the block maps
wherever the penalized fine operator is invertible. -/
theorem continuousOn_terminalCoarseMaps {R : Θ → Matrix ι ι ℂ} {Q : Θ → Matrix κ ι ℂ}
    {Q' : Θ → Matrix ι κ ℂ} (b : ℝ) (hR : ContinuousOn R S) (hQ : ContinuousOn Q S)
    (hQ' : ContinuousOn Q' S) (hF : ∀ θ ∈ S, (terminalFineMaps (R θ) (Q θ) (Q' θ) b).det ≠ 0) :
    ContinuousOn (fun θ ↦ terminalCoarseMaps (R θ) (Q θ) (Q' θ) b) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hR hQ hQ' ⊢
  have hF' : Continuous fun θ : S ↦ terminalFineMaps (R θ) (Q θ) (Q' θ) b :=
    hR.add ((hQ'.matrix_mul hQ).const_smul (b : ℂ))
  have hinv : Continuous fun θ : S ↦ (terminalFineMaps (R θ) (Q θ) (Q' θ) b)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun θ ↦ ?_
    refine (continuousAt_matrix_inv _ ?_).comp hF'.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hF θ θ.2)
  have h : Continuous fun θ : S ↦ (b : ℂ) • (1 : Matrix κ κ ℂ) -
      ((b : ℂ) ^ 2) • (Q θ * (terminalFineMaps (R θ) (Q θ) (Q' θ) b)⁻¹ * Q' θ) :=
    continuous_const.sub (((hQ.matrix_mul hinv).matrix_mul hQ').const_smul ((b : ℂ) ^ 2))
  refine h.congr fun θ ↦ ?_
  simp only [Set.domRestrict_apply, terminalCoarseMaps_eq]

end ChamberDirac

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ)

/-- **The coarse block operator at a complex connection** `D_k(B) = b - b Q(B) H(B)`: the coarse
terminal operator `ChamberDirac.terminalCoarseMaps` of the chamber Dirac operator
`η⁻¹ ∑ᵢ Δᵢ(z) + μ` with the block average `Q` and its reverse `Q♯` of the complex phases `ψ`. -/
def coarseOperatorC (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) :
    Matrix (B × s) (B × s) ℂ :=
  ChamberDirac.terminalCoarseMaps ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1)
    (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))
    (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1)) b

/-- `D_k(B) = b - b Q(B) H(B)` with the mean-field map `H = meanFieldC`. -/
theorem coarseOperatorC_eq (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) :
    coarseOperatorC p γ w ρ β η b μ z ψ = (b : ℂ) • 1 - (b : ℂ) •
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1) * meanFieldC p γ w ρ β η b μ z ψ) := rfl

variable [LinearOrder (B × s)]

/-- **The terminal function** `Y_*` ([TP1] `eq:term-Y-density`):
`(det D_k(0))⁻¹ exp(-ε^v ℓ³ + 𝔓) ∫ e^{-⟨Ψ̄, D_k(B) Ψ⟩} e^V`, with `D_k(0)` the coarse operator of
the trivial connection, `𝔓 = ∑_X 𝔓_k(X, 𝒞)` the external scalar and `V` the even
interaction. -/
def terminalDensity (εv : ℝ) (ℓ : ℕ) (ext : ℂ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ : X → ℂˣ) (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) : ℂ :=
  berezinDensity (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1)
    (coarseOperatorC p γ w ρ β η b μ z ψ) ((-(εv * (ℓ : ℝ) ^ 3) : ℝ) + ext) V

variable {wt : (B × s) ×ₗ Fin 2 → ℝ} [Fact (∀ q, 0 < wt q)]

/-- **Gaussian completion of the terminal density** ([TP1] `eq:term-terminal-Gaussian`): for a
reference connection `(zt, ψt)` with `det D^tw ≠ 0`,
`Y_* = e^{-ε^v ℓ³ + 𝔓} (det D^tw / det D_k(0)) 𝔼_{(D^tw)⁻¹}[e^{-⟨Ψ̄, (D_k(B) - D^tw) Ψ⟩ + V}]`. -/
theorem terminalDensity_eq_mul_gaussianExpectation (εv : ℝ) (ℓ : ℕ) (ext : ℂ)
    (z zt : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ ψt : X → ℂˣ)
    (ht : (coarseOperatorC p γ w ρ β η b μ zt ψt).det ≠ 0)
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    terminalDensity p γ w ρ β η b μ εv ℓ ext z ψ V =
      Complex.exp ((-(εv * (ℓ : ℝ) ^ 3) : ℝ) + ext) *
        ((coarseOperatorC p γ w ρ β η b μ zt ψt).det /
          (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det) *
        gaussianExpectation (coarseOperatorC p γ w ρ β η b μ zt ψt)
          (WeightedEven.val _ wt (NormedSpace.exp (WeightedEven.gaussianFormEven wt
            (coarseOperatorC p γ w ρ β η b μ z ψ - coarseOperatorC p γ w ρ β η b μ zt ψt) +
              WeightedEven.reweight _ 1 wt V))) :=
  berezinDensity_eq_mul_gaussianExpectation _ _ _ ht _ V

/-- **The terminal remainder** ([TP1] `eq:term-density-remainder`): at zero external slot,
`Y_* = e^{-ε^v ℓ³} R^tw (1 + r_*)` with `R^tw = det D^tw / det D_k(0)` and
`r_* = (det D^tw)⁻¹ ∫ e^{-ψ̄ D^tw ψ} e^{V_*} - 1`, `V_* = -⟨Ψ̄, (D_k(B) - D^tw) Ψ⟩ + V`, the
normalized remainder bounded by
`AffineSignedPerm.exists_constant_contour_terminal_interaction_bounds` (at any weight `wt`). -/
theorem terminalDensity_eq_mul_one_add (εv : ℝ) (ℓ : ℕ)
    (z zt : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ ψt : X → ℂˣ)
    (ht : (coarseOperatorC p γ w ρ β η b μ zt ψt).det ≠ 0)
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    terminalDensity p γ w ρ β η b μ εv ℓ 0 z ψ V =
      Real.exp (-(εv * (ℓ : ℝ) ^ 3)) *
        ((coarseOperatorC p γ w ρ β η b μ zt ψt).det /
          (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det) *
        (1 + (berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm (coarseOperatorC p γ w ρ β η b μ zt ψt)) *
            WeightedEven.val _ wt (NormedSpace.exp (WeightedEven.gaussianFormEven wt
              (coarseOperatorC p γ w ρ β η b μ z ψ - coarseOperatorC p γ w ρ β η b μ zt ψt) +
                WeightedEven.reweight _ 1 wt V))) /
          (coarseOperatorC p γ w ρ β η b μ zt ψt).det - 1)) := by
  rw [terminalDensity_eq_mul_gaussianExpectation p γ w ρ β η b μ (wt := wt) εv ℓ 0 z zt ψ ψt ht V,
    add_sub_cancel, add_zero, Complex.ofReal_exp, gaussianExpectation]

/-! ### Continuity -/

variable {Θ : Type*} [TopologicalSpace Θ] {S : Set Θ}

omit [Fintype B] [LinearOrder (B × s)] [Fintype X] [DecidableEq B] [DecidableEq X] in
/-- The complex bond phase depends continuously on nonvanishing link phases. -/
theorem continuousOn_bondPhaseC {z : Θ → CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ l, ContinuousOn (fun θ ↦ z θ l) S) (hz0 : ∀ θ ∈ S, ∀ l, z θ l ≠ 0)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ContinuousOn (fun θ ↦ bondPhaseC p (z θ) x i) S := by
  unfold bondPhaseC
  by_cases hi : i = Fin.last (n + 1)
  · by_cases hx : x.2.left (x.2.right 0) = 1
    · simp only [hi, hx, ↓reduceIte]
      exact hz _
    · simp only [hi, hx, ↓reduceIte]
      exact (hz _).inv₀ fun θ hθ ↦ hz0 θ hθ _
  · simp only [hi, ↓reduceIte]
    exact continuousOn_const

omit [Fintype B] [LinearOrder (B × s)] [DecidableEq B] [Fintype X] [Fintype s] in
/-- The chamber Dirac operator `η⁻¹ ∑ᵢ Δᵢ(z) + μ` depends continuously on nonvanishing link
phases. -/
theorem continuousOn_chamberDiracC_sum {z : Θ → CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ l, ContinuousOn (fun θ ↦ z θ l) S) (hz0 : ∀ θ ∈ S, ∀ l, z θ l ≠ 0) :
    ContinuousOn (fun θ ↦ (η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (z θ) i + (μ : ℂ) • 1) S := by
  refine (ContinuousOn.const_smul (continuousOn_finsetSum _ fun i _ ↦ ?_) ((η : ℂ)⁻¹)).add
    continuousOn_const
  refine continuousOn_const.sub (continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun c ↦ ?_)
  simp only [Matrix.hoppingMatrix_apply]
  by_cases h : chamberNeighbor p a.1 i = c.1
  · simp only [h, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    exact (continuousOn_bondPhaseC p hz hz0 a.1 i).mul continuousOn_const
  · simp only [h, ↓reduceIte]
    exact continuousOn_const

omit [LinearOrder (B × s)] [AddCommGroup X] [DecidableEq X] [Fintype s] [Fintype B] in
/-- The block average and its reverse depend continuously on the block phases. -/
theorem continuousOn_blockAverageUnits_blockLiftUnits {ψ : Θ → X → ℂˣ}
    (hψ : ∀ x, ContinuousOn (fun θ ↦ (ψ θ x : ℂ)) S) :
    ContinuousOn (fun θ ↦ blockAverageUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ θ v.1)) S ∧
      ContinuousOn (fun θ ↦ blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ θ v.1)) S := by
  constructor
  · refine continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun c ↦ ?_
    simp only [blockAverageUnits, Matrix.of_apply]
    by_cases h : β c.1.1 = a.1 ∧ c.2 = a.2
    · simp only [h, and_self, ↓reduceIte]
      exact (hψ c.1.1).mul continuousOn_const
    · simp only [h, ↓reduceIte]
      exact continuousOn_const
  · refine continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun c ↦ ?_
    simp only [blockLiftUnits, Matrix.of_apply]
    by_cases h : β a.1.1 = c.1 ∧ a.2 = c.2
    · simp only [h, and_self, ↓reduceIte, Units.val_inv_eq_inv_val]
      exact (hψ a.1.1).inv₀ fun θ _ ↦ (ψ θ a.1.1).ne_zero
    · simp only [h, ↓reduceIte]
      exact continuousOn_const

omit [LinearOrder (B × s)] in
/-- **The coarse operator is continuous** in the connection data wherever the fine block operator
`blockedOperatorC` is invertible. -/
theorem continuousOn_coarseOperatorC {z : Θ → CubicalCell X (Fin (n + 1)) 1 → ℂ}
    {ψ : Θ → X → ℂˣ} (hz : ∀ l, ContinuousOn (fun θ ↦ z θ l) S)
    (hz0 : ∀ θ ∈ S, ∀ l, z θ l ≠ 0) (hψ : ∀ x, ContinuousOn (fun θ ↦ (ψ θ x : ℂ)) S)
    (hF : ∀ θ ∈ S, (blockedOperatorC p γ w ρ β η b μ (z θ) (ψ θ)).det ≠ 0) :
    ContinuousOn (fun θ ↦ coarseOperatorC p γ w ρ β η b μ (z θ) (ψ θ)) S := by
  obtain ⟨hQ, hQ'⟩ := continuousOn_blockAverageUnits_blockLiftUnits (s := s) (n := n) β hψ
  exact ChamberDirac.continuousOn_terminalCoarseMaps b
    (continuousOn_chamberDiracC_sum p γ w ρ η μ hz hz0) hQ hQ' hF

/-- **Joint continuity of the terminal density** in the connection data, the external scalar and
the interaction, wherever the fine block operator is invertible. -/
theorem continuousOn_terminalDensity (εv : ℝ) (ℓ : ℕ) {ext : Θ → ℂ}
    {z : Θ → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : Θ → X → ℂˣ}
    {V : Θ → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hext : ContinuousOn ext S) (hz : ∀ l, ContinuousOn (fun θ ↦ z θ l) S)
    (hz0 : ∀ θ ∈ S, ∀ l, z θ l ≠ 0) (hψ : ∀ x, ContinuousOn (fun θ ↦ (ψ θ x : ℂ)) S)
    (hF : ∀ θ ∈ S, (blockedOperatorC p γ w ρ β η b μ (z θ) (ψ θ)).det ≠ 0)
    (hV : ContinuousOn V S) :
    ContinuousOn (fun θ ↦ terminalDensity p γ w ρ β η b μ εv ℓ (ext θ) (z θ) (ψ θ) (V θ)) S := by
  have hD := continuousOn_coarseOperatorC p γ w ρ β η b μ hz hz0 hψ hF
  exact continuousOn_berezinDensity _
    (fun i j ↦ continuousOn_pi.1 (continuousOn_pi.1 hD i) j)
    (continuousOn_const.add hext) hV

/-- **Joint continuity of the terminal remainder** ([TP1] Proposition 5.1): where the fine block
operators of the connection and of the reference are invertible and `det D^tw ≠ 0`, the
remainder `r_* = Y_* / (e^{-ε^v ℓ³ + 𝔓} R^tw) - 1` is continuous. -/
theorem continuousOn_terminalDensity_div_sub_one (εv : ℝ) (ℓ : ℕ) {ext : Θ → ℂ}
    {z zt : Θ → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ ψt : Θ → X → ℂˣ}
    {V : Θ → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hext : ContinuousOn ext S) (hz : ∀ l, ContinuousOn (fun θ ↦ z θ l) S)
    (hz0 : ∀ θ ∈ S, ∀ l, z θ l ≠ 0) (hψ : ∀ x, ContinuousOn (fun θ ↦ (ψ θ x : ℂ)) S)
    (hF : ∀ θ ∈ S, (blockedOperatorC p γ w ρ β η b μ (z θ) (ψ θ)).det ≠ 0)
    (hzt : ∀ l, ContinuousOn (fun θ ↦ zt θ l) S) (hzt0 : ∀ θ ∈ S, ∀ l, zt θ l ≠ 0)
    (hψt : ∀ x, ContinuousOn (fun θ ↦ (ψt θ x : ℂ)) S)
    (hFt : ∀ θ ∈ S, (blockedOperatorC p γ w ρ β η b μ (zt θ) (ψt θ)).det ≠ 0)
    (ht : ∀ θ ∈ S, (coarseOperatorC p γ w ρ β η b μ (zt θ) (ψt θ)).det ≠ 0)
    (h₀ : (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det ≠ 0)
    (hV : ContinuousOn V S) :
    ContinuousOn (fun θ ↦ terminalDensity p γ w ρ β η b μ εv ℓ (ext θ) (z θ) (ψ θ) (V θ) /
      (Complex.exp ((-(εv * (ℓ : ℝ) ^ 3) : ℝ) + ext θ) *
        ((coarseOperatorC p γ w ρ β η b μ (zt θ) (ψt θ)).det /
          (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det)) - 1) S := by
  have hDt := continuousOn_coarseOperatorC p γ w ρ β η b μ hzt hzt0 hψt hFt
  have hdet : ContinuousOn (fun θ ↦ (coarseOperatorC p γ w ρ β η b μ (zt θ) (ψt θ)).det) S := by
    rw [continuousOn_iff_continuous_domRestrict] at hDt ⊢
    exact hDt.matrix_det
  refine ((continuousOn_terminalDensity p γ w ρ β η b μ εv ℓ hext hz hz0 hψ hF hV).div
    ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.add hext)).mul
      (hdet.div continuousOn_const fun _ _ ↦ h₀)) fun θ hθ ↦ ?_).sub continuousOn_const
  exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (ht θ hθ) h₀)

end AffineSignedPerm
