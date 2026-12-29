/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CoarseFamiliesComplex
public import GibbsMeasure.Model.ChamberDirac.CoarseResolvent
public import GibbsMeasure.Model.ChamberDirac.ConnectionMap
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Holomorphic

/-!
# The weakened coarse families at complex connections

FBM1 eq:local-coarse-families at a complex connection, as definitions in the weakening parameters
`t` of the parameter cubes. The connection enters through the complex link field `z` and the
complex phases `ψ` of the block maps `𝒬 = Q(ψ)`, `𝒬♯ = Q♯(ψ)`, and `ψ_L` of the coarse block mean
`P_L = P(ψ_L)`. The penalized operators are `penalizedOperatorC`
(FBM1 eq:intro-penalized-operator): `F_∞` with the constant coefficient `a b`, and `F_0` with
FBM1's coefficients `blockPenaltyCoeffs a b c 0`.

* `weakenedMeanField`: `H(t) = a b S_∞(t) 𝒬♯`, `S_∞(t)` the weakened walk expansion of `F_∞⁻¹`.
* `weakenedCovariance`: `Γ(t) = 𝓑 + a b² 𝓑 𝒬 S_0^{sy}(t) 𝒬♯ 𝓑`, `𝓑 = 𝓑_{k,0}`.
* `weakenedDiracPrimitive`: the local Dirac primitives `M(X) = a b² 𝒬 S_∞^{sy}(X) 𝒬♯`.
* `differentiable_weakenedMeanField_apply`, `differentiable_weakenedCovariance_apply`: their
  entries are polynomials in `t`, hence entire.
* `exists_weakenedFamiliesC_spec` (FBM1 Propositions 4.2 and 4.3 at complex connections): with
  the constants of `exists_coarseFamiliesC_le_blockedChamberDiracC`, for `|t_□| ≤ r`,
  - `H(t)` has rows at most `|a b| c₁ 2^(n+4) r^{K_c} C ℓ₁` (weakened-H-bound);
  - `|Γ(t)|(z, z') ≤ ((1 + c c')/b e^{ϑ R} + |a| (1 + c c')² c₀ c₁ 2^(n+4) r^{K_c} C ℓ₁
    e^{ϑ D/ℓ₁} e^{2 ϑ R}) e^{-ϑ d_Y(z, z')}` (weakened-Gamma-bound);
  - `|M(X)|(z, z') ≤ |a| b² c₀ c₁ 2^(n+4) r^{K_c} C ℓ₁ r^{-#X} e^{ϑ D/ℓ₁} e^{-ϑ d_Y(z, z')}`;
  and at `t = 1` they are the exact operators: `F_∞` is invertible, `H(1) = a b F_∞⁻¹ 𝒬♯`,
  `∑_X M(X) = a b² 𝒬 F_∞⁻¹ 𝒬♯`, and the coarse operator with the next block penalty
  `K = b + b_L P_L - ∑_X M(X)` (`D_k + b_L P_L`) is invertible with `Γ(1) = K⁻¹`. With the
  same constants the right and left local operators of `F_∞` are invertible and its parametrix
  pieces and defects have the majorants `2^(n+3) C ℓ₁`, `2^(n+3) (C_C / s + v) C ℓ₁`
  (`v = v₁ + 4 e v₂`): the per-connection inputs of `differentiableOn_weakenedDiracPrimitive_apply`.
  The same holds for `F_0` (FBM1's penalty coefficients) with its local operators: the inputs of
  `differentiableOn_weakenedCovariance_apply`. So one set of smallness constants serves both the
  bounds and the holomorphy.
* `differentiableOn_coarsePenaltyInverse_apply`: the coarse penalty inverse `𝓑` is holomorphic
  along a holomorphic curve of block means.

`Γ(1) = K⁻¹` is the coarse resolvent `coarseResolventC` at `y = 0`. The penalty and
coarse-resolvent algebra holds for idempotent, spin-commuting block means without
self-adjointness (`ChamberDirac.penaltyPiece_mul_penaltyPiece`), so complex phases are allowed.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.2 (Proposition 4.2) and §4.3
  (eq:local-coarse-families, Proposition 4.3).
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5.3
  (`H_k(s'', B)`, `Γ_k(s'', B)`, `M_k(X, B)`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix Metric ChamberDirac
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### The coarse penalty inverse along a holomorphic curve of means -/

section PenaltyInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set ℂ}

/-- **The coarse penalty inverse is holomorphic in the block mean**: along a curve `t ↦ P(t)`
whose entries are holomorphic on `U`, every entry of `𝓑(t) = ∑_x c_x⁻¹ E_x(S, 1, P(t))` is
holomorphic on `U` (the coefficients `c_x = coarsePenaltyCoeff b c y x` are constant). -/
theorem differentiableOn_coarsePenaltyInverse_apply (S : Matrix ι ι ℂ) {P : ℂ → Matrix ι ι ℂ}
    (hP : ∀ i j, DifferentiableOn ℂ (fun t ↦ P t i j) U) (b c y : ℝ) (i j : ι) :
    DifferentiableOn ℂ (fun t ↦ coarsePenaltyInverse S (P t) b c y i j) U := by
  simp only [coarsePenaltyInverse, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableOn.fun_sum fun x _ ↦ DifferentiableOn.const_mul ?_ _
  rcases x with ⟨x₁, _ | _⟩
  · simp only [penaltyPiece, Bool.false_eq_true, ↓reduceIte]
    exact Matrix.differentiableOn_mul_apply
      (A := fun _ ↦ (1 / 2 : ℂ) • (1 + (if x₁ = true then (1 : ℂ) else -1) • S))
      (B := fun t ↦ 1 - P t) (fun _ _ ↦ differentiableOn_const _) (fun i j ↦ by
        simp only [Matrix.sub_apply]
        exact (differentiableOn_const _).fun_sub (hP i j)) i j
  · simp only [penaltyPiece, ↓reduceIte]
    exact Matrix.differentiableOn_mul_apply
      (A := fun _ ↦ (1 / 2 : ℂ) • (1 + (if x₁ = true then (1 : ℂ) else -1) • S)) (B := P)
      (fun _ _ ↦ differentiableOn_const _) hP i j

end PenaltyInverse

/-! ### The weakened families -/

section Weakened

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B B₁ Bc : Type*}
  [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (β : (Fin (n + 1) → ZMod N) → B)
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ)
  (Γ : Matrix s s ℂ) {κ' : Type*} [Fintype κ'] [DecidableEq κ']
  (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **FBM1's penalized operator at a complex connection** (eq:intro-penalized-operator):
`D_z + M + ∑_{σ c} c_{σ c} E_σ Π`, the blocked chamber operator of the complex link field `z`
with the fine means `Π₁ = 𝒬♯ 𝒬` and `Π_L = 𝒬♯ P_L 𝒬` of the complex phases `ψ`, `ψ_L` and the
penalty coefficients `cf`. -/
def penalizedOperatorC (cf : Bool × Bool → ℂ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ)
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
      blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
      blockMeanUnits (s := s) π ψL *
      blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
    cf

/-- **The local operators of the penalized operator** (FBM1 §3.3, `F_y(A^W)`): at the corner
`k`, the local operator `chartBlockedChamberDiracC` on the auxiliary torus of the complex link
field `z`, the means `Π₁ = 𝒬♯ 𝒬`, `Π_L = 𝒬♯ P_L 𝒬` and the coefficients `cf` of
`penalizedOperatorC`. -/
def chartPenalizedOperatorC (cf : Bool × Bool → ℂ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
      blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
      blockMeanUnits (s := s) π ψL *
      blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
    cf

/-- **The weakened mean field** `H(t) = a b S_∞(t) 𝒬♯` (FBM1 eq:local-coarse-families, NLM1's
`H_k(s'', B)`): `S_∞(t) = ∑_Z t^Z S_∞(Z)` the weakened walk expansion of `F_∞⁻¹`. -/
def weakenedMeanField (t : κ' → ℂ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ :=
  ((a * b : ℝ) : ℂ) • (weakenedSum (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
            ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ)) X') t *
    blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)

/-- **The weakened coarse covariance** `Γ(t) = 𝓑 + a b² 𝓑 𝒬 S_0^{sy}(t) 𝒬♯ 𝓑`
(FBM1 eq:local-coarse-families, NLM1's `Γ_k(s'', B)`): `𝓑 = 𝓑_{k,0}` the coarse penalty inverse
of `P_L` with the spin involution `1 ⊗ Γ`, `S_0^{sy}(t)` the weakened symmetrized walk expansion
of `F_0⁻¹`. -/
def weakenedCovariance (t : κ' → ℂ) : Matrix (B₁ × s) (B₁ × s) ℂ :=
  coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 +
    coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
      weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
            (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0)) X') t *
      (((a * b ^ 2 : ℝ) : ℂ) •
        blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) *
      coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0

/-- **The local Dirac primitives** `M(Z) = a b² 𝒬 S_∞^{sy}(Z) 𝒬♯` (FBM1 eq:local-coarse-families,
NLM1's `M_k(X, B)`), the symmetrized polymer propagators of `F_∞⁻¹` compressed to the unit
blocks. -/
def weakenedDiracPrimitive (Z : Finset κ') : Matrix (B₁ × s) (B₁ × s) ℂ :=
  ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
    perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
            ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ)) X' Z *
    blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)

/-- The entries of `C * A t * D` are differentiable when those of `A t` are. -/
theorem differentiable_mul_mul_apply {E l m m' o : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype m] [Fintype m'] {A : E → Matrix m m' ℂ}
    (hA : ∀ i j, Differentiable ℂ fun t ↦ A t i j)
    (C : Matrix l m ℂ) (D : Matrix m' o ℂ) (i : l) (j : o) :
    Differentiable ℂ fun t ↦ (C * A t * D) i j := by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum (A := fun k t ↦ (∑ k', C i k' * A t k' k) * D k j)
    fun k _ ↦ (Differentiable.fun_sum (A := fun k' t ↦ C i k' * A t k' k)
      fun k' _ ↦ (hA k' k).const_mul (C i k')).mul_const (D k j)

/-- **The weakened mean field is entire in the weakening parameters.** -/
theorem differentiable_weakenedMeanField_apply (x : ((Fin (n + 1) → ZMod N) ×
    SignedPerm (Fin (n + 1))) × s) (e : B₁ × s) :
    Differentiable ℂ fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t
      x e := by
  have h := differentiable_mul_mul_apply (fun i j ↦ differentiable_weakenedSum_apply
    (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
            ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ)) X') i j) 1
    (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) x e
  simp only [Matrix.one_mul] at h
  simpa only [weakenedMeanField, Matrix.smul_apply, smul_eq_mul] using h.const_mul _

/-- **The weakened coarse covariance is entire in the weakening parameters.** -/
theorem differentiable_weakenedCovariance_apply (y y' : B₁ × s) :
    Differentiable ℂ fun t ↦ weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z
      ψ t y y' := by
  have h := differentiable_mul_mul_apply (fun i j ↦ differentiable_weakenedSum_apply
    (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
            (blockPenaltyCoeffs a b c 0))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0)) X') i j)
    (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
    ((((a * b ^ 2 : ℝ) : ℂ) •
        blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) *
      coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0) y y'
  simp only [Matrix.mul_assoc] at h
  simp only [weakenedCovariance, Matrix.add_apply, Matrix.mul_assoc]
  exact (differentiable_const _).add h

end Weakened

/-! ### The local operators of the penalized operator are its folded charts -/

section Fold

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N : ℕ} [NeZero N] {B₁ Bc : Type*}
  [DecidableEq B₁] [DecidableEq Bc]

/-- **The fine mean `Π₁ = 𝒬♯ 𝒬` joins spinors over one unit block.** -/
theorem eq_of_blockLiftUnits_mul_blockAverageUnits_ne_zero (β₁ : (Fin (n + 1) → ZMod N) → B₁)
    [Fintype B₁] (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
      blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ :
        Matrix _ _ ℂ) a b ≠ 0) :
    β₁ a.1.1 = β₁ b.1.1 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul he
  have h2 := right_ne_zero_of_mul he
  rw [blockLiftUnits_apply] at h1
  rw [blockAverageUnits_apply] at h2
  exact (ite_ne_right_iff.1 h1).1.1.trans (ite_ne_right_iff.1 h2).1.1.symm

/-- **The fine mean `Π_L = 𝒬♯ P_L 𝒬` joins spinors over unit blocks of one label `π`.** -/
theorem eq_of_blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits_ne_zero
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) [Fintype B₁] (π : B₁ → Bc) (ψL : B₁ → ℂˣ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
      blockMeanUnits (s := s) π ψL *
      blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ :
        Matrix _ _ ℂ) a b ≠ 0) :
    π (β₁ a.1.1) = π (β₁ b.1.1) := by
  rw [Matrix.mul_apply] at h
  obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero h
  have hQ := right_ne_zero_of_mul he
  rw [blockAverageUnits_apply] at hQ
  have hl := left_ne_zero_of_mul he
  rw [Matrix.mul_apply] at hl
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hl
  have h1 := left_ne_zero_of_mul hd
  have h2 := right_ne_zero_of_mul hd
  rw [blockLiftUnits_apply] at h1
  rw [blockMeanUnits_apply] at h2
  have had : β₁ a.1.1 = d.1 := (ite_ne_right_iff.1 h1).1.1
  have hbe : β₁ b.1.1 = e.1 := (ite_ne_right_iff.1 hQ).1.1
  rw [had, hbe]
  exact (ite_ne_right_iff.1 h2).1.1

/-- **FBM1 §3.3 for the penalized operator: its local operators are its folded charts.** At a
complex link field `z` and complex phases `ψ`, `ψ_L`, if the labels `π` of the unit blocks do not
join two blocks of side `L ℓ₁`, the local operator of `F_y(A) = penalizedOperatorC` at a corner is
`F_y(A^W) = chartPenalizedOperatorC`; hence the local inverses `res (perturbedLocalOperator)⁻¹ ext`
of the weakened families are literally `S_□(A) = res F_y(A^W)⁻¹ ext`
(`perturbedLocalOperator_chartBlockedChamberDiracC`). -/
theorem perturbedLocalOperator_chartPenalizedOperatorC (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {K : ℕ} [NeZero K] [Fintype B₁] {B : Type*}
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {β : (Fin (n + 1) → ZMod N) → B} (L ℓ₁ : ℕ)
    [NeZero L] [NeZero ℓ₁] (hβ : IsTorusBlocks (L * ℓ₁) β) (β₁ : (Fin (n + 1) → ZMod N) → B₁)
    (π : B₁ → Bc) (hπ : ∀ x x', π (β₁ x) = π (β₁ x') → β x = β x') (M : ℝ) {J sc : ℕ}
    (hNK : sc * K = N) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hwin : 3 * sc + 3 ≤ 4 * (L * ℓ₁ * J)) (Γ : Matrix s s ℂ) (ψL : B₁ → ℂˣ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k : Fin (n + 1) → ZMod K) :
    perturbedLocalOperator L ℓ₁ J sc (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf)
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf) k =
      chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf k := by
  obtain rfl : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  exact perturbedLocalOperator_chartBlockedChamberDiracC γ w ρ hβ M hNK hE hwin z Γ
    (fun a b h ↦ hπ _ _ (congrArg π (eq_of_blockLiftUnits_mul_blockAverageUnits_ne_zero β₁ ψ h)))
    (fun a b h ↦ hπ _ _ (eq_of_blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits_ne_zero
      β₁ π ψL ψ h)) cf

omit [NeZero N] [DecidableEq B₁] in
/-- The labels of the unit blocks by their `L ℓ₁`-block satisfy the hypothesis `hπ` of
`perturbedLocalOperator_chartPenalizedOperatorC` (witness). -/
theorem eq_of_label_eq_of_comp_eq {B : Type*} {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} {π : B₁ → B} (h : ∀ x, π (β₁ x) = β x)
    (x x' : Fin (n + 1) → ZMod N) (hx : π (β₁ x) = π (β₁ x')) : β x = β x' := by
  rw [← h, ← h, hx]

/-- **FBM1 (local-left-identity) at complex data: the left local operator of `F_y(A)` at a corner
is `F_y(A^W)`**, so the left local inverse is literally `S_□(A) = res F_y(A^W)⁻¹ ext` as well:
every column of `F_y(A)` installed over the cutoff `h_k` is the column of `F_y(A^W)`
(`chartBlockedChamberDiracC_col_eq`, `Matrix.localOfRefCol_eq_self`). The means are any matrices
joining no two blocks of side `L ℓ₁`; the right form is
`perturbedLocalOperator_chartBlockedChamberDiracC`. -/
theorem perturbedLocalOperatorLeft_chartBlockedChamberDiracC (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {K L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]
    {B : Type*} {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks (L * ℓ₁) β) (M : ℝ)
    (hNK : sc * K = N) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hP₁ : ∀ a b, P₁ a b ≠ 0 → β a.1.1 = β b.1.1) (hP_L : ∀ a b, P_L a b ≠ 0 → β a.1.1 = β b.1.1)
    (c : Bool × Bool → ℂ) (k : Fin (n + 1) → ZMod K) :
    perturbedLocalOperatorLeft L ℓ₁ J sc
        (fun k' ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k' z Γ P₁ P_L c)
        (blockedChamberDiracC γ w ρ (ZMod.torusCast N) M z (1 ⊗ₖ Γ) P₁ P_L c) k =
      chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c :=
  localOfRefCol_eq_self fun _ hy x ↦
    chartBlockedChamberDiracC_col_eq γ w ρ hβ M hNK hE hwin z Γ hP₁ hP_L c hy x

/-- **FBM1 (local-left-identity) for the penalized operator: its left local operators are its
folded charts** (the left form of `perturbedLocalOperator_chartPenalizedOperatorC`), under the
same hypothesis `hπ` (witness `eq_of_label_eq_of_comp_eq`). -/
theorem perturbedLocalOperatorLeft_chartPenalizedOperatorC (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {K : ℕ} [NeZero K] [Fintype B₁] {B : Type*}
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {β : (Fin (n + 1) → ZMod N) → B} (L ℓ₁ : ℕ)
    [NeZero L] [NeZero ℓ₁] (hβ : IsTorusBlocks (L * ℓ₁) β) (β₁ : (Fin (n + 1) → ZMod N) → B₁)
    (π : B₁ → Bc) (hπ : ∀ x x', π (β₁ x) = π (β₁ x') → β x = β x') (M : ℝ) {J sc : ℕ}
    (hNK : sc * K = N) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J)) (Γ : Matrix s s ℂ)
    (ψL : B₁ → ℂˣ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k : Fin (n + 1) → ZMod K) :
    perturbedLocalOperatorLeft L ℓ₁ J sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf)
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf) k =
      chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf k := by
  obtain rfl : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  exact perturbedLocalOperatorLeft_chartBlockedChamberDiracC γ w ρ hβ M hNK hE hwin z Γ
    (fun a b h ↦ hπ _ _ (congrArg π (eq_of_blockLiftUnits_mul_blockAverageUnits_ne_zero β₁ ψ h)))
    (fun a b h ↦ hπ _ _ (eq_of_blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits_ne_zero
      β₁ π ψL ψ h)) cf k

end Fold

/-! ### FBM1 Propositions 4.2 and 4.3 at complex connections -/

section General

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Propositions 4.2 and 4.3 at a complex connection from local data** (constant-explicit
form of `exists_weakenedFamiliesC_spec`): its conclusions hold at any constants `(ϑ, C, C_C)` at
which, for both coefficient families (FBM1's penalty coefficients and the constant `a b'`), the
pure-gauge local operators are invertible with `‖F_k⁻¹‖ ≤ 2 C ℓ₁` and `‖⁅h_k, F⁆‖ ≤ C_C / s`. -/
theorem weakenedFamiliesC_spec_of_local (L : ℕ) [NeZero L] {ϑ C CC : ℝ} (hϑ : 0 < ϑ)
    (hC : 0 ≤ C) (hCC : 0 ≤ CC) {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁]
    [DecidableEq Bc] {N : ℕ} [NeZero N] {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {ℓ₁ : ℕ} [NeZero ℓ₁]
    {β : (Fin (n + 1) → ZMod N) → B} (hβt : IsTorusBlocks (L * ℓ₁) β)
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁t : IsTorusBlocks ℓ₁ β₁) (Γ : Matrix s s ℂ)
    (hΓΓ : Γ * Γ = 1) (a : ℝ) {b' c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c') (m : ℝ) {sc K : ℕ}
    [NeZero K] (hNK : sc * K = N) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ N) (hsc : 4 * (L * ℓ₁) < sc)
    {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') {Kc : ℕ} (hX' : ∀ k, #(X' k) ≤ Kc) {r : ℝ}
    (hr : 1 ≤ r) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (hlocy : ∀ k : Fin (n + 1) → ZMod K, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL
              (blockPenaltyCoeffs a b' c' 0)) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
              SignedPerm (Fin (n + 1))) ×
            s ↦ torusDist x.1.1 x'.1.1))
          (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
              (3 * (sc / (L * ℓ₁)) / 2) sc k u
            Γ φ₁' φL (blockPenaltyCoeffs a b' c' 0))) : ℝ) ≤ 2 * (C * ℓ₁))
    (hcommy : ∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) (blockPenaltyCoeffs a
                b' c' 0)⁆ : ℝ) ≤
          CC / sc)
    (hloci : ∀ k : Fin (n + 1) → ZMod K, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL
              (fun _ ↦ ((a * b' : ℝ) : ℂ))) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
              SignedPerm (Fin (n + 1))) ×
            s ↦ torusDist x.1.1 x'.1.1))
          (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
              (3 * (sc / (L * ℓ₁)) / 2) sc k u
            Γ φ₁' φL (fun _ ↦ ((a * b' : ℝ) : ℂ)))) : ℝ) ≤ 2 * (C * ℓ₁))
    (hcommi : ∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) (fun _ ↦ ((a * b' :
                ℝ) : ℂ))⁆ : ℝ) ≤
          CC / sc) :
      ∀ (π : B₁ → Bc) (ψL : B₁ → ℂˣ),
      let P := blockMeanUnits (s := s) π ψL
      ∀ (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (e ε₁ h v₁ v₂ : ℝ),
      0 ≤ ε₁ → 0 ≤ h → (∀ l, ‖z l - u l‖ ≤ ε₁ ∧ ‖(z l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → ‖((a * b' : ℝ) : ℂ)‖ ≤ e →
      (∀ a x e', penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            ψ * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) a x e' ≠ 0 →
        ZMod.torusSupDist x.1.1 e'.1.1 ≤ L * ℓ₁) →
      2 * (v₁ + 4 * e * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ →
      0 ≤ c₁ → (∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) → (∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ (cL₀ cL₁ : ℝ), 0 ≤ cL₀ → 0 ≤ cL₁ →
      (∀ z, ‖(ψL z : ℂ)‖ ≤ cL₀) → (∀ z, ‖(((ψL z)⁻¹ : ℂˣ) : ℂ)‖ ≤ cL₁) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      let H := weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a
        b' z ψ
      let G := weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a
        b' c' z ψ
      let Mk := weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
        ψL a b' z ψ
      let F := penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        fun _ ↦ ((a * b' : ℝ) : ℂ)
      let Rk := chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
          (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL
        z ψ fun _ ↦ ((a * b' : ℝ) : ℂ)
      let Q := blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let Q' := blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let Fy := penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        (blockPenaltyCoeffs a b' c' 0)
      let Ry := chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
          (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ (blockPenaltyCoeffs a b' c' 0)
      (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ x, ∑ e, ‖H t x e‖ ≤
        |a * b'| * (c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁)))) ∧
      (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ y y', blockMajorant Prod.fst Prod.fst (G t) y y' ≤
        ((1 + cL₀ * cL₁) / b' * Real.exp (ϑ * R) + |a| * (1 + cL₀ * cL₁) ^ 2 * (c₀ * c₁ *
          (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) *
          Real.exp (-(ϑ * dY y y'))) ∧
      (∀ Z y y', blockMajorant Prod.fst Prod.fst (Mk Z) y y' ≤
        |a| * b' ^ 2 * (c₀ * c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY y y'))) ∧
      IsUnit F ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map (‖·‖)) : ℝ)
            ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map
              (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) *
            (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map (‖·‖))
            :
              ℝ) ≤ 2 ^ (n + 3) *
            (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      H 1 = ((a * b' : ℝ) : ℂ) • (F⁻¹ * Q') ∧
      ∑ Z, Mk Z = ((a * b' ^ 2 : ℝ) : ℂ) • (Q * F⁻¹ * Q') ∧
      IsUnit ((b' : ℂ) • 1 + (c' : ℂ) • P - ∑ Z, Mk Z) ∧
      G 1 = ((b' : ℂ) • 1 + (c' : ℂ) • P - ∑ Z, Mk Z)⁻¹ ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) := by
  intro π ψL P z ψ e ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁ hV₂ hey hei hPs hvG hrq c₀ c₁ hc₀ hc₁ hψ₀ hψ₁
    dY D hd htri cL₀ cL₁ hcL₀ hcL₁ hψL₀ hψL₁ R hπ H G Mk F Rk Q Q' Fy Ry
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  have hy := coarseFamiliesC_le_blockedChamberDiracC_of_local γ w ρ L hϑ hC hCC hp hβt hβ₁t
    Γ (blockPenaltyCoeffs a b' c' 0) m hNK hK hsc
    ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
    (window_of_four_mul_lt hdvd hodd hsc) X' hX' hr u φ₁' φL
        hlocy hcommy z ψ P
        e ε₁ h v₁ v₂
    hε₁ hh hzu hhop hv₁ hV₂ hey hPs hvG hrq c₀ c₁ hc₀ hc₁ hψ₀ hψ₁ dY D hd htri π ψL cL₀ cL₁ hcL₀
    hcL₁ hψL₀ hψL₁ R hπ ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) a b' c' hb' hc'
  have hi := coarseFamiliesC_le_blockedChamberDiracC_of_local γ w ρ L hϑ hC hCC hp hβt hβ₁t
    Γ (fun _ ↦ ((a * b' : ℝ) : ℂ)) m hNK hK hsc
    ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
    (window_of_four_mul_lt hdvd hodd hsc) X' hX' hr u φ₁' φL
        hloci hcommi z ψ P
        e ε₁ h v₁ v₂
    hε₁ hh hzu hhop hv₁ hV₂ (fun _ ↦ hei) hPs hvG hrq c₀ c₁ hc₀ hc₁ hψ₀ hψ₁ dY D hd htri π ψL cL₀
    cL₁ hcL₀ hcL₁ hψL₀ hψL₁ R hπ ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) a b' c' hb' hc'
  dsimp only at hy hi
  obtain ⟨-, hΓy, -, hUy, hly, hlLy, hPy, hTy, hPLy, hTLy, hsumy, -⟩ := hy
  obtain ⟨hHi, -, hMi, hUi, hl, hlL, hP, hT, hPL, hTL, hsumi, hsumRi⟩ := hi
  have hsumi' : ∑ Z, perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2)
          sc Γ π ψL z ψ
        fun _ ↦ ((a * b' : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        fun _ ↦ ((a * b' : ℝ) : ℂ)) X' Z =
      Ring.inverse (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        fun _ ↦ ((a * b' : ℝ) : ℂ)) := hsumi
  have hsumRi' : ∑ Z, perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2)
          sc Γ π ψL z ψ
        fun _ ↦ ((a * b' : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        fun _ ↦ ((a * b' : ℝ) : ℂ)) X' Z =
      Ring.inverse (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        fun _ ↦ ((a * b' : ℝ) : ℂ)) := hsumRi
  have hsumy' : ∑ Z, perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2)
          sc Γ π ψL z ψ
        (blockPenaltyCoeffs a b' c' 0))
      (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        (blockPenaltyCoeffs a b' c' 0)) X' Z =
      Ring.inverse (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        (blockPenaltyCoeffs a b' c' 0)) := hsumy
  -- the local Dirac primitives add up to the exact compression
  have hMsum : ∑ Z, Mk Z = ((a * b' ^ 2 : ℝ) : ℂ) • (Q * F⁻¹ * Q') := by
    simp only [Mk, weakenedDiracPrimitive, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
    rw [hsumi', Matrix.nonsing_inv_eq_ringInverse]
  -- the coarse resolvent at `y = 0`
  have hS : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) * Q' =
      Q' * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) :=
    kronecker_one_mul_blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
      β₁ v.1) ψ Γ
  have hSuSu : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hΓΓ, one_kronecker_one]
  have hPP : P * P = P := blockMeanUnits_mul_self π ψL
  have hSP : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) * P = P * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) :=
    kronecker_one_mul_blockMeanUnits π ψL Γ
  have hres := coarseResolventC γ w ρ p (m + ρ / 2 * ∑ i, w i) z hb' hc' a 0 hS hSuSu hPP hSP
    ((Matrix.isUnit_iff_isUnit_det _).1 hUi) ((Matrix.isUnit_iff_isUnit_det _).1 hUy)
  dsimp only at hres
  obtain ⟨hKΓ, -, -⟩ := hres
  have hK : (b' : ℂ) • 1 + (c' : ℂ) • P - ∑ Z, Mk Z = ((b' : ℂ) • 1 + (c' : ℂ) • P +
      (((0 : ℝ) : ℂ) * Complex.I) • ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ)) -
      Q * F⁻¹ * (((a * b' ^ 2 : ℝ) : ℂ) • Q') := by
    rw [hMsum, Complex.ofReal_zero, zero_mul, zero_smul, add_zero, Matrix.mul_smul]
  have hG1 : G 1 = coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P b' c' 0 +
      coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P b' c' 0 * Q *
        (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
          (blockPenaltyCoeffs a b' c' 0))⁻¹ * (((a * b' ^ 2 : ℝ) : ℂ) • Q') *
      coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P b' c' 0 := by
    simp only [G, weakenedCovariance, weakenedSum_one]
    rw [hsumy', Matrix.nonsing_inv_eq_ringInverse]
  have hKΓ' : ((b' : ℂ) • 1 + (c' : ℂ) • P - ∑ Z, Mk Z) * G 1 = 1 := by
    rw [hK, hG1]
    exact hKΓ
  refine ⟨fun t ht x ↦ ?_, fun t ht y y' ↦ ?_, fun Z y y' ↦ ?_, hUi, hl, hlL, hP, hT, hPL, hTL,
    ?_, hMsum,
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hKΓ'),
    (Matrix.inv_eq_right_inv hKΓ').symm, hly, hlLy, hPy, hTy, hPLy, hTLy⟩
  · -- the weakened mean field
    have h1 := mul_le_mul_of_nonneg_left (hHi t ht x) (norm_nonneg (((a * b' : ℝ) : ℂ)))
    rw [Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs] at h1
    refine le_of_eq_of_le (Finset.sum_congr rfl fun e _ ↦ ?_) h1
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
    rfl
  · -- the weakened coarse covariance
    exact hΓy t ht y y'
  · -- the local Dirac primitives
    have hsm : Mk Z = (a : ℂ) • (((b' ^ 2 : ℝ) : ℂ) • (Q *
        perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F X' Z * Q')) := by
      simp only [Mk, weakenedDiracPrimitive]
      rw [smul_smul, ← Complex.ofReal_mul]
    rw [hsm]
    refine (blockMajorant_smul_le _ _ _ _ y y').trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |a| * blockMajorant Prod.fst Prod.fst (((b' ^ 2 : ℝ) : ℂ) • (Q *
          perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F X' Z * Q')) y y'
        ≤ |a| * (b' ^ 2 * (c₀ * c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY y y'))) :=
        mul_le_mul_of_nonneg_left (hMi Z y y') (abs_nonneg _)
      _ = _ := by ring
  · -- the weakened mean field at `t = 1`
    simp only [H, weakenedMeanField, weakenedSum_one]
    rw [hsumRi', Matrix.nonsing_inv_eq_ringInverse]


/-- **FBM1 Propositions 4.2 and 4.3 at a complex connection**: under the hypotheses of
`exists_coarseFamiliesC_le_blockedChamberDiracC` for both coefficient families (FBM1's penalty
coefficients `blockPenaltyCoeffs a b' c' 0` and the constant `a b'`), with the coarse block mean
`P_L = blockMeanUnits π ψL` of complex phases and the spin involution `1 ⊗ Γ`, the weakened
families obey the bounds of FBM1 Proposition 4.3 for `|t_□| ≤ r`, and at `t = 1` they are the
exact operators: `H(1) = a b' F_∞⁻¹ 𝒬♯`, `∑_X M(X) = a b'² 𝒬 F_∞⁻¹ 𝒬♯`, and
`K = b' + c' P_L - ∑_X M(X)` is invertible with `Γ(1) = K⁻¹`. With the same constants, the right
and left local operators of `F_∞` are invertible and its parametrix pieces and defects obey the
majorants of `exists_perturbedPolymerKernelSym_spec` at `v = v₁ + 4 e v₂`; the same holds for
`F_0 = penalizedOperatorC … (blockPenaltyCoeffs a b' c' 0)` with its local operators (the inputs
of `differentiableOn_weakenedCovariance_apply`). -/
theorem exists_weakenedFamiliesC_spec (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
      (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (π : B₁ → Bc) (ψL : B₁ → ℂˣ),
      let P := blockMeanUnits (s := s) π ψL
      ∀ (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (e ε₁ h v₁ v₂ : ℝ),
      0 ≤ ε₁ → 0 ≤ h → (∀ l, ‖z l - u l‖ ≤ ε₁ ∧ ‖(z l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              ψ * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → ‖((a * b' : ℝ) : ℂ)‖ ≤ e →
      (∀ a x e', penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            ψ * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) a x e' ≠ 0 →
        ZMod.torusSupDist x.1.1 e'.1.1 ≤ L * ℓ₁) →
      2 * (v₁ + 4 * e * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ →
      0 ≤ c₁ → (∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) → (∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ (cL₀ cL₁ : ℝ), 0 ≤ cL₀ → 0 ≤ cL₁ →
      (∀ z, ‖(ψL z : ℂ)‖ ≤ cL₀) → (∀ z, ‖(((ψL z)⁻¹ : ℂˣ) : ℂ)‖ ≤ cL₁) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      let H := weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a
        b' z ψ
      let G := weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a
        b' c' z ψ
      let Mk := weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
        ψL a b' z ψ
      let F := penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        fun _ ↦ ((a * b' : ℝ) : ℂ)
      let Rk := chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
          (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL
        z ψ fun _ ↦ ((a * b' : ℝ) : ℂ)
      let Q := blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let Q' := blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ
      let Fy := penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        (blockPenaltyCoeffs a b' c' 0)
      let Ry := chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
          (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ (blockPenaltyCoeffs a b' c' 0)
      (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ x, ∑ e, ‖H t x e‖ ≤
        |a * b'| * (c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁)))) ∧
      (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ y y', blockMajorant Prod.fst Prod.fst (G t) y y' ≤
        ((1 + cL₀ * cL₁) / b' * Real.exp (ϑ * R) + |a| * (1 + cL₀ * cL₁) ^ 2 * (c₀ * c₁ *
          (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) *
          Real.exp (-(ϑ * dY y y'))) ∧
      (∀ Z y y', blockMajorant Prod.fst Prod.fst (Mk Z) y y' ≤
        |a| * b' ^ 2 * (c₀ * c₁ * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY y y'))) ∧
      IsUnit F ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map (‖·‖)) : ℝ)
            ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map
              (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) *
            (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map (‖·‖))
            :
              ℝ) ≤ 2 ^ (n + 3) *
            (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      H 1 = ((a * b' : ℝ) : ℂ) • (F⁻¹ * Q') ∧
      ∑ Z, Mk Z = ((a * b' ^ 2 : ℝ) : ℂ) • (Q * F⁻¹ * Q') ∧
      IsUnit ((b' : ℂ) • 1 + (c' : ℂ) • P - ∑ Z, Mk Z) ∧
      G 1 = ((b' : ℂ) • 1 + (c' : ℂ) • P - ∑ Z, Mk Z)⁻¹ ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Ry Fy k).map
            (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) * (CC / sc + (v₁ + 4 * e * v₂)) * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, ?_⟩
  intro B B₁ Bc _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy
    hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ hδ hu
      hφ₁ hφL
    hsmall
  obtain ⟨hlocy, hcommy, -, -, -⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ
    (blockPenaltyCoeffs a b' c' 0) hdy hfy hcy m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ
      hδ hu hφ₁
    hφL hsmall
  obtain ⟨hloci, hcommi, -, -, -⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ
    (fun _ ↦ ((a * b' : ℝ) : ℂ)) (fun _ ↦ by rw [Complex.ofReal_re]; exact hdi)
    (fun _ ↦ by rw [Complex.ofReal_re]; exact hfi) (fun _ ↦ by rw [Complex.ofReal_re]; exact hci)
    m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  exact weakenedFamiliesC_spec_of_local γ w ρ L hϑ hC hCC hp hβt hβ₁t Γ hΓΓ a hb' hc' m hNK hdvd
    hodd hN3
    hsc X' hX' hr u φ₁'
        φL (fun k ↦ ⟨(hlocy k).1, (hlocy k).2.1⟩) hcommy
    (fun k ↦ ⟨(hloci k).1, (hloci k).2.1⟩) hcommi

end General

end AffineSignedPerm
