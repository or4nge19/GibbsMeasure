/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CoarseCovarianceComplex
public import GibbsMeasure.Model.ChamberDirac.BlockedComplex
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.HolomorphicLeft

/-!
# The weakened Dirac primitives are holomorphic in the connection

NLM1 uses the local Dirac primitives `M(X, B + t Z)` (FBM1 eq:local-coarse-families,
`weakenedDiracPrimitive`) as holomorphic functions of the complex connection along the contour
of its Cauchy estimates. The connection enters through the complex link field `z`, the phases
`ψ` of the block maps `𝒬 = Q(ψ)`, `𝒬♯ = Q♯(ψ)` and the coarse phases `ψ_L` of `P_L`. Along a
curve `t ↦ (z(t), ψ(t), ψ_L(t))` with holomorphic entries on an open `U ⊆ ℂ` (for instance
`z = e^{i q (B + t Z)}`, `ψ = e^{i q τ (B + t Z)}`, `differentiable_expLinkC_affine`,
`differentiable_coe_expPhaseC_affine`), on which the right and left local operators of
`F_∞(t)` are invertible with majorants of the local pieces and defects bounded by `C` and
`q < 1` uniformly (the conclusions of `exists_perturbedPolymerKernelSym_spec` at each `t`),
every entry of every `M(X)(t)` is holomorphic on `U`
(`differentiableOn_weakenedDiracPrimitive_apply`). With the bound of
`exists_weakenedFamiliesC_spec` at each `t` this gives the Cauchy estimates on discs in `U`.

* The block maps of holomorphic unit phases are holomorphic
  (`differentiableOn_blockMeanUnits_apply` and its factors, `Model/ChamberDirac/BlockedComplex`).
* `differentiableOn_penalizedOperatorC_apply`, `differentiableOn_chartPenalizedOperatorC_apply`:
  the penalized operator and its local operators `F_y` along the curve.
* `differentiableOn_perturbedPolymerKernelLeft_apply`, `…Sym_apply`: the left and symmetrized
  polymer propagators of a holomorphic perturbation (the right one is
  `differentiableOn_perturbedPolymerKernel_apply`).
* `differentiableOn_weakenedDiracPrimitive_apply`: the Dirac primitives.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.3 (eq:local-coarse-families).
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5
  (Proposition 5.4, `M_k(X, B)`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### The weakened families along a holomorphic curve of connections -/

section Weakened

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (a b : ℝ) (c : Bool × Bool → ℂ) {U : Set ℂ}

omit [NeZero K] in
/-- **The penalized operator is holomorphic** along a holomorphic curve of nowhere vanishing link
fields and unit phases. -/
theorem differentiableOn_penalizedOperatorC_apply
    {z : ℂ → CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ l, DifferentiableOn ℂ (fun t ↦ z t l) U) (hz0 : ∀ t ∈ U, ∀ l, z t l ≠ 0)
    {ψ : ℂ → (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hψ : ∀ v, DifferentiableOn ℂ (fun t ↦ (ψ t v : ℂ)) U) {ψL : ℂ → B₁ → ℂˣ}
    (hψL : ∀ e, DifferentiableOn ℂ (fun t ↦ (ψL t e : ℂ)) U)
    (x y : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ
      (fun t ↦ penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) c x y) U := by
  have hL := fun i j ↦ differentiableOn_blockLiftUnits_apply (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hψ i j
  have hA := fun i j ↦ differentiableOn_blockAverageUnits_apply (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hψ i j
  have hM := fun i j ↦ differentiableOn_blockMeanUnits_apply (s := s) π hψL i j
  exact differentiableOn_blockedChamberDiracC_apply γ w ρ p M hz hz0 _
    (fun i j ↦ differentiableOn_mul_apply hL hA i j)
    (fun i j ↦ differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply hL hM i j) hA i j)
    c x y

omit [NeZero K] in
/-- **The local operators of the penalized operator are holomorphic** along a holomorphic curve
of nowhere vanishing link fields and unit phases. -/
theorem differentiableOn_chartPenalizedOperatorC_apply
    {z : ℂ → CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ l, DifferentiableOn ℂ (fun t ↦ z t l) U) (hz0 : ∀ t ∈ U, ∀ l, z t l ≠ 0)
    {ψ : ℂ → (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hψ : ∀ v, DifferentiableOn ℂ (fun t ↦ (ψ t v : ℂ)) U) {ψL : ℂ → B₁ → ℂˣ}
    (hψL : ∀ e, DifferentiableOn ℂ (fun t ↦ (ψL t e : ℂ)) U) (k : Fin (n + 1) → ZMod K)
    (x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ (fun t ↦
      chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t) c k x y) U := by
  have hL := fun i j ↦ differentiableOn_blockLiftUnits_apply (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hψ i j
  have hA := fun i j ↦ differentiableOn_blockAverageUnits_apply (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hψ i j
  have hM := fun i j ↦ differentiableOn_blockMeanUnits_apply (s := s) π hψL i j
  exact differentiableOn_chartBlockedChamberDiracC_apply (L := L) (ℓ₁ := ℓ₁) (sc := sc) (k := k)
    γ w ρ M hz hz0 Γ (fun i j ↦ differentiableOn_mul_apply hL hA i j)
    (fun i j ↦ differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply hL hM i j) hA i j)
    c x y

omit [Fintype κ'] [Fintype B₁] in
/-- **The left polymer propagators of a holomorphic perturbation are holomorphic**: along curves
`t ↦ F'(t)` and `t ↦ R(t)` of perturbations and auxiliary operators with holomorphic entries on
the open set `U`, invertible left local operators, and majorants of the left local pieces and
defects bounded by `C` and `q < 1` uniformly on `U`, every entry of every left polymer propagator
`S'_L(Z)(t)` is holomorphic on `U`. -/
theorem differentiableOn_perturbedPolymerKernelLeft_apply (hU : IsOpen U)
    {F' : ℂ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hF' : ∀ i j, DifferentiableOn ℂ (fun t ↦ F' t i j) U)
    {R : ℂ → (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR : ∀ k i j, DifferentiableOn ℂ (fun t ↦ R t k i j) U)
    (hloc : ∀ t ∈ U, ∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ J sc (R t) (F' t) k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω0 : ∀ i j, ω i j ≠ 0) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C q : ℝ≥0}
    (hP : ∀ t ∈ U, weightedRowNorm ω
      (∑ k, (perturbedParametrixPieceLeft L ℓ₁ J sc (R t) (F' t) k).map (‖·‖)) ≤ C)
    (hT : ∀ t ∈ U, weightedRowNorm ω
      (∑ k, (perturbedParametrixDefectLeft L ℓ₁ J sc (R t) (F' t) k).map (‖·‖)) ≤ q)
    (hq : q < 1) (Z : Finset κ') (x y : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ (fun t ↦ perturbedPolymerKernelLeft L ℓ₁ J sc (R t) (F' t) X' Z x y) U := by
  have hcst : ∀ {l m : Type _} (A : Matrix l m ℂ) i j,
      DifferentiableOn ℂ (fun _ : ℂ ↦ A i j) U := fun A i j ↦ differentiableOn_const _
  have hcst' := @hcst
  have hL : ∀ k i j, DifferentiableOn ℂ (fun t ↦
      perturbedLocalOperatorLeft L ℓ₁ J sc (R t) (F' t) k i j) U := fun k i j ↦ by
    simp only [perturbedLocalOperatorLeft, localOfRefCol, Matrix.add_apply, colRestrict_apply,
      Matrix.sub_apply]
    refine (hR k i j).add ?_
    split_ifs
    · exact (differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (hcst' _) hF' i j)
        (hcst' _) i j).sub (hR k i j)
    · exact differentiableOn_const _
  have hG : ∀ k i j, DifferentiableOn ℂ (fun t ↦ chartInverse
      (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
      (perturbedLocalOperatorLeft L ℓ₁ J sc (R t) (F' t) k) i j) U := fun k i j ↦ by
    simp only [chartInverse]
    exact differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (hcst _)
      (differentiableOn_ringInverse_apply (hL k) fun t ht ↦ hloc t ht k) i j) (hcst _) i j
  have hPd : ∀ k i j, DifferentiableOn ℂ (fun t ↦
      perturbedParametrixPieceLeft L ℓ₁ J sc (R t) (F' t) k i j) U :=
    fun k i j ↦ differentiableOn_mul_apply
      (fun i j ↦ differentiableOn_mul_apply (hcst _) (hG k) i j) (hcst _) i j
  have hTd : ∀ k i j, DifferentiableOn ℂ (fun t ↦
      perturbedParametrixDefectLeft L ℓ₁ J sc (R t) (F' t) k i j) U := by
    intro k i j
    refine differentiableOn_mul_apply
      (fun i j ↦ differentiableOn_mul_apply (hcst _) (hG k) i j) (fun i j ↦ ?_) i j
    simp only [Ring.lie_def, Matrix.sub_apply]
    exact (differentiableOn_mul_apply hF' (hcst _) i j).sub
      (differentiableOn_mul_apply (hcst _) hF' i j)
  exact differentiableOn_polymerKernelLeft_apply hU hω0 hωm _ hPd hTd hP hT hq Z x y

omit [Fintype κ'] [Fintype B₁] in
/-- **The symmetrized polymer propagators of a holomorphic perturbation are holomorphic** under
the hypotheses of `differentiableOn_perturbedPolymerKernel_apply` and
`differentiableOn_perturbedPolymerKernelLeft_apply`. -/
theorem differentiableOn_perturbedPolymerKernelSym_apply (hU : IsOpen U)
    {F' : ℂ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hF' : ∀ i j, DifferentiableOn ℂ (fun t ↦ F' t i j) U)
    {R : ℂ → (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR : ∀ k i j, DifferentiableOn ℂ (fun t ↦ R t k i j) U)
    (hloc : ∀ t ∈ U, ∀ k, IsUnit (perturbedLocalOperator L ℓ₁ J sc (R t) (F' t) k))
    (hlocL : ∀ t ∈ U, ∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ J sc (R t) (F' t) k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω0 : ∀ i j, ω i j ≠ 0) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C q : ℝ≥0}
    (hP : ∀ t ∈ U, weightedRowNorm ω
      (∑ k, (perturbedParametrixPiece L ℓ₁ J sc (R t) (F' t) k).map (‖·‖)) ≤ C)
    (hT : ∀ t ∈ U, weightedRowNorm ω
      (∑ k, (perturbedParametrixDefect L ℓ₁ J sc (R t) (F' t) k).map (‖·‖)) ≤ q)
    (hPL : ∀ t ∈ U, weightedRowNorm ω
      (∑ k, (perturbedParametrixPieceLeft L ℓ₁ J sc (R t) (F' t) k).map (‖·‖)) ≤ C)
    (hTL : ∀ t ∈ U, weightedRowNorm ω
      (∑ k, (perturbedParametrixDefectLeft L ℓ₁ J sc (R t) (F' t) k).map (‖·‖)) ≤ q)
    (hq : q < 1) (Z : Finset κ') (x y : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ (fun t ↦ perturbedPolymerKernelSym L ℓ₁ J sc (R t) (F' t) X' Z x y) U := by
  simp only [perturbedPolymerKernelSym, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact ((differentiableOn_perturbedPolymerKernel_apply L ℓ₁ _ sc hU hF' hR hloc hω0 hωm hP hT hq
    X' Z x y).add (differentiableOn_perturbedPolymerKernelLeft_apply L ℓ₁ _ sc X' hU hF' hR hlocL
      hω0 hωm hPL hTL hq Z x y)).const_mul _

omit [Fintype κ'] in
/-- **The local Dirac primitives are holomorphic in the connection** (NLM1's `M_k(X, B + t Z)`):
along a holomorphic curve of nowhere vanishing link fields `z(t)` and unit phases `ψ(t)`,
`ψ_L(t)` on the open set `U`, if the right and left local operators of
`F_∞(t) = penalizedOperatorC … (a b)` (with the auxiliary operators
`F_y(t) = chartPenalizedOperatorC … (a b)`) are invertible with majorants of the local pieces and
defects at most `C` and `q < 1` uniformly on `U` (the conclusions of
`exists_perturbedPolymerKernelSym_spec` at each `t`), every entry of every
`M(Z)(t) = a b² 𝒬(t) S_∞^{sy}(Z)(t) 𝒬♯(t)` is holomorphic on `U`. -/
theorem differentiableOn_weakenedDiracPrimitive_apply (hJw : J = 3 * (sc / (L * ℓ₁)) / 2)
    (hU : IsOpen U)
    {z : ℂ → CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ l, DifferentiableOn ℂ (fun t ↦ z t l) U) (hz0 : ∀ t ∈ U, ∀ l, z t l ≠ 0)
    {ψ : ℂ → (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hψ : ∀ v, DifferentiableOn ℂ (fun t ↦ (ψ t v : ℂ)) U) {ψL : ℂ → B₁ → ℂˣ}
    (hψL : ∀ e, DifferentiableOn ℂ (fun t ↦ (ψL t e : ℂ)) U)
    (hloc : ∀ t ∈ U, ∀ k, IsUnit (perturbedLocalOperator L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) fun _ ↦ ((a * b : ℝ) : ℂ)) k))
    (hlocL : ∀ t ∈ U, ∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) fun _ ↦ ((a * b : ℝ) : ℂ)) k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω0 : ∀ i j, ω i j ≠ 0) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C q : ℝ≥0}
    (hP : ∀ t ∈ U, weightedRowNorm ω (∑ k, (perturbedParametrixPiece L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) fun _ ↦ ((a * b : ℝ) : ℂ)) k).map
        (‖·‖)) ≤ C)
    (hT : ∀ t ∈ U, weightedRowNorm ω (∑ k, (perturbedParametrixDefect L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) fun _ ↦ ((a * b : ℝ) : ℂ)) k).map
        (‖·‖)) ≤ q)
    (hPL : ∀ t ∈ U, weightedRowNorm ω (∑ k, (perturbedParametrixPieceLeft L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) fun _ ↦ ((a * b : ℝ) : ℂ)) k).map
        (‖·‖)) ≤ C)
    (hTL : ∀ t ∈ U, weightedRowNorm ω (∑ k, (perturbedParametrixDefectLeft L ℓ₁ J sc
      (chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc Γ π (ψL t) (z t) (ψ t)
        fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π (ψL t) (z t) (ψ t) fun _ ↦ ((a * b : ℝ) : ℂ)) k).map
        (‖·‖)) ≤ q)
    (hq : q < 1) (Z : Finset κ') (x y : B₁ × s) :
    DifferentiableOn ℂ (fun t ↦ weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π (ψL t)
      a b (z t) (ψ t) Z x y) U := by
  subst hJw
  have hF := fun i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    differentiableOn_penalizedOperatorC_apply γ w ρ p β₁ M Γ π
    (fun _ ↦ ((a * b : ℝ) : ℂ)) hz hz0 hψ hψL i j
  have hR := fun (k : Fin (n + 1) → ZMod K) i j ↦
    differentiableOn_chartPenalizedOperatorC_apply γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π
    (fun _ ↦ ((a * b : ℝ) : ℂ)) hz hz0 hψ hψL k i j
  have hS := fun i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    differentiableOn_perturbedPolymerKernelSym_apply L ℓ₁ _ sc X' hU hF hR hloc hlocL hω0 hωm hP
      hT hPL hTL hq Z i j
  have hL := fun (i : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (j : B₁ × s) ↦
    differentiableOn_blockLiftUnits_apply (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hψ i j
  have hA := fun (i : B₁ × s) (j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ↦
    differentiableOn_blockAverageUnits_apply (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hψ i j
  simp only [weakenedDiracPrimitive, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply hA hS i j) hL x
    y).const_mul _

end Weakened

end AffineSignedPerm
