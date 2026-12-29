/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.DeterminantExpansionGauge
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveHolomorphic
public import GibbsMeasure.Model.ChamberDirac.WeakenedLocality

/-!
# The local Dirac primitives along a curve of locally gauge-trivial connections

FBM1's local Dirac primitives `M(X, A) = a b² 𝒬 S_∞^{sy}(X) 𝒬♯` (`weakenedDiracPrimitive`) are
walk expansions of `F_∞(A)` with the local operators `F_y(A)` (`chartPenalizedOperatorC`): functions
of the connection `A` alone. Their bounds come from real reference data, which enter only the
hypotheses of `exists_weakenedFamiliesC_spec`: the link field `u = e^{i q A₀}` of a real connection
`A₀`, the local gauges `g_k = e^{i q ν_k}` of the parametrix cubes and the averaging phases
`φ = e^{i q Re τ_k A₀}` (`nestedPhaseMap`). This file evaluates them at a complex connection `A`
within `θ₁` of `A₀` (link field `e^{i q A}`, phases `e^{i q τ_k A}`, coarse phases `1`), where
`A₀` is, on the links based in the `L`-blocks meeting the enlarged cube of each corner `k`, within
`θ₀` of `dν_k`
(FBM1's model domain `G̃_k`, as in `exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_of_gauge`).

* `differentiableOn_expLinkC_apply`, `differentiableOn_coe_expPhaseC_apply`,
  `differentiableOn_coe_inv_expPhaseC_apply`: the link field and the phases of a holomorphically
  moving connection are holomorphic.
* `coe_weightedRowNorm_chamberDiracC_expLinkC_sub_le`: `e^{i q A}` is within
  `e^{α} 2 |q| θ₁ h` of `e^{i q A₀}` in the chamber operator (link by link,
  `norm_expLinkC_sub_circleExp_le`: within `2 |q| θ₁`, with the inverses).
* `norm_expPhaseC_ratio_sub_le`: the phase ratios of `A` are within `4 |q| Λ θ₁` of those of
  `A₀`.
* `gaugeReference_spec`: the links of the reference data are within `|q| θ₀` and its phases within
  `|q| Λ θ₀` of the local pure gauges, with the per-cube block-constant corrections;
  `gaugeReference_distances_le` puts them at the distances `δ`, `ℓ₁ δ` of the small-field bound,
  `δ = |q| (ℓ₁ + Λ) θ₀ / ℓ₁`.
* `coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le`,
  `torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero`, `norm_expPhaseC_le_and_norm_inv_le`:
  the change `v₂` of the penalty pieces, their sup range `L ℓ₁` and the phase bounds
  `c₀ = c₁ = e^{|q| Λ θ₁}`. With the link bound `norm_expLinkC_sub_circleExp_le`, the hopping
  bound `sum_norm_bondHopping_apply_le` and `gaugeReference_spec` these are the hypotheses of
  `exists_weakenedFamiliesC_spec` at every connection within `θ₁` of `A₀`, for any rate `ϑ`.
* `exists_weakenedFamiliesC_spec_of_gauge` (one set of constants, those of
  `exists_weakenedFamiliesC_spec`): at every connection `A` within `θ₁` of `A₀` the rows of the
  weakened mean field `H(s, A)` and the block majorants of the local Dirac primitives `M(Z)(A)`
  obey FBM1's bounds; along a curve `t ↦ A t`, holomorphic on an open `U ⊆ ℂ` and within `θ₁` of
  `A₀` there, every entry of every `M(Z)(A t)` and of `H(s, A t)` is holomorphic on `U` (the
  hypotheses of `differentiableOn_weakenedDiracPrimitive_apply` and
  `differentiableOn_perturbedPolymerKernel_apply`, the local conjuncts of the spec at every
  `t ∈ U`). The barred families are the case `γ ↦ -γᵀ`, `q ↦ -q`.
* `exists_cosCubePartition_ne_zero_of_weakenedDiracPrimitive_apply_ne_zero`: the rows and
  columns of `M(Z)` lie over unit blocks meeting the cutoff of a corner `k` with `X'_k ⊆ Z`.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (the domain `G̃_k`), §3.3 (the local
  gauges), §4.3 (eq:local-coarse-families).
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5
  (`M_k(X, B + t Z)` on the contour of Proposition 5.4).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix Complex
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### Holomorphically moving connections -/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L V : Type*} (q : ℝ)
  {U : Set E} {A : E → L → ℂ}

/-- **The link field of a holomorphically moving connection is holomorphic.** -/
theorem differentiableOn_expLinkC_apply (hA : ∀ l, DifferentiableOn ℂ (fun e ↦ A e l) U)
    (l : L) : DifferentiableOn ℂ (fun e ↦ expLinkC q (A e) l) U := by
  simp only [expLinkC]
  exact ((hA l).const_mul _).cexp

/-- A linear map on the fields of finitely many links, evaluated at a point, is holomorphic along
a holomorphically moving field. -/
theorem differentiableOn_linearMap_apply [Finite L] (τ : (L → ℂ) →ₗ[ℂ] (V → ℂ))
    (hA : ∀ l, DifferentiableOn ℂ (fun e ↦ A e l) U) (v : V) :
    DifferentiableOn ℂ (fun e ↦ τ (A e) v) U := by
  cases nonempty_fintype L
  have h := ((ContinuousLinearMap.proj v).comp
    (LinearMap.toContinuousLinearMap τ)).differentiable.comp_differentiableOn
      (differentiableOn_pi.2 hA)
  simpa [Function.comp_def] using h

/-- **The phases of a holomorphically moving connection are holomorphic**, for a linear phase
map on a finite set of links. -/
theorem differentiableOn_coe_expPhaseC_apply [Finite L] (τ : (L → ℂ) →ₗ[ℂ] (V → ℂ))
    (hA : ∀ l, DifferentiableOn ℂ (fun e ↦ A e l) U) (v : V) :
    DifferentiableOn ℂ (fun e ↦ (expPhaseC q τ (A e) v : ℂ)) U := by
  simp only [coe_expPhaseC]
  exact ((differentiableOn_linearMap_apply τ hA v).const_mul _).cexp

/-- The inverse phases of a holomorphically moving connection are holomorphic. -/
theorem differentiableOn_coe_inv_expPhaseC_apply [Finite L] (τ : (L → ℂ) →ₗ[ℂ] (V → ℂ))
    (hA : ∀ l, DifferentiableOn ℂ (fun e ↦ A e l) U) (v : V) :
    DifferentiableOn ℂ (fun e ↦ (((expPhaseC q τ (A e) v)⁻¹ : ℂˣ) : ℂ)) U := by
  simp only [Units.val_inv_eq_inv_val]
  exact (differentiableOn_coe_expPhaseC_apply q τ hA v).inv fun e _ ↦
    (expPhaseC q τ (A e) v).ne_zero

end Curve

/-! ### The reference data of a nearby real connection -/

section Near

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N : ℕ} [NeZero N]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))

/-- **The chamber operator at a nearby complex connection**: if `‖A - A₀‖ ≤ θ₁` on every link
and `|q| θ₁ ≤ 1/2`, the chamber operators of `e^{i q A}` and `e^{i q A₀}` differ by at most
`e^{α} 2 |q| θ₁ |s| (|w_last| / 2) (|ρ| + 1)` in the row norm of decay `α ≥ 0`. -/
theorem coe_weightedRowNorm_chamberDiracC_expLinkC_sub_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {α : ℝ} (hα : 0 ≤ α) (M q : ℝ)
    {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ} {θ₁ : ℝ}
    (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) (hqθ : |q| * θ₁ ≤ 1 / 2) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (chamberDiracC p γ w ρ M (expLinkC q A) -
          chamberDirac p γ w ρ M (fun l ↦ Circle.exp (q * A₀ l))) : ℝ) ≤
      Real.exp α * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 *
        (|ρ| + 1)))) := by
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  rcases isEmpty_or_nonempty s with hs | hs
  · exact coe_weightedRowNorm_le (by positivity) fun a ↦ (IsEmpty.false a.2).elim
  rw [← chamberDiracC_coe]
  refine (coe_weightedRowNorm_chamberDiracC_sub_le γ w ρ _ hp hα
    (ε := 2 * |q| * θ₁) (by positivity) (fun x ↦ ?_)
    fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ).trans (le_of_eq (by ring))
  simp only [bondPhaseC, ↓reduceIte]
  split_ifs
  · exact (norm_expLinkC_sub_circleExp_le q (hA _) hqθ).1
  · exact (norm_expLinkC_sub_circleExp_le q (hA _) hqθ).2

end Near

/-! ### Phases and local gauges of a nearby real connection -/

section Phase

variable {L V : Type*} (q : ℝ)

/-- **The phase ratios of a nearby complex connection**: if the phase map is real at the real
connection `A₀` and moves by at most `Λ θ₁` from `A₀` to `A`, with `2 |q| Λ θ₁ ≤ 1`, the ratios
`ψ(v)⁻¹ ψ(v')` of the phases `ψ = e^{i q τ A}` are within `4 |q| Λ θ₁` of those of
`e^{i q Re τ A₀}`. -/
theorem norm_expPhaseC_ratio_sub_le (τ : (L → ℂ) → V → ℂ) {A : L → ℂ} {A₀ : L → ℝ}
    {Λ θ₁ : ℝ} (hre : ∀ v, (τ (fun l ↦ (A₀ l : ℂ)) v).im = 0)
    (hτD : ∀ v, ‖τ A v - τ (fun l ↦ (A₀ l : ℂ)) v‖ ≤ Λ * θ₁) (hqΛ : 2 * |q| * (Λ * θ₁) ≤ 1)
    (v v' : V) :
    ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ) * expPhaseC q τ A v' -
      (((Circle.toUnits (Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re)))⁻¹ : ℂˣ) : ℂ) *
        Circle.toUnits (Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v').re))‖ ≤
      4 * |q| * (Λ * θ₁) := by
  set τ₀ := τ (fun l ↦ (A₀ l : ℂ)) with hτ₀
  have hreal : ∀ v, τ₀ v = ((τ₀ v).re : ℂ) := fun v ↦
    Complex.ext rfl (by rw [hre v, Complex.ofReal_im])
  have hφc : ∀ v, ((Circle.exp (q * (τ₀ v).re) : Circle) : ℂ) = Complex.exp (I * q * τ₀ v) :=
    fun v ↦ by
      have e := hreal v
      calc ((Circle.exp (q * (τ₀ v).re) : Circle) : ℂ) =
          Complex.exp (((q * (τ₀ v).re : ℝ) : ℂ) * I) := Circle.coe_exp _
        _ = _ := by
          conv_rhs => rw [e]
          congr 1
          push_cast
          ring
  have e1 : (((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ) * expPhaseC q τ A v' =
      Complex.exp (I * q * (τ A v' - τ A v)) := by
    rw [Units.val_inv_eq_inv_val, coe_expPhaseC, coe_expPhaseC, ← Complex.exp_neg,
      ← Complex.exp_add]
    congr 1
    ring
  have e2 : (((Circle.toUnits (Circle.exp (q * (τ₀ v).re)))⁻¹ : ℂˣ) : ℂ) *
      Circle.toUnits (Circle.exp (q * (τ₀ v').re)) =
      Complex.exp (I * q * (τ₀ v' - τ₀ v)) := by
    rw [Units.val_inv_eq_inv_val, coe_toUnits, coe_toUnits, hφc, hφc, ← Complex.exp_neg,
      ← Complex.exp_add]
    congr 1
    ring
  rw [e1, e2]
  have hw' : (I * q * (τ₀ v' - τ₀ v)).re = 0 := by
    rw [hreal v, hreal v']
    simp
  have hd : I * q * (τ A v' - τ A v) - I * q * (τ₀ v' - τ₀ v) =
      I * q * ((τ A v' - τ₀ v') - (τ A v - τ₀ v)) := by ring
  have hn : ‖I * q * ((τ A v' - τ₀ v') - (τ A v - τ₀ v))‖ ≤ |q| * (2 * (Λ * θ₁)) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg q)
    linarith [hτD v, hτD v']
  have hn1 : |q| * (2 * (Λ * θ₁)) ≤ 1 := by linarith
  calc ‖Complex.exp (I * q * (τ A v' - τ A v)) - Complex.exp (I * q * (τ₀ v' - τ₀ v))‖
      ≤ 2 * ‖I * q * (τ A v' - τ A v) - I * q * (τ₀ v' - τ₀ v)‖ :=
        norm_exp_sub_exp_le_of_re_eq_zero hw' (by rw [hd]; exact hn.trans hn1)
    _ ≤ 2 * (|q| * (2 * (Λ * θ₁))) := by
        rw [hd]
        linarith
    _ = 4 * |q| * (Λ * θ₁) := by ring

end Phase

/-! ### The local gauges of the reference connection -/

section Reference

variable {n N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
  {B B₁ : Type*} {β : (Fin (n + 1) → ZMod N) → B} {β₁ : (Fin (n + 1) → ZMod N) → B₁}

/-- **The reference data of a locally gauge-trivial real connection** (FBM1 §3.3): if `A₀` is
within `θ₀` of `dν_k` on the links based in the `L`-blocks meeting the enlarged cube of every
corner `k`, and `τ` is a block transport of length `Λ` with centres `ctr`, then
`u = e^{i q A₀}` is within `|q| θ₀` of the pure gauge of `g_k = e^{i q ν_k}` on the enlarged
cube, and the averaging phases `φ = e^{i q Re τ A₀}` are within `|q| Λ θ₀` of `g_k` up to the
block-constant factors `g_k(ctr)⁻¹` (the per-cube hypotheses of
`exists_perturbedPolymerKernelSym_spec`, with `φ₁' = φ_L = φ`, `φ₁ = 1`, at
`δ = |q| (ℓ₁ + Λ) θ₀ / ℓ₁`: `gaugeReference_distances_le`). -/
theorem gaugeReference_spec (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') (sc : ℕ) (q : ℝ)
    (τ : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) →ₗ[ℂ]
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂ))
    (ctr : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ZMod N) {Λ : ℝ}
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin (n + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτb : ∀ (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ)
    (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → ℝ) {θ₀ : ℝ}
    (hA₀ : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) :
    (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖((Circle.exp (q * A₀ (linkEquiv (x, μ))) : Circle) : ℂ) -
        gaugeLinkField p (fun y ↦ Circle.exp (q * ν k y)) (linkEquiv (x, μ))‖ ≤
          |q| * θ₀) ∧
    (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc K (cubeNeighbours k) →
      ‖((Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re) : Circle) : ℂ) -
        ((1 : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) v *
          Circle.exp (q * ν k v.1) * c₁ (β₁ v.1) : Circle)‖ ≤ |q| * (Λ * θ₀)) ∧
    (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc K (cubeNeighbours k) →
      ‖((Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re) : Circle) : ℂ) -
        (Circle.exp (q * ν k v.1) * cL (β v.1) : Circle)‖ ≤ |q| * (Λ * θ₀)) := by
  classical
  have hphase : ∀ k v, v.1 ∈ cubeSites sc K (cubeNeighbours k) →
      ‖((Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re) : Circle) : ℂ) -
        (Circle.exp (q * ν k v.1) * (Circle.exp (q * ν k (ctr v.1)))⁻¹ : Circle)‖ ≤
          |q| * (Λ * θ₀) := by
    intro k v hv
    set D : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ := fun l ↦ A₀ l -
      (ν k ((linkEquiv.symm l).1 + p (Pi.single (linkEquiv.symm l).2 1)) -
        ν k (linkEquiv.symm l).1) with hDdef
    have hD : τ (fun l ↦ (D l : ℂ)) v =
        τ (fun l ↦ (A₀ l : ℂ)) v - ((ν k v.1 - ν k (ctr v.1) : ℝ) : ℂ) := by
      rw [← hτd (ν k) v, ← Pi.sub_apply, ← map_sub]
      refine congrArg (fun A ↦ τ A v) (funext fun l ↦ ?_)
      simp only [hDdef, Pi.sub_apply]
      push_cast
      ring
    have hDb : ‖τ (fun l ↦ (D l : ℂ)) v‖ ≤ Λ * θ₀ := hτb _ v θ₀ fun y μ hy ↦ by
      simp only [hDdef, Equiv.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs]
      exact hA₀ k y μ ⟨v.1, hy.symm, hv⟩
    have hre : (τ (fun l ↦ (D l : ℂ)) v).re =
        (τ (fun l ↦ (A₀ l : ℂ)) v).re - (ν k v.1 - ν k (ctr v.1)) := by
      rw [hD, Complex.sub_re, Complex.ofReal_re]
    have hg : Circle.exp (q * ν k v.1) * (Circle.exp (q * ν k (ctr v.1)))⁻¹ =
        Circle.exp (q * ν k v.1 - q * ν k (ctr v.1)) := by
      rw [Circle.exp_sub, div_eq_mul_inv]
    rw [hg]
    refine (norm_coe_circleExp_sub_circleExp_le _ _).trans ?_
    calc |q * (τ (fun l ↦ (A₀ l : ℂ)) v).re - (q * ν k v.1 - q * ν k (ctr v.1))|
        = |q| * |(τ (fun l ↦ (D l : ℂ)) v).re| := by
          rw [hre, ← abs_mul]
          congr 1
          ring
      _ ≤ |q| * (Λ * θ₀) := mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm _).trans hDb) (abs_nonneg q)
  refine ⟨fun k x μ hx ↦ (norm_circleExp_sub_gaugeLinkField_le p q A₀ (ν k) x μ).trans
    (mul_le_mul_of_nonneg_left (hA₀ k x μ ⟨x, rfl, hx⟩) (abs_nonneg q)), fun k ↦ ?_, fun k ↦ ?_⟩
  · refine ⟨fun e ↦ if h : ∃ x, β₁ x = e then (Circle.exp (q * ν k (ctr h.choose)))⁻¹ else 1,
      fun v hv ↦ ?_⟩
    dsimp only
    split_ifs with h
    · rw [hctr _ _ (hnest _ _ h.choose_spec), Pi.one_apply, one_mul]
      exact hphase k v hv
    · exact absurd ⟨v.1, rfl⟩ h
  · refine ⟨fun e ↦ if h : ∃ x, β x = e then (Circle.exp (q * ν k (ctr h.choose)))⁻¹ else 1,
      fun v hv ↦ ?_⟩
    dsimp only
    split_ifs with h
    · rw [hctr _ _ h.choose_spec]
      exact hphase k v hv
    · exact absurd ⟨v.1, rfl⟩ h

/-- **The distances of `gaugeReference_spec` in the small-field bound**: with
`δ = |q| (ℓ + Λ) θ₀ / ℓ`, the link distance `|q| θ₀` is at most `δ`, the phase distance
`|q| Λ θ₀` at most `ℓ δ`, and the condition `C_V δ (C ℓ) ≤ 1/2` of
`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small` reads `C_V |q| (ℓ + Λ) θ₀ C ≤ 1/2`,
uniform in the scale when `|q| θ₀ ℓ` and `|q| Λ θ₀` are. -/
theorem gaugeReference_distances_le {q Λ θ₀ ℓ : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 ≤ Λ) (hθ₀ : 0 ≤ θ₀)
    (CV C : ℝ) :
    0 ≤ |q| * ((ℓ + Λ) * θ₀) / ℓ ∧ |q| * θ₀ ≤ |q| * ((ℓ + Λ) * θ₀) / ℓ ∧
      |q| * (Λ * θ₀) ≤ ℓ * (|q| * ((ℓ + Λ) * θ₀) / ℓ) ∧
      CV * (|q| * ((ℓ + Λ) * θ₀) / ℓ) * (C * ℓ) = CV * (|q| * ((ℓ + Λ) * θ₀)) * C := by
  have hq := abs_nonneg q
  refine ⟨div_nonneg (mul_nonneg hq (mul_nonneg (by linarith) hθ₀)) hℓ.le, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hℓ]
    have e : |q| * ((ℓ + Λ) * θ₀) = |q| * θ₀ * ℓ + |q| * (Λ * θ₀) := by ring
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg hq (mul_nonneg hΛ hθ₀))
  · rw [mul_div_cancel₀ _ hℓ.ne']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hθ₀) hq
  · field_simp

end Reference

/-! ### The penalty pieces and phases at a nearby complex connection -/

section Discharge

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N : ℕ} [NeZero N]
  {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} {B B₁ Bc : Type*} [DecidableEq B]
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] {β : (Fin (n + 1) → ZMod N) → B}
  {β₁ : (Fin (n + 1) → ZMod N) → B₁}

/-- **The penalty pieces have sup range `L ℓ₁`** at every complex phase `ψ`: the means
`𝒬♯ 𝒬 = Π₁(ψ)` and `𝒬♯ Π_π(1) 𝒬 = Π_L(ψ)` live on the `L`-blocks (the hypothesis `hPs` of
`exists_weakenedFamiliesC_spec`). -/
theorem torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {L ℓ₁ : ℕ}
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') (Γ : Matrix s s ℂ) (π : B₁ → Bc)
    (hQPQ : ∀ ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (a : Bool × Bool)
    (x e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (hne : penaltyPiece ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) a x e ≠ 0) :
    ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁ := by
  rw [blockLiftUnits_mul_blockAverageUnits, hQPQ ψ] at hne
  have hb := eq_of_penaltyPiece_blockMeanUnits_ne_zero
    (β := fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (β₁ := fun v ↦ β₁ v.1) (fun v v' h ↦ hnest _ _ h) Γ ψ ψ a hne
  exact ZMod.torusSupDist_le_iff.2 fun ν ↦ (circleDist_lt_of_block_eq hp hβ hb ν).le

/-- **The phases of a nearby complex connection are bounded**: if the phase map is real at the
real connection `A₀` and moves by at most `Λ θ₁` from `A₀` to `A`, then
`|e^{i q τ A}|, |e^{-i q τ A}| ≤ e^{|q| Λ θ₁}` (the constants `c₀`, `c₁` of
`exists_weakenedFamiliesC_spec`). -/
theorem norm_expPhaseC_le_and_norm_inv_le {L V : Type*} (q : ℝ) (τ : (L → ℂ) → V → ℂ)
    {A : L → ℂ} {A₀ : L → ℝ} {Λ θ₁ : ℝ} (hre : ∀ v, (τ (fun l ↦ (A₀ l : ℂ)) v).im = 0)
    (hτD : ∀ v, ‖τ A v - τ (fun l ↦ (A₀ l : ℂ)) v‖ ≤ Λ * θ₁) (v : V) :
    ‖(expPhaseC q τ A v : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) ∧
      ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) := by
  have him : |(τ A v).im| ≤ Λ * θ₁ := by
    have h := (Complex.abs_im_le_norm _).trans (hτD v)
    rwa [Complex.sub_im, hre v, sub_zero] at h
  have hre' : (I * q * τ A v).re = -(q * (τ A v).im) := by
    simp [Complex.mul_re]
  have hb : |q * (τ A v).im| ≤ |q| * (Λ * θ₁) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left him (abs_nonneg q)
  refine ⟨?_, ?_⟩
  · rw [coe_expPhaseC, Complex.norm_exp, hre', Real.exp_le_exp]
    linarith [neg_abs_le (q * (τ A v).im)]
  · rw [Units.val_inv_eq_inv_val, coe_expPhaseC, norm_inv, Complex.norm_exp, hre',
      ← Real.exp_neg, Real.exp_le_exp, neg_neg]
    linarith [le_abs_self (q * (τ A v).im)]

/-- **The penalty pieces at a nearby complex connection** (the distance `v₂` of
`exists_weakenedFamiliesC_spec`): for `A` within `θ₁` of a real `A₀`, a real phase map `τ` of
length `Λ ≥ 1` and `2 |q| Λ θ₁ ≤ 1`, the penalty pieces of the means at the phases `e^{i q τ A}`
(coarse mean `Π_π(1)`, `𝒬♯ Π_π(1) 𝒬 = Π_L`) are within
`(1 + |s|)/2 · 2 e^{ϑ (n + 1) L} 4 |q| Λ θ₁` of those of the means at `e^{i q Re τ A₀}`, in the
row norm of decay `ϑ / ℓ₁`. -/
theorem coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {L ℓ₁ : ℕ} [NeZero ℓ₁]
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian)
    (hΓΓ : Γ * Γ = 1) (π : B₁ → Bc)
    (hQPQ : ∀ ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    (q : ℝ) (τ : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) →ₗ[ℂ]
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂ)) {Λ θ₁ : ℝ} (hΛ : 1 ≤ Λ)
    (hτr : ∀ (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ}
    (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) (hqΛ : 2 * |q| * (Λ * θ₁) ≤ 1) {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (a : Bool × Bool) :
    (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (penaltyPiece ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (expPhaseC q τ A) * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A))
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (expPhaseC q τ A) * blockMeanUnits π 1 * blockAverageUnits
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              (expPhaseC q τ A)) a -
        penaltyPiece ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1)
            fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
          (blockMean (fun v ↦ β v.1)
            fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re)) a) : ℝ) ≤
      (1 + Fintype.card s) / 2 * (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * |q| * (Λ * θ₁)))) := by
  set ψ := expPhaseC q τ A with hψdef
  set φ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle :=
    fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re) with hφdef
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set K₀ := Real.exp (ϑ * ((n + 1) * L)) with hK₀def
  have hK₀ : 0 ≤ K₀ := (Real.exp_pos _).le
  have hKω : ∀ a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β b.1.1 → (ω a b : ℝ) ≤ K₀ := fun a b h ↦ by
    have hd := torusDist_le_of_block_eq hp hβ h
    have hℓ : (ℓ₁ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ₁
    rw [hωdef, coe_expWeight, hK₀def, Real.exp_le_exp]
    calc ϑ / ℓ₁ * torusDist a.1.1 b.1.1 ≤ ϑ / ℓ₁ * ((n + 1) * ((L * ℓ₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd hϑℓ
      _ = ϑ * ((n + 1) * L) := by
          push_cast
          field_simp
  have hδ₂ : 0 ≤ 4 * |q| * (Λ * θ₁) := by
    have : 0 ≤ Λ * θ₁ := mul_nonneg (by linarith) hθ₁
    positivity
  have hτD : ∀ v, ‖τ A v - τ (fun l ↦ (A₀ l : ℂ)) v‖ ≤ Λ * θ₁ := fun v ↦ by
    rw [← Pi.sub_apply, ← map_sub]
    exact hτb _ v θ₁ fun y μ _ ↦ hA _
  have hratio := norm_expPhaseC_ratio_sub_le q τ (A := A) (fun v ↦ hτr A₀ v) hτD hqΛ
  have hP₁ : (weightedRowNorm ω (blockMeanUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ - blockMean (fun v ↦ β₁ v.1) φ) : ℝ) ≤
        K₀ * (4 * |q| * (Λ * θ₁)) :=
    coe_weightedRowNorm_blockMeanUnits_sub_le _ (fun v ↦ Circle.toUnits (φ v)) ψ hδ₂
      (fun v v' _ ↦ hratio v v') ω hK₀ fun a b h ↦ hKω a b (hnest _ _ h)
  have hPL : (weightedRowNorm ω (blockMeanUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1)) ↦ β v.1) ψ - blockMean (fun v ↦ β v.1) φ) : ℝ) ≤
        K₀ * (4 * |q| * (Λ * θ₁)) :=
    coe_weightedRowNorm_blockMeanUnits_sub_le _ (fun v ↦ Circle.toUnits (φ v)) ψ hδ₂
      (fun v v' _ ↦ hratio v v') ω hK₀ hKω
  rw [blockLiftUnits_mul_blockAverageUnits, hQPQ ψ]
  refine (coe_weightedRowNorm_penaltyPiece_sub_le hωm (fun σ hσ ↦
    coe_weightedRowNorm_spinProjection_le hΓ hΓΓ σ hσ) hP₁ hPL a).trans (le_of_eq ?_)
  ring

end Discharge

/-! ### The support of the local Dirac primitives -/

section Support

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ)
  (Γ : Matrix s s ℂ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
  (π : B₁ → Bc) (ψL : B₁ → ℂˣ)
  (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **The support of the local Dirac primitives** (FBM1 Proposition 4.1 through the block maps):
a nonzero entry `M(Z)(y, y')` has, for each of `y` and `y'`, a site `x` of its unit block with
`h_k(x) ≠ 0` for a corner `k` with `X'_k ⊆ Z`. At `X' = cubeNeighbours` the rows and columns of
`M(X)` lie over the unit blocks inside the cubes of `X` (NLM1's count of `4 M³ |X|_M` rows). -/
theorem exists_cosCubePartition_ne_zero_of_weakenedDiracPrimitive_apply_ne_zero
    {Z : Finset κ'} {y y' : B₁ × s}
    (h : weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z y y' ≠ 0) :
    (∃ x, β₁ x = y.1 ∧ ∃ k, X' k ⊆ Z ∧ cosCubePartition sc k x ≠ 0) ∧
      ∃ x, β₁ x = y'.1 ∧ ∃ k, X' k ⊆ Z ∧ cosCubePartition sc k x ≠ 0 := by
  set F := penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ) with hFdef
  simp only [weakenedDiracPrimitive, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
  obtain ⟨e', -, he'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have hL := right_ne_zero_of_mul he'
  obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul he')
  have hQ := left_ne_zero_of_mul he
  have hS := right_ne_zero_of_mul he
  rw [blockAverageUnits_apply] at hQ
  rw [blockLiftUnits_apply] at hL
  have hy : β₁ e.1.1 = y.1 := (ite_ne_right_iff.1 hQ).1.1
  have hy' : β₁ e'.1.1 = y'.1 := (ite_ne_right_iff.1 hL).1.1
  have key : (∃ k, X' k ⊆ Z ∧ cosCubePartition sc k e.1.1 ≠ 0) ∧
      ∃ k, X' k ⊆ Z ∧ cosCubePartition sc k e'.1.1 ≠ 0 := by
    rw [perturbedPolymerKernelSym, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hS
    have hS' := right_ne_zero_of_mul hS
    by_cases hR : perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
            ((a * b : ℝ) : ℂ))
        F X' Z e e' = 0
    · rw [hR, zero_add] at hS'
      exact exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero
        (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁)
            (3 * (sc / (L * ℓ₁)) / 2) sc k)
          (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
            ((a * b : ℝ) : ℂ))
        F k)) (A := F) X' Z hS'
    · exact exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
        (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁)
            (3 * (sc / (L * ℓ₁)) / 2) sc k)
          (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
            ((a * b : ℝ) : ℂ))
        F k)) (A := F) X' Z hR
  exact ⟨⟨e.1.1, hy, key.1⟩, ⟨e'.1.1, hy', key.2⟩⟩

/-- **The polymers of the local Dirac primitives are connected** (FBM1 §4.1 through the block
maps): at the parameter cubes `X'_k = cubeNeighbours k` (`s K = N`) and an operator `F_∞` of sup
range `R`, `2 R ≤ s`, a nonzero entry of `M(Z)` has a face-connected, nonempty `Z`. -/
theorem connected_of_weakenedDiracPrimitive_apply_ne_zero (hn : sc * K = N) (hsc : 0 < sc)
    {R : ℕ} (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ))
      d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    {Z : Finset (Fin (n + 1) → ZMod K)} {y y' : B₁ × s}
    (h : weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ Z y
      y' ≠ 0) :
    ((SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Connected := by
  set F := penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ) with hFdef
  obtain ⟨⟨-, -, k, hk, -⟩, -⟩ :=
    exists_cosCubePartition_ne_zero_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ p L ℓ₁ β₁ M sc
      Γ cubeNeighbours π ψL a b z ψ h
  have hkk : k ∈ cubeNeighbours k := by
    rw [cubeNeighbours, Fintype.mem_piFinset]
    intro μ
    simp
  have hpre : ((SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Preconnected := by
    simp only [weakenedDiracPrimitive, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
    obtain ⟨e', -, he'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul he')
    have hS := right_ne_zero_of_mul he
    rw [perturbedPolymerKernelSym, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hS
    have hS' := right_ne_zero_of_mul hS
    by_cases hRk : perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
            ((a * b : ℝ) : ℂ))
        F cubeNeighbours Z e e' = 0
    · rw [hRk, zero_add] at hS'
      exact preconnected_of_polymerKernelLeft_apply_ne_zero hn hsc
        (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁)
            (3 * (sc / (L * ℓ₁)) / 2) sc k)
          (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
            ((a * b : ℝ) : ℂ))
        F k)) hA hR Z hS'
    · exact preconnected_of_polymerKernel_apply_ne_zero hn hsc
        (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁)
            (3 * (sc / (L * ℓ₁)) / 2) sc k)
          (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
            ((a * b : ℝ) : ℂ))
        F k)) hA hR Z hRk
  exact { preconnected := hpre, nonempty := ⟨⟨k, hk hkk⟩⟩ }

end Support

/-! ### The bounds of the weakened families near a locally gauge-trivial connection -/

section Bounds

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 4.3 near a locally gauge-trivial connection, and along curves**: with the
constants of `exists_weakenedFamiliesC_spec`, the coarse projection `Π_π(1)` (`𝒬♯ Π_π(1) 𝒬 = Π_L`),
FBM1's phase map `τ_k` (`nestedPhaseMap p L k lift`, odd `L`, `lift` a section of `p`, the
`L`-blocks the blocks of side `L^k`, `Λ = (n + 1) L^k`; as in
`exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_of_gauge`) and a real reference `A₀` within
`θ₀` of the local gauges
`dν_k` on the links based in the `L`-blocks meeting the enlarged cube of each corner `k`, under
`C_V |q| (ℓ₁ + Λ) θ₀ C ≤ 1/2` (links within `|q| θ₀`, phases within `|q| Λ θ₀`:
`gaugeReference_distances_le`), `2 |q| Λ θ₁ ≤ 1` and the conditions of the walk expansion for
`v = v₁ + 4 e v₂`: (1) at every complex connection `A` within
`θ₁` of `A₀` the weakened mean field has rows at most `|a b'| e^{|q| Λ θ₁} 2^(n+4) r^{K_c} C ℓ₁`
for `|t_□| ≤ r`, and the local Dirac primitives obey
`|M(Z)|(y, y') ≤ |a| b'² e^{2|q| Λ θ₁} 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} e^{ϑ D/ℓ₁} e^{-ϑ d_Y(y, y')}`.
The link distance `ε₁ = 2 |q| θ₁`, the hopping bound, `v₂`, the range of the penalty pieces and
the phase bounds of the spec are discharged by `norm_expLinkC_sub_circleExp_le`,
`sum_norm_bondHopping_apply_le`, `coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le`,
`torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero`, `norm_expPhaseC_le_and_norm_inv_le`
and `gaugeReference_spec`. (2) Along a curve `t ↦ A t`, holomorphic on an open `U` and within `θ₁`
of `A₀` there, every entry of every `M(Z)(A t)` and of `H(s, A t)` is holomorphic on `U`, from the
local units and parametrix majorants that the spec exports at every `t ∈ U`. -/
theorem exists_weakenedFamiliesC_spec_of_gauge (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
      (N : ℕ) [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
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
      ∀ π : B₁ → Bc, (∀ ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ),
      (∀ x, p (lift x) = x) →
      (∀ x x', β x = β x' → blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x')) →
      (∀ z x, blockIndex (L ^ k) z = blockIndex (L ^ k) (lift x) → β (p z) = β x) →
      ∀ (A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ)
        (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      CV * (|q| * ((ℓ₁ + (n + 1) * L ^ k) * θ₀)) * C ≤ 1 / 2 →
      2 * |q| * ((n + 1) * L ^ k * θ₁) ≤ 1 →
      ∀ e : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → |a * b'| ≤ e →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 *
          (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * |q| * ((n + 1) * L ^ k * θ₁)))))) *
        (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))) +
          4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * |q| * ((n + 1) * L ^ k * θ₁))))))) *
              (C * ℓ₁) ≤
        1 / 2 →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      (∀ A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ,
        (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
        (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ x, ∑ e', ‖weakenedMeanField γ w ρ p L ℓ₁ β₁
          (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b' (expLinkC q A)
            (expPhaseC q (nestedPhaseMap p L k lift) A) t x e'‖ ≤
            |a * b'| *
              (Real.exp (|q| * ((n + 1) * L ^ k * θ₁)) * (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁)))) ∧
        ∀ (Z : Finset κ') (y y' : B₁), blockMajorant Prod.fst Prod.fst
          (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
            (expLinkC q A) (expPhaseC q (nestedPhaseMap p L k lift) A) Z) y y' ≤
          |a| * b' ^ 2 *
            (Real.exp (|q| * ((n + 1) * L ^ k * θ₁)) * Real.exp (|q| * ((n + 1) * L ^ k * θ₁)) *
            (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) * Real.exp (ϑ / ℓ₁ * D) *
            Real.exp (-(ϑ * dY y y'))) ∧
      ∀ (U : Set ℂ), IsOpen U →
      ∀ A : ℂ → CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ,
      (∀ l, DifferentiableOn ℂ (fun t ↦ A t l) U) → (∀ t ∈ U, ∀ l, ‖A t l - A₀ l‖ ≤ θ₁) →
      (∀ (Z : Finset κ') (x y : B₁ × s),
        DifferentiableOn ℂ (fun t ↦ weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
          sc Γ X' π 1 a b' (expLinkC q (A t)) (expPhaseC q (nestedPhaseMap p L k lift) (A t)) Z x
            y) U) ∧
      ∀ (t' : κ' → ℂ) (x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (e' : B₁ × s),
        DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc
          Γ X' π 1 a b' (expLinkC q (A t)) (expPhaseC q (nestedPhaseMap p L k lift) (A t)) t' x e')
            U := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_weakenedFamiliesC_spec γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁ Bc} _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ'
      _ _ X' Kc
    hX' r hr π hQPQ q k lift hlift hβctr hβk A₀ ν θ₀ θ₁ hθ₀ hA₀ h1 h2 e hey hei hvG hrq dY D
    hd htri R hπ ↦ ?_⟩
  classical
  set τ := nestedPhaseMap p L k lift with hτdef
  set ctr : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ZMod N :=
    fun x ↦ p (blockCenter (L ^ k) (blockIndex (L ^ k) (lift x))) with hctrdef
  set Λ : ℝ := (n + 1) * L ^ k with hΛdef
  have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (by linarith [n.cast_nonneg (α := ℝ)])
    (one_le_pow₀ (by exact_mod_cast hL.pos))
  have hctr : ∀ x x', β x = β x' → ctr x = ctr x' := fun x x' h ↦
    congrArg (fun z ↦ p (blockCenter (L ^ k) z)) (hβctr x x' h)
  have hτd : ∀ (f : (Fin (n + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
      p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ) := nestedPhaseMap_gradient p L k hlift
  have hτr : ∀ (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0 := fun A v ↦ by
    rw [hτdef, nestedPhaseMap_ofReal]
    exact Complex.ofReal_im _
  have hτb : ∀ (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε := fun A v ε hA ↦
    norm_nestedPhaseMap_le_of_blockIndex p hL k lift A v fun z μ hz ↦ hA _ μ (hβk z v.1 hz)
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
  obtain ⟨hu, hφ₁, hφL⟩ := gaugeReference_spec p hnest sc q τ ctr hctr hτd hτb A₀ ν hA₀
  obtain ⟨hδ0, hδu, hδφ, hδ1⟩ := gaugeReference_distances_le (q := q)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne ℓ₁))) (by linarith : (0 : ℝ) ≤ Λ) hθ₀ CV C
  replace hu := fun k x μ hx ↦ (hu k x μ hx).trans hδu
  replace hφ₁ := fun k ↦ (hφ₁ k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace hφL := fun k ↦ (hφL k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace h1 := hδ1.trans_le h1
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hqθ : ∀ {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → |q| * θ₁ ≤ 1 / 2 := fun hA ↦ by
    have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
    have : |q| * θ₁ ≤ |q| * (Λ * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ hΛ) (abs_nonneg q)
    linarith
  have hε : ∀ {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → 0 ≤ 2 * |q| * θ₁ := fun hA ↦ by
    have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
    positivity
  have hψ : ∀ {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → ∀ v, ‖(expPhaseC q τ A v : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) ∧
        ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) := fun hA ↦
    norm_expPhaseC_le_and_norm_inv_le q τ (fun v ↦ hτr A₀ v) fun v ↦ by
      rw [← Pi.sub_apply, ← map_sub]
      exact hτb _ v θ₁ fun y μ _ ↦ hA _
  -- the family spec at every connection near `A₀`
  have key := fun (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
      (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) ↦
    hspec N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi
    hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr (fun l ↦ Circle.exp (q * A₀ l))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
    hδ0 hu hφ₁ hφL h1 π 1
    (expLinkC q A) (expPhaseC q τ A) e (2 * |q| * θ₁)
    (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) _ _ (hε hA) (by positivity)
    (fun l ↦ norm_expLinkC_sub_circleExp_le q (hA l) (hqθ hA))
    (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
    (coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ hτr hτb
      hA h2 hϑ.le)
    hey (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hei)
    (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π hQPQ _)
    hvG hrq _ _ (Real.exp_pos _).le (Real.exp_pos _).le (fun v ↦ (hψ hA v).1)
    (fun v ↦ (hψ hA v).2) dY D hd htri 1 1 zero_le_one zero_le_one (fun _ ↦ by simp)
    (fun _ ↦ by simp) R hπ
  dsimp only at key
  refine ⟨fun A hA ↦ ⟨(key A hA).1, (key A hA).2.2.1⟩, fun U hU A hAd hAU ↦ ?_⟩
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set V := Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 *
    (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
      (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * |q| * (Λ * θ₁))))) with hVdef
  have hC0 : (0 : ℝ) ≤ 2 ^ (n + 3) * (C * ℓ₁) := by positivity
  have hq0 : ∀ t ∈ U, (0 : ℝ) ≤ 2 ^ (n + 3) * (CC / sc + V) * (C * ℓ₁) := fun t ht ↦
    (NNReal.coe_nonneg _).trans (key (A t) (hAU t ht)).2.2.2.2.2.2.2.1
  rcases U.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨fun _ _ _ ↦ differentiableOn_empty, fun _ _ _ ↦ differentiableOn_empty⟩
  have hq1 : 2 ^ (n + 3) * (CC / sc + V) * (C * ℓ₁) ≤ 1 / 2 :=
    calc 2 ^ (n + 3) * (CC / sc + V) * (C * ℓ₁)
        ≤ r ^ Kc * (2 ^ (n + 3) * (CC / sc + V) * (C * ℓ₁)) :=
          le_mul_of_one_le_left (hq0 t₀ ht₀) (one_le_pow₀ hr)
      _ = 2 ^ (n + 3) * r ^ Kc * (CC / sc + V) * (C * ℓ₁) := by ring
      _ ≤ 1 / 2 := hrq
  have hz := fun l ↦ differentiableOn_expLinkC_apply q hAd l
  have hψU := fun v ↦ differentiableOn_coe_expPhaseC_apply q τ hAd v
  have hψL : ∀ e : B₁, DifferentiableOn ℂ (fun _ : ℂ ↦ (((1 : B₁ → ℂˣ) e : ℂˣ) : ℂ)) U :=
    fun _ ↦ differentiableOn_const _
  have hP := fun t ht ↦
    (Real.le_toNNReal_iff_coe_le hC0).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.1
  have hT := fun t ht ↦
    (Real.le_toNNReal_iff_coe_le (hq0 t₀ ht₀)).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.2.1
  have hq' : (2 ^ (n + 3) * (CC / sc + V) * (C * ℓ₁)).toNNReal < 1 :=
    Real.toNNReal_lt_one.2 (by linarith)
  refine ⟨fun Z x y ↦ differentiableOn_weakenedDiracPrimitive_apply γ w ρ p L ℓ₁ β₁
    (m + ρ / 2 * ∑ i, w i) _ sc Γ X' π a b' rfl hU (z := fun t ↦ expLinkC q (A t))
    (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz (fun t _ l ↦ expLinkC_ne_zero q _ l)
    hψU hψL
    (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.1)
    (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.2.1) hω0 hωm hP hT
    (fun t ht ↦ (Real.le_toNNReal_iff_coe_le hC0).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.1)
    (fun t ht ↦ (Real.le_toNNReal_iff_coe_le (hq0 t₀ ht₀)).2
      (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.1) hq' Z x y,
    fun t' x e' ↦ ?_⟩
  have hF := fun i j ↦ differentiableOn_penalizedOperatorC_apply γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i)
    Γ π (fun _ ↦ ((a * b' : ℝ) : ℂ)) (z := fun t ↦ expLinkC q (A t))
    (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz
    (fun t _ l ↦ expLinkC_ne_zero q _ l) hψU hψL i j
  have hR := fun (k : Fin (n + 1) → ZMod K) i j ↦ differentiableOn_chartPenalizedOperatorC_apply
    γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2) sc Γ π
        (fun _ ↦ ((a * b' : ℝ) : ℂ))
    (z := fun t ↦ expLinkC q (A t)) (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz
    (fun t _ l ↦ expLinkC_ne_zero q _ l) hψU hψL k i j
  have hS := fun (Z : Finset κ') i j ↦ differentiableOn_perturbedPolymerKernel_apply L ℓ₁ _ sc hU
    hF hR (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.1) hω0 hωm hP hT hq' X' Z i j
  have hL := fun i j ↦ differentiableOn_blockLiftUnits_apply (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hψU i j
  simp only [weakenedMeanField, weakenedSum, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.sum_apply]
  exact (DifferentiableOn.fun_sum fun j _ ↦ (DifferentiableOn.fun_sum fun Z _ ↦
    (hS Z x j).const_mul _).mul (hL j e')).const_mul _

end Bounds

end AffineSignedPerm
