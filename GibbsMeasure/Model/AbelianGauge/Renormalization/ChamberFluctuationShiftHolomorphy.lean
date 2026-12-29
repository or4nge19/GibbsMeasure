/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFirstFamilyHolomorphy

/-!
# The fluctuation shift in the connection pair

The premise `hshift` of `AbelianGauge.differentiableOn_repr_chamberFiniteActivity`, reduced to the
analyticity of the frame entries of the weakened mean fields and of the weakened coarse
covariance: the substitution `ψ^# ↦ ψ^# + W_k^#(s'', B)`, `ψ̄^# ↦ ψ̄^# + W̄_k^#(s'', B)`
(NLM1 §5.2, `W_k^# = H_k^# Γ̃_k`) has holomorphic coefficients in `ζ = (𝒜, 𝒞)`, `B = 𝒜 + 𝒞`, where
the cell connection of `B` stays in a set `W` on which the frame-`τ` entries of `H(s'')`,
`H_{-q}(s'')` and `Γ(s'')` are analytic (prop:rgnl-finite-locality, QED3.tex 31a47c5
l.11589–11590).

* `AbelianGauge.differentiableOn_weakenedFluctuationField_comp_of_analyticOnNhd`,
  `differentiableOn_barWeakenedFluctuationField_comp_of_analyticOnNhd`: the entries of `W_k^#`,
  `W̄_k^#` along a holomorphic map (`H Γ = Ĥ Γ̂ R` in the source frame,
  `weakenedMeanField_mul_weakenedCovariance_coarsePhase`).
* `AbelianGauge.differentiableOn_repr_fluctuationShift_weakenedFluctuationField_of_analyticOnNhd`:
  the coefficients of the shift on the basis monomials of any basis of the generators.

The analyticity of the frame-`τ` entries on the interior of the reference ball is
`analyticOnNhd_weakenedFamilies_interior` (`H`, `H_{-q}`) and
`analyticOnNhd_weakenedCovariance_interior` (`Γ`, ChamberFiniteActivityDomain); the premise
`hshift` on `R̃_k^- × 𝔛_k` is `differentiableOn_repr_fluctuationShift_weakenedFluctuationField`.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  AffineSignedPerm

namespace AbelianGauge

open Parametrix ChamberDirac Extraction

section FluctuationFieldFrame

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
  (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
  {W : Set (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ)}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {g : D → LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ} {Ω : Set D}

/-- **The fluctuation field in the source frame along a holomorphic map** (rs104 (20)–(31),
`H Γ = Ĥ Γ̂ R`): if the frame-`τ` entries of the weakened mean field `H(s'')` and of the weakened
coarse covariance `Γ(s'')` are analytic on `W` and the cell connections of `g` lie in `W` on `Ω`,
the entries of `W_k^#(s'', g)` at the fine and coarse phases `e^{iqτ_f g}`, `e^{iqτ_c g}` are
holomorphic on `Ω` (the Hölder rows through the entire transports `U_g`). -/
theorem differentiableOn_weakenedFluctuationField_comp_of_analyticOnNhd
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (s'' : (Fin 3 → ZMod K) → ℂ) (c' : ℝ)
    (hMF : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A') s''
        x e') W)
    (hCov : ∀ y y' : B₁ × s, AnalyticOnNhd ℂ (fun A' ↦ weakenedCovariance γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' c' (expLinkC q A') (expPhaseC q τ A')
        s'' y y') W)
    (hg : Differentiable ℂ g)
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (k : B₁ × s) (i : FirstLeg (n * Nc) sc s B₁) :
    DifferentiableOn ℂ (fun ζ ↦ weakenedFluctuationField (K := K) (sc := sc) γ w ρ p L β₁ m Γ τf π
      (expPhaseC q τc) q a b' α ℓ₁ c' (g ζ) s'' k i) Ω := by
  have hgc : Differentiable ℂ fun ζ (c : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1) ↦
      g ζ (LatticeLink.equivCubicalCell.symm c) :=
    differentiable_pi.2 fun c ↦ differentiable_pi.1 hg _
  have hc : ∀ c, DifferentiableOn ℂ (fun ζ ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) Ω :=
    fun c ↦ (differentiable_pi.1 hgc c).differentiableOn
  have hφ : ∀ A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ,
      (fun v ↦ expPhaseC q τf A v * expPhaseC q τc A (β₁ v.1)) = expPhaseC q τ A := fun A ↦ by
    funext v
    ext
    simp only [Units.val_mul, coe_expPhaseC, hfr, mul_add, Complex.exp_add]
  have hH : ∀ x e', DifferentiableOn ℂ (fun ζ ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
      (expLinkC q fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) s'' x e') Ω :=
    fun x e' ζ hζ ↦ by
      have h := (hMF x e' _ (hΩ ζ hζ)).differentiableAt.comp ζ (hgc ζ)
      exact h.differentiableWithinAt
  have hG : ∀ y y', DifferentiableOn ℂ (fun ζ ↦ weakenedCovariance γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' c'
      (expLinkC q fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) s'' y y') Ω :=
    fun y y' ζ hζ ↦ by
      have h := (hCov y y' _ (hΩ ζ hζ)).differentiableAt.comp ζ (hgc ζ)
      exact h.differentiableWithinAt
  have hP : ∀ (x : ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) × s) (k' : B₁ × s),
      DifferentiableOn ℂ (fun ζ ↦ (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        cubeNeighbours π (expPhaseC q τc fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τf fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) s'' *
      weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (expPhaseC q τc fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) a b' c'
        (expLinkC q fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τf fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) s'') x k') Ω :=
    fun x k' ↦ (DifferentiableOn.fun_sum (u := Finset.univ) fun j _ ↦
      ((hH x j).fun_mul (hG j k')).fun_mul
        (differentiableOn_coe_expPhaseC_apply q τc hc k'.1)).congr fun ζ _ ↦ by
        rw [weakenedMeanField_mul_weakenedCovariance_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ
          cubeNeighbours π _ a b' c' _ _ hp, hφ (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)),
          Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  rcases i with i | i
  · simp only [weakenedFluctuationField, fromCols_apply_inl, Matrix.zero_apply]
    exact differentiableOn_const _
  · simp only [weakenedFluctuationField, fromCols_apply_inr]
    refine differentiableOn_evalMatrix_holderQuotient_apply
      (U := fun ζ (x : HolderPair (n * Nc) sc) ↦ pairTransport q (g ζ) x.1.1.1 x.1.2.1)
      (fun x ↦ ?_) hP k i
    exact ((differentiable_pairTransport q _ _).comp hg).differentiableOn

/-- **The barred fluctuation field in the source frame along a holomorphic map**
(`W̄_k^# = H̄_k^#`): as `differentiableOn_weakenedFluctuationField_comp_of_analyticOnNhd`, from the
frame-`τ` mean field at the charge `-q`
(`differentiableOn_barWeakenedMeanField_comp_of_analyticOnNhd`) and the entire transports
`U_{-g}`. -/
theorem differentiableOn_barWeakenedFluctuationField_comp_of_analyticOnNhd
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (s'' : (Fin 3 → ZMod K) → ℂ) (V V' : Matrix s s ℂ)
    (hMF' : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC (-q) A')
        (expPhaseC (-q) τ A') s'' x e') W)
    (hg : Differentiable ℂ g)
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (k : B₁ × s) (i : FirstLeg (n * Nc) sc s B₁) :
    DifferentiableOn ℂ (fun ζ ↦ barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ p L β₁ m Γ
      τf π (expPhaseC q τc) q a b' α ℓ₁ V V' (g ζ) s'' k i) Ω := by
  rcases i with i | i
  · simp only [barWeakenedFluctuationField, fromCols_apply_inl, Matrix.zero_apply]
    exact differentiableOn_const _
  · simp only [barWeakenedFluctuationField, fromCols_apply_inr]
    refine differentiableOn_evalMatrix_holderQuotient_apply
      (U := fun ζ (x : HolderPair (n * Nc) sc) ↦ pairTransport q (-g ζ) x.1.1.1 x.1.2.1)
      (fun x ↦ ?_) (fun x e' ↦ ?_) k i
    · exact ((differentiable_pairTransport q _ _).comp hg.neg).differentiableOn
    · exact differentiableOn_barWeakenedMeanField_comp_of_analyticOnNhd γ w ρ p L β₁ m Γ τ π q a
        b' ℓ₁ τf τc hp hfr s'' V V' hMF' hg hΩ x e'

end FluctuationFieldFrame

section ShiftPair

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
  (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))

/-- **The fluctuation shifts are holomorphic in the connection pair where the frame entries are**
(the premise `hshift` of `differentiableOn_repr_chamberFiniteActivity`, reduced to the analyticity
of the frame-`τ` entries of `H(t)`, `H_{-q}(t)` and `Γ(t)` on a set `W` of cell connections, NOT
the source statement; that analyticity on the reference balls is
`analyticOnNhd_weakenedFamilies_interior`, `analyticOnNhd_weakenedCovariance_interior`): on a set
`Ω` of pairs `ζ = (𝒜, 𝒞)` whose total connection `𝒜 + 𝒞` has its cell connection in `W`, the
coefficients of `ψ^# ↦ ψ^# + W_k^#(t, 𝒜 + 𝒞)`, `ψ̄^# ↦ ψ̄^# + W̄_k^#(t, 𝒜 + 𝒞)` on the basis
monomials of any basis `bF` of the generators are holomorphic on `Ω`
(`ExteriorAlgebra.differentiableOn_repr_map`, the shift being `id + ι ∘ pairMap (W, W̄) ∘ pr₂`). -/
theorem differentiableOn_repr_fluctuationShift_weakenedFluctuationField_of_analyticOnNhd
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)] [LinearOrder (B₁ × s)]
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (t : (Fin 3 → ZMod K) → ℂ) (c' : ℝ) (V V' : Matrix s s ℂ)
    {W : Set (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ)}
    (hMF : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A') t
        x e') W)
    (hMF' : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC (-q) A')
        (expPhaseC (-q) τ A') t x e') W)
    (hCov : ∀ y y' : B₁ × s, AnalyticOnNhd ℂ (fun A' ↦ weakenedCovariance γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' c' (expLinkC q A') (expPhaseC q τ A')
        t y y') W)
    {I : Type*} [Finite I] [LinearOrder I]
    (bF : Module.Basis I ℂ (((B₁ × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)))
    {Ω : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (T S : Finset I) :
    DifferentiableOn ℂ (fun ζ ↦ bF.ExteriorAlgebra.repr
      ((fluctuationShift (pairMap
        (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁
          c' (ζ.1 + ζ.2) t)
        (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ V V' (ζ.1 + ζ.2) t))).toLinearMap (bF.ExteriorAlgebra T)) S) Ω := by
  have hg : Differentiable ℂ fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦ ζ.1 + ζ.2 :=
    differentiable_fst.add differentiable_snd
  have hW := differentiableOn_weakenedFluctuationField_comp_of_analyticOnNhd γ w ρ p L β₁ m Γ τ π
    q a b' α ℓ₁ τf τc hp hfr t c' hMF hCov hg hΩ
  have hWb := differentiableOn_barWeakenedFluctuationField_comp_of_analyticOnNhd γ w ρ p L β₁ m Γ
    τ π q a b' α ℓ₁ τf τc hp hfr t V V' hMF' hg hΩ
  simp only [fluctuationShift, AlgHom.toLinearMap_apply]
  refine ExteriorAlgebra.differentiableOn_repr_map bF _ (fun mv j ↦ ?_) _ S
  have h2 : DifferentiableOn ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦ pairMap
        (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁
          c' (ζ.1 + ζ.2) t)
        (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ V V' (ζ.1 + ζ.2) t) mv.2) Ω :=
    differentiableOn_pi.2 fun q' ↦ differentiableOn_pairMap_apply hW hWb mv.2 q'
  have h1 := (differentiableOn_const mv).add (h2.prodMk (differentiableOn_const 0))
  exact (LinearMap.toContinuousLinearMap (bF.coord j)).differentiable.comp_differentiableOn h1

end ShiftPair

end AbelianGauge
