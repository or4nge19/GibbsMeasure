/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityHolomorphy

/-!
# The first families in the connection pair

The premise `hG` of `AbelianGauge.differentiableOn_repr_chamberFiniteActivity`: the coefficients
of NLM1's first families `G₁, G₂, G₃` (eq:rgnl-G1–eq:rgnl-G3) at the parameters with coordinates
`0` or `1` are holomorphic in the connection pair `ζ = (𝒜, 𝒞)` on `R̃_k^- × 𝔛_k`
(prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11589–11590: "analytic in the connection
variables"). This is the connection-pair analogue of
`AbelianGauge.differentiableOn_repr_weakenedFirstFamily_field`; the reference of the FBM1 bounds
depends on the point `ζ₀`.

* `AbelianGauge.differentiableOn_weakenedMeanField_comp_of_analyticOnNhd`,
  `differentiableOn_barWeakenedMeanField_comp_of_analyticOnNhd`,
  `differentiableOn_weakenedDiracCell_comp_of_analyticOnNhd`: the families' matrices in the source
  frame along a holomorphic map whose cell connections stay in a set where the frame-`τ` entries
  are analytic.
* `AbelianGauge.differentiableOn_weakenedSharpShift_pair_apply`,
  `differentiableOn_barWeakenedSharpShift_pair_apply`: the shifts `J^#`, `J̄^#` with both link
  fields moving.
* `AbelianGauge.differentiableOn_repr_weakenedFirstFamily_of_analyticOnNhd`: the coefficients of
  `Gᵢ(σ, X)` on a set of pairs whose total connections `𝒜 + 𝒞` and `𝒜 + 𝒞 + Z(σ')` stay in such a
  set and where the incoming family is analytic at `(𝒜, 𝒞)` and `(𝒜 + Z(σ'), 𝒞)`.
* `AbelianGauge.analyticOnNhd_weakenedFamilies_interior`: the entries are analytic on the interior
  of the reference ball (`WeakenedHolderGaugeBounds`, Osgood).
* `AbelianGauge.differentiableWithinAt_repr_map_inr_weakenedFirstFamily_of_reference`,
  `AbelianGauge.differentiableOn_repr_map_inr_weakenedFirstFamily`: the premise `hG` on
  `R̃_k^- × 𝔛_k`, in any basis of the generators of the second localization.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  AffineSignedPerm

namespace AbelianGauge

open Metric Parametrix ChamberDirac Extraction

section SourceFrame

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (q a b' : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
  (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
  {W : Set (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ)}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {g : D → LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ} {Ω : Set D}

/-- **The mean field in the source frame along a holomorphic map** (rs104 (20), `H = Ĥ R`): if
the entries of the weakened mean field at coarse phases `1` and the frame `τ = τ_f + τ_c ∘ β₁` are
analytic on a set `W` of cell connections, and the cell connections of the holomorphic map `g`
lie in `W` on `Ω`, then the entries at the fine and coarse phases `e^{iqτ_f g}`, `e^{iqτ_c g}`
are holomorphic on `Ω` (`weakenedMeanField_coarsePhase`). -/
theorem differentiableOn_weakenedMeanField_comp_of_analyticOnNhd
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (s'' : (Fin 3 → ZMod K) → ℂ)
    (hMF : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A') s''
        x e') W)
    (hg : Differentiable ℂ g)
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (x : ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) × s) (e' : B₁ × s) :
    DifferentiableOn ℂ (fun ζ ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
      cubeNeighbours π (expPhaseC q τc fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τf fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) s'' x e') Ω := by
  have hgc : Differentiable ℂ fun ζ (c : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1) ↦
      g ζ (LatticeLink.equivCubicalCell.symm c) :=
    differentiable_pi.2 fun c ↦ differentiable_pi.1 hg _
  have hφ : ∀ A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ,
      (fun v ↦ expPhaseC q τf A v * expPhaseC q τc A (β₁ v.1)) = expPhaseC q τ A := fun A ↦ by
    funext v
    ext
    simp only [Units.val_mul, coe_expPhaseC, hfr, mul_add, Complex.exp_add]
  have h1 : DifferentiableOn ℂ (fun ζ ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
      (expLinkC q fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) s'' x e') Ω :=
    fun ζ hζ ↦ by
      have h := (hMF x e' _ (hΩ ζ hζ)).differentiableAt.comp ζ (hgc ζ)
      exact h.differentiableWithinAt
  refine (h1.fun_mul (differentiableOn_coe_expPhaseC_apply q τc
    (fun c ↦ (differentiable_pi.1 hgc c).differentiableOn) e'.1)).congr fun ζ _ ↦ ?_
  rw [weakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp,
    hφ (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)), Matrix.mul_diagonal]

/-- **The barred mean field in the source frame along a holomorphic map** (rs104 (20),
`H̄ = Ĥ̄ R⁻¹`): as `differentiableOn_weakenedMeanField_comp_of_analyticOnNhd`, from the analyticity
of the frame-`τ` entries at the charge `-q` (`H̄ = (1 ⊗ V') H_{-q} (1 ⊗ V)`,
`barWeakenedMeanField_coarsePhase`). -/
theorem differentiableOn_barWeakenedMeanField_comp_of_analyticOnNhd
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (s'' : (Fin 3 → ZMod K) → ℂ) (V V' : Matrix s s ℂ)
    (hMF' : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC (-q) A')
        (expPhaseC (-q) τ A') s'' x e') W)
    (hg : Differentiable ℂ g)
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (x : ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) × s) (e' : B₁ × s) :
    DifferentiableOn ℂ (fun ζ ↦ barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
      cubeNeighbours π (expPhaseC q τc fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τf fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) V V' s'' x e') Ω := by
  have hgc : Differentiable ℂ fun ζ (c : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1) ↦
      g ζ (LatticeLink.equivCubicalCell.symm c) :=
    differentiable_pi.2 fun c ↦ differentiable_pi.1 hg _
  have hφ : ∀ A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ,
      (fun v ↦ expPhaseC q τf A v * expPhaseC q τc A (β₁ v.1)) = expPhaseC q τ A := fun A ↦ by
    funext v
    ext
    simp only [Units.val_mul, coe_expPhaseC, hfr, mul_add, Complex.exp_add]
  have h1 : ∀ x e', DifferentiableOn ℂ (fun ζ ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
      (expLinkC (-q) fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC (-q) τ fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) s'' x e') Ω :=
    fun x e' ζ hζ ↦ by
      have h := (hMF' x e' _ (hΩ ζ hζ)).differentiableAt.comp ζ (hgc ζ)
      exact h.differentiableWithinAt
  refine ((differentiableOn_barWeakenedMeanField_apply γ w ρ p L β₁ m Γ τ π q a b' ℓ₁ V V'
    (Bt := fun ζ c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) (s'' := fun _ ↦ s'') h1 x
      e').fun_mul (differentiableOn_coe_inv_expPhaseC_apply q τc
        (fun c ↦ (differentiable_pi.1 hgc c).differentiableOn) e'.1)).congr fun ζ _ ↦ ?_
  rw [barWeakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp,
    hφ (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)), Matrix.mul_diagonal]

/-- **The local Dirac primitive in the source frame along a holomorphic map** (rs104 (20),
`M = R⁻¹ M̂ R`): if the entries of `M(X)` at coarse phases `1` and the frame `τ` are analytic on
`W`, the entries of `M_k(X, g)` at the fine and coarse phases are holomorphic on `Ω`
(`weakenedDiracPrimitive_coarsePhase`). -/
theorem differentiableOn_weakenedDiracCell_comp_of_analyticOnNhd
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (X : Finset (Fin 3 → ZMod K))
    (hDP : ∀ x y : B₁ × s, AnalyticOnNhd ℂ (fun A' ↦ weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A') X
        x y) W)
    (hg : Differentiable ℂ g)
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W) (x y : B₁ × s) :
    DifferentiableOn ℂ (fun ζ ↦ weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τf π
      (expPhaseC q τc) q a b' ℓ₁ (g ζ) X x y) Ω := by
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
  have h1 : DifferentiableOn ℂ (fun ζ ↦ weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
      (expLinkC q fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) X x y) Ω :=
    fun ζ hζ ↦ by
      have h := (hDP x y _ (hΩ ζ hζ)).differentiableAt.comp ζ (hgc ζ)
      exact h.differentiableWithinAt
  refine (((differentiableOn_coe_inv_expPhaseC_apply q τc hc x.1).fun_mul h1).fun_mul
    (differentiableOn_coe_expPhaseC_apply q τc hc y.1)).congr fun ζ _ ↦ ?_
  dsimp only [weakenedDiracCell]
  rw [weakenedDiracPrimitive_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp,
    hφ (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)), Matrix.mul_diagonal,
    Matrix.diagonal_mul]

end SourceFrame

section SharpShiftPair

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (ψc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) → B₁ → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
  {B' B : E → LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ} {s'' : E → (Fin 3 → ZMod K) → ℂ}

/-- **The entries of the shift by `J^#` with both link fields moving are holomorphic**: if the
weakened mean fields at `(B' t, s''(t))` and `(B t, s''(t))` (coarse phases `ψc (B' t)`,
`ψc (B t)`) and the transports `U_{B' t}`, `U_{B t}` are holomorphic on `U`, so are the entries
of `weakenedSharpShift (B' t) (B t) (s''(t))` (`differentiableOn_weakenedSharpShift_apply` with the
second link field moving). -/
theorem differentiableOn_weakenedSharpShift_pair_apply
    (hH' : ∀ x e', DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (ψc fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c)) (s'' t) x e') U)
    (hH : ∀ x e', DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (ψc fun c ↦ B t (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ B t (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ B t (LatticeLink.equivCubicalCell.symm c)) (s'' t) x e') U)
    (hpt' : ∀ x x', DifferentiableOn ℂ (fun t ↦ pairTransport q (B' t) x x') U)
    (hpt : ∀ x x', DifferentiableOn ℂ (fun t ↦ pairTransport q (B t) x x') U)
    (k l : FirstLeg (n * Nc) sc s B₁) :
    DifferentiableOn ℂ (fun t ↦ weakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ (B' t)
      (B t) (s'' t) k l) U := by
  rcases k with k | k <;> rcases l with l | l <;>
    simp only [weakenedSharpShift, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, transpose_apply, Matrix.sub_apply]
  · exact differentiableOn_const _
  · exact differentiableOn_const _
  · refine DifferentiableOn.sub ?_ ?_
    · refine differentiableOn_evalMatrix_holderQuotient_apply ?_ ?_ l k
      · exact fun x ↦ hpt' _ _
      · exact hH'
    · refine differentiableOn_evalMatrix_holderQuotient_apply ?_ ?_ l k
      · exact fun x ↦ hpt _ _
      · exact hH
  · exact differentiableOn_const _

/-- **The entries of the shift by `J̄^#` with both link fields moving are holomorphic** (as
`differentiableOn_weakenedSharpShift_pair_apply`, with the barred fields and the transports
`U_{-B' t}`, `U_{-B t}`). -/
theorem differentiableOn_barWeakenedSharpShift_pair_apply (V V' : Matrix s s ℂ)
    (hH' : ∀ x e', DifferentiableOn ℂ (fun t ↦ barWeakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (ψc fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ B' t (LatticeLink.equivCubicalCell.symm c)) V V' (s'' t) x e') U)
    (hH : ∀ x e', DifferentiableOn ℂ (fun t ↦ barWeakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (ψc fun c ↦ B t (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ B t (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ B t (LatticeLink.equivCubicalCell.symm c)) V V' (s'' t) x e') U)
    (hpt' : ∀ x x', DifferentiableOn ℂ (fun t ↦ pairTransport q (-B' t) x x') U)
    (hpt : ∀ x x', DifferentiableOn ℂ (fun t ↦ pairTransport q (-B t) x x') U)
    (k l : FirstLeg (n * Nc) sc s B₁) :
    DifferentiableOn ℂ (fun t ↦ barWeakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V'
      (B' t) (B t) (s'' t) k l) U := by
  rcases k with k | k <;> rcases l with l | l <;>
    simp only [barWeakenedSharpShift, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, transpose_apply, Matrix.sub_apply]
  · exact differentiableOn_const _
  · exact differentiableOn_const _
  · refine DifferentiableOn.sub ?_ ?_
    · refine differentiableOn_evalMatrix_holderQuotient_apply ?_ ?_ l k
      · exact fun x ↦ hpt' _ _
      · exact hH'
    · refine differentiableOn_evalMatrix_holderQuotient_apply ?_ ?_ l k
      · exact fun x ↦ hpt _ _
      · exact hH
  · exact differentiableOn_const _

end SharpShiftPair

section ShiftComp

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
  {g' g : D → LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ} {Ω : Set D}

/-- **The shift by `J^#` in the source frame along two holomorphic maps**: if the frame-`τ`
entries of the mean field at `s''` are analytic on `W` and the cell connections of `g'`, `g` lie
in `W` on `Ω`, the entries of `weakenedSharpShift (g' ζ) (g ζ) s''` at the fine and coarse phases
are holomorphic on `Ω` (`differentiableOn_weakenedMeanField_comp_of_analyticOnNhd`, the transports
being entire). -/
theorem differentiableOn_weakenedSharpShift_comp_of_analyticOnNhd
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (s'' : (Fin 3 → ZMod K) → ℂ)
    (hMF : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A') s''
        x e') W)
    (hg' : Differentiable ℂ g') (hg : Differentiable ℂ g)
    (hΩ' : ∀ ζ ∈ Ω, (fun c ↦ g' ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (k l : FirstLeg (n * Nc) sc s B₁) :
    DifferentiableOn ℂ (fun ζ ↦ weakenedSharpShift γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b'
      α ℓ₁ (g' ζ) (g ζ) s'' k l) Ω :=
  differentiableOn_weakenedSharpShift_pair_apply (sc := sc) γ w ρ p L β₁ m Γ τf π
    (expPhaseC q τc) q a b' α ℓ₁ (B' := g') (B := g) (s'' := fun _ ↦ s'')
    (differentiableOn_weakenedMeanField_comp_of_analyticOnNhd γ w ρ p L β₁ m Γ τ π q a b' ℓ₁ τf
      τc hp hfr s'' hMF hg' hΩ')
    (differentiableOn_weakenedMeanField_comp_of_analyticOnNhd γ w ρ p L β₁ m Γ τ π q a b' ℓ₁ τf
      τc hp hfr s'' hMF hg hΩ)
    (fun x x' ↦ ((differentiable_pairTransport q x x').comp hg').differentiableOn)
    (fun x x' ↦ ((differentiable_pairTransport q x x').comp hg).differentiableOn) k l

/-- **The shift by `J̄^#` in the source frame along two holomorphic maps** (as
`differentiableOn_weakenedSharpShift_comp_of_analyticOnNhd`, from the frame-`τ` mean field at the
charge `-q`). -/
theorem differentiableOn_barWeakenedSharpShift_comp_of_analyticOnNhd
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (s'' : (Fin 3 → ZMod K) → ℂ) (V V' : Matrix s s ℂ)
    (hMF' : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC (-q) A')
        (expPhaseC (-q) τ A') s'' x e') W)
    (hg' : Differentiable ℂ g') (hg : Differentiable ℂ g)
    (hΩ' : ∀ ζ ∈ Ω, (fun c ↦ g' ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (k l : FirstLeg (n * Nc) sc s B₁) :
    DifferentiableOn ℂ (fun ζ ↦ barWeakenedSharpShift γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a
      b' α ℓ₁ V V' (g' ζ) (g ζ) s'' k l) Ω :=
  differentiableOn_barWeakenedSharpShift_pair_apply (sc := sc) γ w ρ p L β₁ m Γ τf π
    (expPhaseC q τc) q a b' α ℓ₁ V V' (B' := g') (B := g) (s'' := fun _ ↦ s'')
    (differentiableOn_barWeakenedMeanField_comp_of_analyticOnNhd γ w ρ p L β₁ m Γ τ π q a b' ℓ₁
      τf τc hp hfr s'' V V' hMF' hg' hΩ')
    (differentiableOn_barWeakenedMeanField_comp_of_analyticOnNhd γ w ρ p L β₁ m Γ τ π q a b' ℓ₁
      τf τc hp hfr s'' V V' hMF' hg hΩ)
    (fun x x' ↦ ((differentiable_pairTransport q x x').comp hg'.neg).differentiableOn)
    (fun x x' ↦ ((differentiable_pairTransport q x x').comp hg.neg).differentiableOn) k l

end ShiftComp

section FirstFamilyPair

variable {n Nc K K' sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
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

/-- **The first families are holomorphic in the connection pair where their matrices are**
(the connection-pair form of `differentiableOn_repr_weakenedFirstFamily_field`): if the frame-`τ`
entries of `M(X)` and of the mean fields at the charges `±q` and the parameters `σ''` are
analytic on a set `W` of cell connections (`τ = τ_f + τ_c ∘ β₁`), and on a set `Ω` of pairs
`ζ = (𝒜, 𝒞)` the total connections `𝒜 + 𝒞` and `𝒜 + 𝒞 + Z(σ')` have their cell connections in `W`
and the incoming family `E` is analytic at `(𝒜, 𝒞)` and `(𝒜 + Z(σ'), 𝒞)`, then every coefficient
of `Gᵢ(σ, X)` at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` is holomorphic on `Ω`. -/
theorem differentiableOn_repr_weakenedFirstFamily_of_analyticOnNhd
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    {W : Set (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ)} (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hDP : ∀ x y : B₁ × s, AnalyticOnNhd ℂ (fun A' ↦ weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A') X
        x y) W)
    (hMF : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A')
        (fun c ↦ σ (.inr c)) x e') W)
    (hMF' : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC (-q) A')
        (expPhaseC (-q) τ A') (fun c ↦ σ (.inr c)) x e') W)
    (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    {UE : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn UE E)
    (y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    {Ω : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    (hΩ₀ : ∀ ζ ∈ Ω, (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (hΩ₁ : ∀ ζ ∈ Ω, (fun c ↦ (ζ.1 + ζ.2 + Zf fun i ↦ σ (.inl i))
      (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (hΩE : ∀ ζ ∈ Ω, ζ ∈ UE ∧ (ζ.1 + Zf fun i ↦ σ (.inl i), ζ.2) ∈ UE)
    (i : Fin 3) (S : Finset (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)) :
    DifferentiableOn ℂ (fun ζ ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E
          y i X σ) S) Ω := by
  have hg₀ : Differentiable ℂ fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦ ζ.1 + ζ.2 :=
    differentiable_fst.add differentiable_snd
  have hg₁ : Differentiable ℂ fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦ ζ.1 + ζ.2 + Zf fun i ↦ σ (.inl i) :=
    hg₀.add_const _
  -- the Dirac cells, the mean fields and the transports along `𝒜 + 𝒞` and `𝒜 + 𝒞 + Z(σ')`
  have hblk : ∀ {g : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}, Differentiable ℂ g →
      (∀ ζ ∈ Ω, (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W) →
      ∀ k l, DifferentiableOn ℂ (fun ζ ↦ (fromBlocks (weakenedDiracCell (sc := sc) γ w ρ p L β₁
        m Γ τf π (expPhaseC q τc) q a b' ℓ₁ (g ζ) X) 0 0 0 :
          Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ) k l) Ω := by
    intro g hg hΩg k l
    rcases k with k | k <;> rcases l with l | l <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply]
    · exact differentiableOn_weakenedDiracCell_comp_of_analyticOnNhd γ w ρ p L β₁ m Γ τ π q a b'
        ℓ₁ τf τc hp hfr X hDP hg hΩg k l
    all_goals exact differentiableOn_const _
  -- the shifts `J^#`, `J̄^#` between `𝒜 + 𝒞 + Z(σ')` and `𝒜 + 𝒞`
  have hT := differentiableOn_weakenedSharpShift_comp_of_analyticOnNhd γ w ρ p L β₁ m Γ τ π q a
    b' α ℓ₁ τf τc hp hfr _ hMF hg₁ hg₀ hΩ₁ hΩ₀
  have hTb := differentiableOn_barWeakenedSharpShift_comp_of_analyticOnNhd γ w ρ p L β₁ m Γ τ π q
    a b' α ℓ₁ τf τc hp hfr _ V V' hMF' hg₁ hg₀ hΩ₁ hΩ₀
  have hEd : ∀ S', DifferentiableOn ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) →
      ℂ) × (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
        (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
          (E X (ζ.1 + Zf fun i ↦ σ (.inl i), ζ.2)) S') Ω := fun S' ↦
    (hE X S').comp ((differentiable_fst.add_const _).prodMk differentiable_snd).differentiableOn
      fun ζ hζ ↦ (hΩE ζ hζ).2
  have hE₀ : DifferentiableOn ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
        (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
          (E X (ζ.1, ζ.2)) S) Ω :=
    (hE X S).mono fun ζ hζ ↦ (hΩE ζ hζ).1
  -- the three families
  have h0 : DifferentiableOn ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E
          y 0 X σ) S) Ω := by
    simp only [weakenedFirstFamily, Matrix.cons_val_zero, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    exact (differentiableOn_repr_gaussianForm (hblk hg₀ hΩ₀) S).sub
      (differentiableOn_repr_gaussianForm (hblk hg₁ hΩ₁) S)
  have h1 : DifferentiableOn ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E
          y 1 X σ) S) Ω := by
    simp only [weakenedFirstFamily, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub,
      Finsupp.coe_sub, Pi.sub_apply]
    exact (differentiableOn_repr_map_pairMap_shiftRows activityLegSet hT hTb hEd S).sub hE₀
  have h2 : DifferentiableOn ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E
          y 2 X σ) S) Ω := by
    simp only [weakenedFirstFamily, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      map_sub, Finsupp.coe_sub, Pi.sub_apply]
    exact (differentiableOn_repr_map_pairMap_shiftRows activityLegSet hT hTb
      (fun _ ↦ differentiableOn_const _) S).sub (differentiableOn_const _)
  fin_cases i
  exacts [h0, h1, h2]

end FirstFamilyPair

section Reference

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B B₁ Bc : Type*}
  [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (β : (Fin 3 → ZMod (n * Nc)) → B) (L : ℕ)
  [NeZero L] (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ)
  (A₀ : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ)
  (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (n * Nc)) → ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The frame-`τ` entries are analytic on the interior of the reference ball** (the analytic
step of `differentiableOn_repr_weakenedFirstFamily_field`): at constants with
`WeakenedHolderGaugeBounds`, a real reference `A₀` within `θ₀` of the local gauges `dν_k` on the
links within `3 L ℓ₁` of the enlarged cubes and the smallness conditions at `θ₀`, `θ₁`, for
parameters `|σ''| ≤ r`, the entries of `M(Z)` and of the mean fields at the charges `±q`, at
coarse phases `1` and the frame `τ`, are analytic on the interior of
`{A' | ∀ l, |A' l - A₀ l| ≤ θ₁}` (bounded there and holomorphic along complex lines inside it,
Osgood's lemma `analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul`). -/
theorem analyticOnNhd_weakenedFamilies_interior {b κ ϑ C CV CC : ℝ}
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = n * Nc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ n * Nc) (hsc : 4 * (L * ℓ₁) < sc) {r : ℝ} (hr : 1 ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2) (h2 : 2 * |q| * (Λ * θ₁) ≤ 1)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    (σ'' : (Fin 3 → ZMod K) → ℂ) (hσ : ∀ c, ‖σ'' c‖ ≤ r) :
    (∀ (Z : Finset (Fin 3 → ZMod K)) (x y : B₁ × s), AnalyticOnNhd ℂ (fun A' ↦
      weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
        (expLinkC q A') (expPhaseC q τ A') Z x y)
      (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
        ∀ l, ‖A' l - A₀ l‖ ≤ θ₁})) ∧
    (∀ (x : ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) × s) (e' : B₁ × s),
      AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A') σ'' x e')
      (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
        ∀ l, ‖A' l - A₀ l‖ ≤ θ₁})) ∧
    ∀ (x : ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) × s) (e' : B₁ × s),
      AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        cubeNeighbours π 1 a b' (expLinkC (-q) A') (expPhaseC (-q) τ A') σ'' x e')
      (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
        ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}) := by
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  classical
  have hX' : ∀ k : Fin 3 → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦
    (card_cubeNeighbours_le k).trans (by simp)
  have hA₀β : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ hA₀ k x μ ⟨x', (torusDist_le_of_block_eq hp hβ hx.symm).trans_eq
      (by push_cast; ring), hx'⟩
  have h21 : (2 + 1 : ℝ) = 3 := by norm_num
  have hspec := hbd (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy
    hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K) cubeNeighbours 27 hX' r hr π
      hQPQ q τ
    ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e₀ hey hei (by rw [h21]; exact hvG)
    (by rw [h21]; exact hrq) dY D hd htri Rπ hπ
  have hspec' := hbd (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy
    hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K) cubeNeighbours 27 hX' r hr π
      hQPQ (-q)
    τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β (by rwa [abs_neg]) (by rwa [abs_neg]) e₀ hey
    hei (by rw [h21, abs_neg]; exact hvG) (by rw [h21, abs_neg]; exact hrq) dY D hd htri Rπ hπ
  have hlin : ∀ (x v : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) (U' : Set ℂ) l,
      DifferentiableOn ℂ (fun t : ℂ ↦ (x + t • v) l) U' := fun x v U' l ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((differentiable_id.mul_const _).const_add _).differentiableOn
  have hent : ∀ (Mx : Matrix (B₁ × s) (B₁ × s) ℂ) (x y : B₁ × s),
      ‖Mx x y‖ ≤ blockMajorant Prod.fst Prod.fst Mx x.1 y.1 := fun Mx x y ↦
    (Finset.single_le_sum (s := univ.filter fun b : B₁ × s ↦ b.1 = y.1) (f := fun b ↦ ‖Mx x b‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ y, rfl⟩)).trans
        (sum_norm_le_blockMajorant Prod.fst Prod.fst Mx (a := x) rfl y.1)
  refine ⟨fun Z x y ↦ ?_, fun x e' ↦ ?_, fun x e' ↦ ?_⟩
  · exact analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul
      (fun A' hA' ↦ (hent _ x y).trans ((hspec.1 A' hA').2.1 Z x.1 y.1))
      fun x' v U' hU' hxU ↦ (hspec.2 U' hU' _ (hlin x' v U') hxU).1 Z x y
  · exact analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul
      (fun A' hA' ↦ (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ e')).trans
        ((hspec.1 A' hA').1 _ hσ x))
      fun x' v U' hU' hxU ↦ (hspec.2 U' hU' _ (hlin x' v U') hxU).2 _ x e'
  · exact analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul
      (fun A' hA' ↦ (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ e')).trans
        ((hspec'.1 A' hA').1 _ hσ x))
      fun x' v U' hU' hxU ↦ (hspec'.2 U' hU' _ (hlin x' v U') hxU).2 _ x e'

end Reference

section PairDomain

variable {M : ℕ} {n Nc K K' sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (β : (Fin 3 → ZMod (n * Nc)) → B) (L : ℕ)
  [NeZero L] (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (q a b' α : ℝ)

/-- **The first families near a point of `R̃_k^- × 𝔛_k`, at a reference of that point**: if the
frame-`τ` entries of `M(X)` and of the mean fields at `±q` and `t''` are analytic on the interior
of the reference ball `{A' | ∀ l, |A' l - A₀ l| ≤ θ₁}`, and every `ζ₀.1 + ζ₀.2 + t' Z`, `Z` regular,
`|t'| < r₁`, has its cell connection in that ball, then the coefficients of `ι_Ψ Gᵢ(t, X)` are
holomorphic within `R̃_k^- × 𝔛_k` at `ζ₀`: near `ζ₀` the cell connections of `𝒜 + 𝒞` and
`𝒜 + 𝒞 + Z(t')` stay interior to the ball (`LatticeGauge.Abelian.mem_interior_of_isLocallyRegular`,
an open condition), and `(𝒜, 𝒞)`, `(𝒜 + Z(t'), 𝒞)` lie in `R̃_k × 𝔛_k` (`contourDomain_mem`). -/
theorem differentiableWithinAt_repr_map_inr_weakenedFirstFamily_of_reference
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)] [NeZero K'] (ℓ₁ : ℕ) [NeZero ℓ₁]
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1)) {e ε R θ θ₁ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hr₁ : 1 < contourRadius₁ e ε) (hθ : 0 ≤ θ)
    {A₀ : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ} (X : Finset (Fin 3 → ZMod K))
    (t : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hDP : ∀ x y : B₁ × s, AnalyticOnNhd ℂ (fun A' ↦ weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A') X
        x y) (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
          ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}))
    (hMF : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A')
        (fun c ↦ t (.inr c)) x e')
          (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
            ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}))
    (hMF' : ∀ x e', AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC (-q) A')
        (expPhaseC (-q) τ A') (fun c ↦ t (.inr c)) x e')
          (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
            ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}))
    (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (hZ : IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
      (Zf fun j ↦ t (.inl j)))
    {UE : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ UE)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn UE E)
    (y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    {I : Type*} [Finite I] [LinearOrder I]
    (bF : Module.Basis I ℂ (((B₁ × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))) (i : Fin 3) (S : Finset I)
    {ζ₀ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)}
    (hζ₀ : ζ₀ ∈ splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hnear : ∀ Z : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) Z →
      ∀ t' ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
        ‖(ζ₀.1 + ζ₀.2 + t' • Z) (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁) :
    DifferentiableWithinAt ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
      bF.ExteriorAlgebra.repr (map (LinearMap.inr ℂ ((B₁ × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf ζ.1 ζ.2
          E y i X t)) S)
      (splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) ζ₀ := by
  have he2 : 0 < e ^ (-ε / 2) / 2 := div_pos (Real.rpow_pos_of_pos he _) two_pos
  have hW0 := LatticeGauge.Abelian.mem_interior_of_isLocallyRegular
    (A₀ := fun c ↦ (A₀ c : ℂ)) hr₁ hnear (isLocallyRegular_zero he2.le he2.le he2.le) hθ he2
      he2 he2
  have hW1 := LatticeGauge.Abelian.mem_interior_of_isLocallyRegular
    (A₀ := fun c ↦ (A₀ c : ℂ)) hr₁ hnear hZ hθ he2 he2 he2
  rw [add_zero] at hW0
  have hc₀ : Continuous fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
        fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c) :=
    continuous_pi fun c ↦ (continuous_apply _).comp (continuous_fst.add continuous_snd)
  have hc₁ : Continuous fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
        fun c ↦ (ζ.1 + ζ.2 + Zf fun j ↦ t (.inl j)) (LatticeLink.equivCubicalCell.symm c) :=
    continuous_pi fun c ↦ (continuous_apply _).comp
      ((continuous_fst.add continuous_snd).add continuous_const)
  have hWo : IsOpen (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
      ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}) := isOpen_interior
  have hN := (hWo.preimage hc₀).inter (hWo.preimage hc₁)
  refine DifferentiableWithinAt.mono_of_mem_nhdsWithin ?_
    (inter_mem_nhdsWithin _ (hN.mem_nhds ⟨hW0, hW1⟩))
  refine ExteriorAlgebra.differentiableOn_repr_map_of_differentiableOn
    (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)) bF
    (fun _ ↦ LinearMap.inr ℂ ((B₁ × s) ×ₗ Fin 2 → ℂ) _) (fun _ _ ↦ differentiableOn_const _)
    (fun T ↦ ?_) S ζ₀ ⟨hζ₀, hW0, hW1⟩
  refine differentiableOn_repr_weakenedFirstFamily_of_analyticOnNhd γ w ρ p L β₁ m Γ τ π q a b'
    α ℓ₁ τf τc hp hfr X t hDP hMF hMF' V V' Zf hE y ?_ ?_ (fun ζ hζ ↦ by
      have h0 := (contourDomain_mem (t := 0) he he1 hε hcharge hζ.1.1 hζ.1.2 hZ
        (by rw [norm_zero]; exact zero_le_one.trans hr₁.le)).1
      have h1' := (contourDomain_mem (t := 1) he he1 hε hcharge hζ.1.1 hζ.1.2 hZ
        (by rw [norm_one]; exact hr₁.le)).1
      rw [zero_smul, add_zero] at h0
      rw [one_smul] at h1'
      exact ⟨hdomU h0, hdomU h1'⟩) i T
  · exact fun _ hζ ↦ hζ.2.1
  · exact fun _ hζ ↦ hζ.2.2

/-- **The premise `hG` on `R̃_k^- × 𝔛_k`** (the first families are holomorphic in the connection
pair, prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11589–11590, reduced to
`WeakenedHolderGaugeBounds`; the source instance of the FBM1 bounds is owed, Divergences
DEF-CHAMBER-HK-PHASE): at the data of `differentiableOn_repr_weakenedFirstFamily_field` with
`ℓ₁ = n`, with the reference of `exists_firstFamilies_reference` taken at each point
(`θ₀ n`, `θ₁ n` at least its bounds), a photon field `Z(s')` regular at the parameters with
coordinates `0` or `1`, and `E` analytic on a set containing `R̃_k × 𝔛_k`, the coefficients of
`ι_Ψ Gᵢ(t, X)` in any basis `bF` of the generators of the second localization are holomorphic
in `ζ = (𝒜, 𝒞)` on `R̃_k^- × 𝔛_k` at every `t` with coordinates `0` or `1`. Near `ζ₀` the total
connections `𝒜 + 𝒞` and `𝒜 + 𝒞 + Z(t')` keep their cell connections in the interior of the
reference ball of `ζ₀` (`LatticeGauge.Abelian.mem_interior_of_isLocallyRegular`), where the
entries are analytic (`analyticOnNhd_weakenedFamilies_interior`). -/
theorem differentiableOn_repr_map_inr_weakenedFirstFamily
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)] [NeZero K'] {b κ ϑ C CV CC : ℝ}
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * n) β) (hβ₁t : IsTorusBlocks n β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / n * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / n ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / n * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / n ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / n) (hNK : sc * K = n * Nc)
    (hdvd : L * n ∣ sc) (hodd : Odd (sc / (L * n)))
    (hN3 : 3 * sc + L * n ≤ n * Nc) (hsc : 4 * (L * n) < sc) {r : ℝ} (hr : 1 ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1)) {e ε R θ θ₀ θ₁ : ℝ}
    (hθ₀n : e ^ (-3 / 4 + ε) ≤ θ₀ * n)
    (hθ₁n : e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ * n)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((n + Λ) * θ₀)) * C ≤ 1 / 2) (h2 : 2 * |q| * (Λ * θ₁) ≤ 1)
    (hvG : 2 * (Real.exp (ϑ / n) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * n)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / n) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * n) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ}
    (hd : ∀ x x', (n : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hr₁ : 1 < contourRadius₁ e ε) (hθ : 0 ≤ θ) (hM : 0 < M)
    (hR : (3 * sc / 2 + 3 * (L * n) + n + 1) / n ≤ R) (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (hZr : ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ j, σ' j = 0 ∨ σ' j = 1) →
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf σ'))
    {UE : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ UE)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn UE E)
    (y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    {I : Type*} [Finite I] [LinearOrder I]
    (bF : Module.Basis I ℂ (((B₁ × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)))
    (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (t : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (ht : ∀ c, t c = 0 ∨ t c = 1) (S : Finset I) :
    DifferentiableOn ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ↦
      bF.ExteriorAlgebra.repr (map (LinearMap.inr ℂ ((B₁ × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α n V V' Zf ζ.1 ζ.2
          E y i X t)) S)
      (splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hθ₀ : 0 ≤ θ₀ := le_of_mul_le_mul_right
    (show (0 : ℝ) * n ≤ θ₀ * n by rw [zero_mul]; exact (Real.rpow_pos_of_pos he _).le.trans hθ₀n)
    hn
  have hσ : ∀ c, ‖t (.inr c)‖ ≤ r := fun c ↦ by
    rcases ht (.inr c) with h | h <;> rw [h]
    · simpa using zero_le_one.trans hr
    · simpa using hr
  intro ζ₀ hζ₀
  refine (exists_firstFamilies_reference (K := K) (L := L) he
    (isSplitGaugeRegular_of_mem_splitGaugeDomain hζ₀.1) hM hNK hR p hp).elim
      fun A₀ h ↦ h.elim fun ν h ↦ h.elim fun θ₀' h ↦ h.elim fun θ₁' h ↦ ?_
  have hθ₀le : θ₀' ≤ θ₀ := le_of_mul_le_mul_right (h.2.2.1.trans hθ₀n) hn
  have hθ₁le : θ₁' ≤ θ₁ := le_of_mul_le_mul_right (h.2.2.2.1.trans hθ₁n) hn
  have hAn := analyticOnNhd_weakenedFamilies_interior γ w ρ p β L β₁ m A₀ ν Γ τ π q a b' α n
    (hbd := hbd) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ)
    (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi)
    (hci := hci) (hm0 := hm0) (hm1 := hm1) (hNK := hNK) (hdvd := hdvd) (hodd := hodd)
    (hN3 := hN3) (hsc := hsc) (hr := hr) (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd)
    (hτr := hτr) (hτb := hτb) (hθ₀ := hθ₀) (hA₀ := fun k x μ hx ↦ (h.2.1 k x μ hx).trans hθ₀le)
    (hey := hey) (hei := hei) (h1 := h1) (h2 := h2) (hvG := hvG) (hrq := hrq) (hd := hd)
    (htri := htri) (hπ := hπ) (σ'' := fun c ↦ t (.inr c)) (hσ := hσ)
  exact differentiableWithinAt_repr_map_inr_weakenedFirstFamily_of_reference γ w ρ p L β₁ m Γ
    τ π q a b' α n hp τf τc hfr he he1 hε hcharge hr₁ hθ X t (hAn.1 X) hAn.2.1 hAn.2.2 V V' Zf
    (hZr (fun j ↦ t (.inl j)) fun j ↦ ht (.inl j)) hdomU hE y bF i S hζ₀
    fun Z hZ' t' ht' c ↦
      (h.2.2.2.2 (isDifferenceBounded_of_mem_differenceDomain hζ₀.2) hZ' t' ht' c).trans hθ₁le

end PairDomain

end AbelianGauge
