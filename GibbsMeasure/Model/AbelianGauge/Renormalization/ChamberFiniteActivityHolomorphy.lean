/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationLogarithmHolomorphy

/-!
# The localized fluctuation activity `F(Y)` in the connection pair

The premise `hFd` of `AbelianGauge.isAnalyticOn_chamberFluctuationLogarithm`
(`ChamberFluctuationLogarithmHolomorphy`; through it of `isAnalyticOn_chamberScaledCorrection`):
the coefficients of the localized fluctuation activity `F(z, Y; ζ)`
([NL1, eq:rgnl-finite-activity]) are holomorphic in the connection pair `ζ = (𝒜, 𝒞)`
(prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11589–11590: "analytic in the connection
variables").

* `AbelianGauge.differentiableOn_repr_map_localInteraction`: the local terms of an analytic family
  are analytic.
* `AbelianGauge.differentiableOn_repr_chamberFiniteActivity`: reduction to three pieces at the
  chamber objects, the substitutions `sub_{Y,B}`, the first families and the fluctuation shifts
  `ψ^# ↦ ψ^# + W_k^#(s'', B)`; the local terms `I(X) = 𝓔(X; ζ) - [X = □] m' ⟨ψ̄, ψ⟩_□` are
  holomorphic where the incoming family is.
* The substitutions are entire in the connection pair (`hsub` discharged,
  `AbelianGauge.differentiableOn_repr_chamberSubstitution`): the bond phases, the stencil
  differences and the reconstruction rows of a holomorphically moving connection
  (`AffineSignedPerm.differentiableOn_bondPhaseC`, `differentiableOn_bondDifferenceC_apply`,
  `differentiableOn_reconstructionInC_apply`, `differentiableOn_reconstructionOutC_apply`,
  `differentiableOn_barRow_apply`), the substitution rows and matrices
  (`Extraction.differentiableOn_substitutionRows_apply`,
  `ExteriorAlgebra.differentiableOn_substRows_apply`), the generator map
  (`Extraction.differentiableOn_reconstructionSubstitutionMap_apply`) and the substitution
  `id × R` of the exterior algebra (`ExteriorAlgebra.differentiableOn_repr_map_prodMap_id`).

The premises `hG` (the first families in the connection pair) and `hshift` (the fluctuation
field `W_k^#(s'', B)` in `B`) on `R̃_k^- × 𝔛_k` are
`differentiableOn_repr_map_inr_weakenedFirstFamily` (`ChamberFirstFamilyHolomorphy`) and
`differentiableOn_repr_fluctuationShift_weakenedFluctuationField` (`ChamberFiniteActivityDomain`),
and `hFd` itself is `differentiableOn_repr_chamberFiniteActivity_splitGaugeDomain` (there): all
three reduced to the FBM1 bounds `hbd : WeakenedHolderGaugeBounds`,
`hcov : WeakenedCovarianceGaugeBounds`, whose source instance is owed (Divergences
DEF-CHAMBER-HK-PHASE).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

section LocalInteractionHolomorphy

open Extraction

variable {G C V s N J D : Type*} [Finite G] [LinearOrder G] [DecidableEq C]
  [Fintype V] [Fintype s] [DecidableEq s] {cube : V → C} {ψ ψb : V × s → G} [AddCommGroup N]
  [Module ℂ N] [LinearOrder J] [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- **The local terms of an analytic family are analytic** after any substitution of the
generators: the coefficients of `f_* I(X; ζ)`, `I(X; ζ) = E(X; ζ) - [X = □] m ⟨ψ̄, ψ⟩_□`
(`localInteraction`), are holomorphic on `U` when those of `E` are. -/
theorem differentiableOn_repr_map_localInteraction (ν : ℝ) (m : ℂ)
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} {U : Set D} (hE : IsAnalyticOn U E)
    (f : (G → ℂ) →ₗ[ℂ] N) (bN : Module.Basis J ℂ N) (X : Finset C) (S : Finset J) :
    DifferentiableOn ℂ (fun ζ ↦ bN.ExteriorAlgebra.repr
      (map f (localInteraction cube ψ ψb ν m (fun X ↦ E X ζ) X)) S) U := by
  have := Fintype.ofFinite G
  refine ExteriorAlgebra.differentiableOn_repr_linearMap_apply (Pi.basisFun ℂ G) bN
    (φ := fun _ ↦ (map f).toLinearMap) (fun _ _ ↦ differentiableOn_const _) (fun S' ↦ ?_) S
  simp only [localInteraction, map_sub, Finsupp.coe_sub, Pi.sub_apply]
  exact (hE X S').sub_const _

end LocalInteractionHolomorphy

section ChamberFiniteActivityPieces

open Matrix LatticeGauge LatticeGauge.Abelian CubicalCell AffineSignedPerm Extraction

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*} [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **`F(z, Y; ζ)` is holomorphic in the connection pair when its pieces are** (reduction of the
analyticity in the connection variables of prop:rgnl-finite-locality, QED3.tex 31a47c5
l.11589–11590, to three pieces; `differentiableOn_repr_finiteActivity` at the chamber objects):
for a photon field `Zf`, a set `U` of connection pairs and any basis `bF` of the generators of
the second localization, if the coefficients of the substitutions `sub_{Y,B}` on the basis
monomials (`hsub`), of the first families at the parameters with coordinates `0` or `1` (`hG`)
and of the fluctuation shifts `ψ^# ↦ ψ^# + W_k^#(s'', B)` on the basis monomials at those
parameters (`hshift`) are holomorphic in `ζ = (𝒜, 𝒞)` on `U`, `B = 𝒜 + 𝒞`, and the incoming family
`E` is analytic on `U` (`hE`; it gives the local terms `I(X) = E(X; ζ) - [X = □] m' ⟨ψ̄, ψ⟩_□`),
then every coefficient of `F(Y)` is holomorphic on `U`. -/
theorem differentiableOn_repr_chamberFiniteActivity
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K'] {I : Type*}
    [Finite I] [LinearOrder I]
    (bF : Module.Basis I ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))}
    (hsub : ∀ (Y'' : Finset (Fin 3 → ZMod K)) (T : Finset I) (S : Finset I),
      DifferentiableOn ℂ (fun ζ ↦ bF.ExteriorAlgebra.repr
        ((ExteriorAlgebra.map (LinearMap.prodMap
          (LinearMap.id : ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _))
          (reconstructionSubstitutionMap p γ w ρ V V' {x | cubeIndex sc K x ∈ Y''} bT μT hT q
            (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))))).toLinearMap
          (bF.ExteriorAlgebra T)) S) U)
    (hG : ∀ i, ∀ X ∈ 𝒳, ∀ t : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ,
      (∀ c, t c = 0 ∨ t c = 1) → ∀ S : Finset I, DifferentiableOn ℂ (fun ζ ↦
        bF.ExteriorAlgebra.repr (map (LinearMap.inr ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E y i X t))
        S) U)
    (hshift : ∀ t : (Fin 3 → ZMod K) → ℂ, (∀ c, t c = 0 ∨ t c = 1) → ∀ T S : Finset I,
      DifferentiableOn ℂ (fun ζ ↦ bF.ExteriorAlgebra.repr
        ((fluctuationShift (pairMap
          (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ c' (ζ.1 + ζ.2)
            t)
          (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V'
            (ζ.1 + ζ.2) t))).toLinearMap (bF.ExteriorAlgebra T)) S) U)
    (hE : IsAnalyticOn U E) (Y : Finset (Fin 3 → ZMod K)) (S : Finset I) :
    DifferentiableOn ℂ (fun ζ ↦ bF.ExteriorAlgebra.repr
      (chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf
        ζ Y) S) U := by
  unfold chamberFiniteActivity
  exact differentiableOn_repr_finiteActivity bF 𝒳 _ _ hsub hG 𝒳 _ _ hshift
    (fun X _ S ↦ differentiableOn_repr_map_localInteraction ν' m' hE
      (LinearMap.inr ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) _) bF X S) Y S

end ChamberFiniteActivityPieces

end AbelianGauge

namespace AffineSignedPerm

section ReconstructionHolomorphy

open Matrix

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] (β : X → B)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
  {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}

omit [DecidableEq X] [Fintype X] in
/-- **The bond phases of a holomorphically moving nowhere-zero link field are holomorphic**
(`z(x, x')` forward, `z(x', x)⁻¹` backward, `1` off the photon bonds). -/
theorem differentiableOn_bondPhaseC (hz : ∀ l, DifferentiableOn ℂ (fun e ↦ z e l) U)
    (hz0 : ∀ e ∈ U, ∀ l, z e l ≠ 0) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    DifferentiableOn ℂ (fun e ↦ bondPhaseC p (z e) x i) U := by
  unfold bondPhaseC
  split_ifs
  · exact hz _
  · exact (hz _).inv fun e he ↦ hz0 e he _
  · exact differentiableOn_const 1

omit [Fintype X] [Fintype s] in
/-- **The differences of the chamber stencil in a holomorphically moving nowhere-zero link field
have holomorphic entries.** -/
theorem differentiableOn_bondDifferenceC_apply (hz : ∀ l, DifferentiableOn ℂ (fun e ↦ z e l) U)
    (hz0 : ∀ e ∈ U, ∀ l, z e l ≠ 0) (i : Fin (n + 2))
    (a c : (X × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ (fun e ↦ bondDifferenceC p γ w ρ (z e) i a c) U := by
  simp only [bondDifferenceC, Matrix.sub_apply, hoppingMatrix_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine (differentiableOn_const _).sub ?_
  split_ifs
  · exact (differentiableOn_bondPhaseC p hz hz0 _ _).mul_const _
  · exact differentiableOn_const 0

variable (Y : Set X) [DecidablePred (· ∈ Y)] (η b μ h : ℝ)

/-- **The first reconstruction row at a holomorphically moving connection has holomorphic
entries** ([RN1, eq:rg-reconstruction-two-pieces]): `Q(ψ) (b⁻¹ η⁻¹ (∑ᵢ Δᵢ(z) - O Δ_last(z)) +
(1 + μ/b))` is polynomial in the entries of `z`, `z⁻¹` and `ψ`. -/
theorem differentiableOn_reconstructionInC_apply
    (hz : ∀ l, DifferentiableOn ℂ (fun e ↦ z e l) U) (hz0 : ∀ e ∈ U, ∀ l, z e l ≠ 0)
    (hψ : ∀ x, DifferentiableOn ℂ (fun e ↦ (ψ e x : ℂ)) U) (a : B × s)
    (c : (X × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ (fun e ↦ reconstructionInC p γ w ρ β Y η b μ (z e) (ψ e) a c) U := by
  have hQ : ∀ (a : B × s) (v : (X × SignedPerm (Fin (n + 1))) × s), DifferentiableOn ℂ
      (fun e ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ e v.1) a v) U := fun a v ↦ by
    simp only [blockAverageUnits, Matrix.of_apply]
    split_ifs
    · exact (hψ _).mul_const _
    · exact differentiableOn_const 0
  simp only [reconstructionInC, Matrix.mul_apply]
  refine DifferentiableOn.fun_sum fun v _ ↦ (hQ a v).mul ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.mul_apply, smul_eq_mul]
  exact (((DifferentiableOn.fun_sum fun i _ ↦
    differentiableOn_bondDifferenceC_apply p γ w ρ hz hz0 i v c).sub
      (DifferentiableOn.fun_sum fun u _ ↦ (differentiableOn_bondDifferenceC_apply p γ w ρ hz hz0
        _ u c).const_mul _)).const_mul _ |>.const_mul _).add (differentiableOn_const _)

/-- **The second reconstruction row with holomorphically moving phases has holomorphic
entries** ([RN1, eq:rg-reconstruction-two-pieces]). -/
theorem differentiableOn_reconstructionOutC_apply
    (hψ : ∀ x, DifferentiableOn ℂ (fun e ↦ (ψ e x : ℂ)) U) (a : B × s)
    (c : (X × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ (fun e ↦ reconstructionOutC p γ w ρ β Y η b h (ψ e) a c) U := by
  have hQ : ∀ (a : B × s) (v : (X × SignedPerm (Fin (n + 1))) × s), DifferentiableOn ℂ
      (fun e ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ e v.1) a v) U := fun a v ↦ by
    simp only [blockAverageUnits, Matrix.of_apply]
    split_ifs
    · exact (hψ _).mul_const _
    · exact differentiableOn_const 0
  simp only [reconstructionOutC, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun u _ ↦
    (DifferentiableOn.fun_sum fun v _ ↦ (hQ a v).mul_const _).mul_const _) _

end ReconstructionHolomorphy

section BarRowHolomorphy

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] {B : Type*} [DecidableEq B] [Fintype B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}

omit [AddCommGroup X] [DecidableEq s] in
/-- **The barred version of a row with holomorphic entries has holomorphic entries**
(`C⁻¹ T C` for constant spin matrices). -/
theorem differentiableOn_barRow_apply (C C' : Matrix s s ℂ)
    {T : E → Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hT : ∀ a c, DifferentiableOn ℂ (fun e ↦ T e a c) U) (a : B × s)
    (c : (X × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ (fun e ↦ barRow C C' (T e) a c) U := by
  simp only [barRow, Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun u _ ↦ (DifferentiableOn.fun_sum fun v _ ↦
    (hT v u).const_mul _).mul_const _

end BarRowHolomorphy

end AffineSignedPerm

namespace AbelianGauge.Extraction

section SubstitutionHolomorphy

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}

/-- **The rows of the local substitution have holomorphic entries** when `T₁`, `T₂` do. -/
theorem differentiableOn_substitutionRows_apply {N sc : ℕ} {s B₁ : Type*}
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {T₁ T₂ : E → Matrix (B₁ × s) (ChamberSite N × s) ℂ}
    (h₁ : ∀ a c, DifferentiableOn ℂ (fun e ↦ T₁ e a c) U)
    (h₂ : ∀ a c, DifferentiableOn ℂ (fun e ↦ T₂ e a c) U) (j k : FirstLeg N sc s B₁) :
    DifferentiableOn ℂ (fun e ↦ substitutionRows (sc := sc) p (T₁ e) (T₂ e) j k) U := by
  rcases j with a | j
  · rcases k with k | k | k
    · simp only [substitutionRows, Matrix.of_apply, Sum.elim_inl]
      exact differentiableOn_const _
    · simp only [substitutionRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      exact h₁ a k
    · simp only [substitutionRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      split_ifs
      · exact h₂ _ _
      · exact differentiableOn_const 0
  · simp only [substitutionRows, Matrix.of_apply, Sum.elim_inr]
    exact differentiableOn_const _

/-- **The substitution matrix of holomorphic rows has holomorphic entries.** -/
theorem _root_.ExteriorAlgebra.differentiableOn_substRows_apply {κ : Type*} [DecidableEq κ]
    (V : Finset κ) {T : E → Matrix κ κ ℂ} (hT : ∀ i j, DifferentiableOn ℂ (fun e ↦ T e i j) U)
    (k j : κ) : DifferentiableOn ℂ (fun e ↦ substRows V (T e) k j) U := by
  simp only [substRows, Matrix.of_apply]
  split_ifs
  · exact hT j k
  · exact differentiableOn_const _

/-- **A substitution `id × R(e)` with holomorphic entries has holomorphic coefficients** in any
basis of the generators: `R(e) v` has holomorphic coordinates for every `v`, so the coordinates of
`(m₁, R(e) m₂)` are holomorphic, and `ExteriorAlgebra.differentiableOn_repr_map` applies. -/
theorem _root_.ExteriorAlgebra.differentiableOn_repr_map_prodMap_id {A B' I : Type*} [Finite A]
    [Finite B'] [Finite I] [LinearOrder I] (bF : Module.Basis I ℂ ((A → ℂ) × (B' → ℂ)))
    {R : E → (B' → ℂ) →ₗ[ℂ] (B' → ℂ)} (hR : ∀ v h, DifferentiableOn ℂ (fun e ↦ R e v h) U)
    (y : ExteriorAlgebra ℂ ((A → ℂ) × (B' → ℂ))) (S : Finset I) :
    DifferentiableOn ℂ (fun e ↦ bF.ExteriorAlgebra.repr
      (ExteriorAlgebra.map (LinearMap.prodMap (LinearMap.id : (A → ℂ) →ₗ[ℂ] _) (R e)) y) S) U := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B'
  refine ExteriorAlgebra.differentiableOn_repr_map bF _ (fun m j ↦ ?_) y S
  have h1 : DifferentiableOn ℂ
      (fun e ↦ LinearMap.prodMap (LinearMap.id : (A → ℂ) →ₗ[ℂ] _) (R e) m) U := by
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply]
    exact (differentiableOn_const _).prodMk (differentiableOn_pi.2 fun h ↦ hR m.2 h)
  exact (LinearMap.toContinuousLinearMap (bF.coord j)).differentiable.comp_differentiableOn h1

end SubstitutionHolomorphy

end AbelianGauge.Extraction

namespace AbelianGauge.Extraction

section ReconstructionSubstitutionHolomorphy

open EuclideanSpace LatticeGauge AffineSignedPerm

variable {L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}

/-- **The generator map of `sub_{Y,B}` is entire in the connection** ([NL1,
eq:rg-step-local-substitution]): along a holomorphically moving complex connection `A`, every
coordinate of `reconstructionSubstitutionMap … (A e) v` is holomorphic, since the reconstruction
rows `T_Y^{(1)}, T_Y^{(2)}` and their barred versions are polynomial in `e^{±iqA}` and the nested
phases. -/
theorem differentiableOn_reconstructionSubstitutionMap_apply
    (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * N')))
    (γ : Fin (2 + 1) → Matrix s s ℂ) (w : Fin (2 + 2) → ℝ) (ρ : ℝ) {sc : ℕ}
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))] (C C' : Matrix s s ℂ)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b μ h q : ℝ)
    {A : E → CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ}
    (hA : ∀ c, DifferentiableOn ℂ (fun e ↦ A e c) U)
    (v : FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2 → ℂ)
    (j : FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2) :
    DifferentiableOn ℂ (fun e ↦ reconstructionSubstitutionMap (sc := sc) p γ w ρ C C' Y b μ h q
      (A e) v j) U := by
  have hz : ∀ l, DifferentiableOn ℂ (fun e ↦ expLinkC q (A e) l) U :=
    differentiableOn_expLinkC_apply q hA
  have hz' : ∀ l, DifferentiableOn ℂ (fun e ↦ expLinkC q (-A e) l) U :=
    differentiableOn_expLinkC_apply q (A := fun e ↦ -A e) fun c ↦ (hA c).neg
  have hψ : ∀ x, DifferentiableOn ℂ (fun e ↦ (nestedPhase p q (A e) x : ℂ)) U := fun x ↦
    differentiableOn_coe_expPhaseC_apply q _ hA (x, 1)
  have hψ' : ∀ x, DifferentiableOn ℂ (fun e ↦ (nestedPhase p q (-A e) x : ℂ)) U := fun x ↦
    differentiableOn_coe_expPhaseC_apply q _ (A := fun e ↦ -A e) (fun c ↦ (hA c).neg) (x, 1)
  unfold reconstructionSubstitutionMap localSubstitutionMap
  refine ExteriorAlgebra.differentiableOn_pairMap_apply (fun i i' ↦ ?_) (fun i i' ↦ ?_) v j
  · exact ExteriorAlgebra.differentiableOn_substRows_apply _
      (differentiableOn_substitutionRows_apply p
        (differentiableOn_reconstructionInC_apply p γ w ρ _ Y _ b μ hz
          (fun e _ l ↦ expLinkC_ne_zero q _ l) hψ)
        (differentiableOn_reconstructionOutC_apply p γ w ρ _ Y _ b h hψ)) i i'
  · exact ExteriorAlgebra.differentiableOn_substRows_apply _
      (differentiableOn_substitutionRows_apply p
        (differentiableOn_barRow_apply C C' (differentiableOn_reconstructionInC_apply p γ w ρ _ Y
          _ b μ hz' (fun e _ l ↦ expLinkC_ne_zero q _ l) hψ'))
        (differentiableOn_barRow_apply C C'
          (differentiableOn_reconstructionOutC_apply p γ w ρ _ Y _ b h hψ'))) i i'

end ReconstructionSubstitutionHolomorphy

end AbelianGauge.Extraction

namespace AbelianGauge

section ChamberSubstitutionHolomorphy

open Matrix LatticeGauge LatticeGauge.Abelian CubicalCell AffineSignedPerm Extraction

variable {L k N' K sc : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N'))) (q : ℝ)

/-- **The premise `hsub` of `differentiableOn_repr_chamberFiniteActivity`** (the substitutions
`sub_{Y,B}` are entire in the connection pair, [NL1, eq:rg-step-local-substitution] at
`B = 𝒜 + 𝒞`): in any basis of the generators of the second localization, the coefficients of
`sub_{Y,B}` on every basis monomial are holomorphic in `ζ = (𝒜, 𝒞)` on every set `U`
(`differentiableOn_reconstructionSubstitutionMap_apply` along the linear map
`ζ ↦ 𝒜 + 𝒞`, `ExteriorAlgebra.differentiableOn_repr_map_prodMap_id`). -/
theorem differentiableOn_repr_chamberSubstitution
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] {I : Type*} [Finite I]
    [LinearOrder I]
    (bF : Module.Basis I ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (V V' : Matrix s s ℂ) (bT μT hT : ℝ)
    (U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)))
    (Y'' : Finset (Fin 3 → ZMod K)) (T S : Finset I) :
    DifferentiableOn ℂ (fun ζ ↦ bF.ExteriorAlgebra.repr
      ((ExteriorAlgebra.map (LinearMap.prodMap
        (LinearMap.id : ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _))
        (reconstructionSubstitutionMap p γ w ρ V V' {x | cubeIndex sc K x ∈ Y''} bT μT hT q
          (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))))).toLinearMap
        (bF.ExteriorAlgebra T)) S) U := by
  have hA : ∀ c, DifferentiableOn ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ↦
        (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) U := fun c ↦ by
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ)
      (LatticeLink.equivCubicalCell.symm c)).comp (ContinuousLinearMap.fst ℂ _ _ +
        ContinuousLinearMap.snd ℂ _ _)).differentiable.differentiableOn
  exact ExteriorAlgebra.differentiableOn_repr_map_prodMap_id bF
    (fun v j ↦ differentiableOn_reconstructionSubstitutionMap_apply p γ w ρ V V' _ bT μT hT q hA
      v j) _ S

end ChamberSubstitutionHolomorphy

end AbelianGauge
