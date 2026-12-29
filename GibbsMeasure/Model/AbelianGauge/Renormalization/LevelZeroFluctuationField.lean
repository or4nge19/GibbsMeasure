/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroFamilies
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedSecondActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SharpRows
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ShiftDifference
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge

/-!
# The level-zero fluctuation field

QED3.tex 31a47c5 l.11376–11393 at `k = 0`: the fluctuation field
`W_0^#(s'', B) = H_0^#(s'', B) (Γ_0(s'', B) W, W̄)` of the second localization, with the
level-zero families of eq:local-level-zero-families (`levelZeroDiagonal`, `levelZeroCovariance`,
`Model/ChamberDirac/LevelZeroFamilies`) in place of `H_k`, `Γ_k`:

  `W_0^# = (H_0 Γ_0 W, δ_{α,B} H_0 Γ_0 W; H̄_0 W̄, δ_{α,-B} H̄_0 W̄)`,   `H̄_0 = H_0`

(`H̄_k(s'', B) = C⁻¹ H_k(s'', -B) C`, l.11384, and `H_0` is independent of `B` and scalar in the
spin: `AffineSignedPerm.one_kronecker_mul_levelZeroDiagonal_mul_one_kronecker`). At level zero the
fluctuation generators `W` live on the chamber spinors (`192` components per photon site, weight
`w_W = √48`, l.11399) and there are no unit labels `Ψ` (l.11559), so the columns are the activity
legs `ActivityLeg` (ordinary legs and Hölder pairs); the Hölder weights are `d_X^α`,
`d_X = max(|c - c'|_∞, η_0)`, `η_0 = 1`. `Γ_0` is at the link field `e^{iqB}` and the phases
`e^{iqτB}` of `P_L(B)`.

* `levelZeroFluctuationField`, `barLevelZeroFluctuationField`: `W_0^#`, `W̄_0^#` as the matrices
  of `ExteriorAlgebra.pairMap`.
* `differentiable_levelZeroFluctuationField_apply`,
  `differentiable_barLevelZeroFluctuationField_apply`: entire in `s''`.
* `differentiableOn_levelZeroFluctuationField_comp_of_analyticOnNhd`,
  `differentiableOn_barLevelZeroFluctuationField_comp`: along a holomorphic map `g` whose cell
  connections lie where the entries of `Γ_0(s'')` are analytic, the entries are holomorphic (the
  barred field reads `g` only through the entire transports `U_{-g}`).
* `differentiableOn_repr_fluctuationShift_levelZeroFluctuationField_of_analyticOnNhd`: the
  coefficients of the shift `ψ^# ↦ ψ^# + W_0^#(t, 𝒜 + 𝒞)` are holomorphic in the connection pair
  (the `k = 0` form of
  `differentiableOn_repr_fluctuationShift_weakenedFluctuationField_of_analyticOnNhd`, the premise
  `hshift` of the finite activity; reduction to the analyticity of `Γ_0`).
* `AffineSignedPerm.levelZeroCovariance_apply_eq_zero_of_col`: the column of `Γ_0(t)` at `y`
  vanishes at every row when every corner whose cutoff is nonzero at `y` has an inactive cube in
  `X'_k` (FBM1's column assertion for the polymer propagators, at `k = 0`).
* `levelZeroFluctuationField_apply_eq_zero`, `barLevelZeroFluctuationField_apply_eq_zero`: at
  parameters vanishing off `Y`, the entries of `W_0^#`, `W̄_0^#` at every leg and at a chamber mode
  whose `M`-cube is not in `Y` vanish (the premise `hW` of
  `localize_secondFamily_mem_localSubalgebra` at `k = 0`; the modes are the columns of
  `H_0(t) Γ_0(t)`, resp. of the diagonal `H_0(t)`).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5), l.11376–11408.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm

namespace AffineSignedPerm

/-- **The columns of the level-zero covariance vanish off the active cubes** (FBM1
`prop:weakened-polymer-propagators`, "the corresponding assertion holds for columns", at `k = 0`;
the level-zero form of `weakenedSum_perturbedPolymerKernelSym_apply_eq_zero_of_col`; home:
`LevelZeroFamilies`, which does not import the left support lemma): if every corner `k` whose
cutoff is nonzero at the column `y` has a cube `c ∈ X'_k` with `t c = 0`, the column `y` of
`Γ_0(t) = ∑_Z t^Z S_{0,0}^{sy}(Z)` vanishes at every row (the last cutoff of a right walk, the
first of a left walk, `exists_cosCubePartition_ne_zero_of_polymerKernel(Left)_apply_ne_zero`). -/
theorem levelZeroCovariance_apply_eq_zero_of_col {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
    [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*} [DecidableEq B]
    (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (sc : ℕ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {κ' : Type*} [Fintype κ']
    [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (t : κ' → ℂ)
    (x y : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (h : ∀ k, cosCubePartition sc k y.1.1 ≠ 0 → ∃ c ∈ X' k, t c = 0) :
    levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' t x y = 0 := by
  refine weakenedSum_apply_eq_zero _ t x y fun Z hZ ↦ ?_
  have hcol : ∃ k, X' k ⊆ Z ∧ cosCubePartition sc k y.1.1 ≠ 0 := by
    by_cases h₁ : levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' Z 0 x y = 0
    · have h₂ : levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL X' Z 0 x y ≠ 0 := fun h₂ ↦
        hZ (by simp [levelZeroPolymerKernelSym, h₁, h₂])
      exact (exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero (sc := sc)
        (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
          (levelZeroLocalOperatorLeft γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL 0 k))
        (A := levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0) X' Z
          h₂).2
    · exact (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero (sc := sc)
        (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
          (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL 0 k))
        (A := levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL 0) X' Z
          h₁).2
  obtain ⟨k, hkZ, hk⟩ := hcol
  obtain ⟨c, hc, htc⟩ := h k hk
  exact ⟨c, hkZ hc, htc⟩

end AffineSignedPerm

namespace AbelianGauge

open Extraction

section LevelZeroField

variable {N K sc : ℕ} [NeZero N] [NeZero K] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

/-- **The level-zero fluctuation field** `W_0^#(s'', B)` (QED3.tex 31a47c5 l.11389–11393 at
`k = 0`): the matrix `evalMatrix (H_0(s'') Γ_0(s'', B)) δ_{α,B}` of `pairMap`, whose column at an
ordinary leg is the row of `H_0(s'') Γ_0(s'', B)` there and at a Hölder pair its quotient with the
transport `U_B` and the weight `d_X^α`, `d_X = max(|c - c'|_∞, 1)`. -/
def levelZeroFluctuationField (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (s'' : (Fin 3 → ZMod K) → ℂ) : Matrix (ChamberSite N × s) (ActivityLeg N sc s) ℂ :=
  evalMatrix (levelZeroDiagonal sc K L s'' *
      levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours s'')
    (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
      (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1))

/-- **The barred level-zero fluctuation field** `W̄_0^#(s'', B) = H̄_0^#(s'', B)` (QED3.tex 31a47c5
l.11389–11393 at `k = 0`, `Γ̃_0 (W, W̄) = (Γ_0 W, W̄)`): `evalMatrix H_0(s'') δ_{α,-B}`, since
`H̄_0 = H_0` (`one_kronecker_mul_levelZeroDiagonal_mul_one_kronecker`). -/
def barLevelZeroFluctuationField (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (s'' : (Fin 3 → ZMod K) → ℂ) : Matrix (ChamberSite N × s) (ActivityLeg N sc s) ℂ :=
  evalMatrix (levelZeroDiagonal (s := s) sc K L s'')
    (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
      (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1))

/-- **The level-zero fluctuation field is entire in `s''`.** -/
theorem differentiable_levelZeroFluctuationField_apply
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (k : ChamberSite N × s)
    (i : ActivityLeg N sc s) :
    Differentiable ℂ fun s'' : (Fin 3 → ZMod K) → ℂ ↦
      levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L Bl s'' k i := by
  refine differentiable_evalMatrix_apply _ (fun x k' ↦ ?_) k i
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun j _ ↦
    (differentiable_levelZeroDiagonal_apply (n := 2) sc K L x j).mul
      (differentiable_levelZeroCovariance_apply (n := 2) γ w ρ p β ℓ _ Γ bL sc _ _ _ j k')

/-- **The barred level-zero fluctuation field is entire in `s''`.** -/
theorem differentiable_barLevelZeroFluctuationField_apply
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (k : ChamberSite N × s)
    (i : ActivityLeg N sc s) :
    Differentiable ℂ fun s'' : (Fin 3 → ZMod K) → ℂ ↦
      barLevelZeroFluctuationField (s := s) q α L Bl s'' k i :=
  differentiable_evalMatrix_apply _
    (fun x k' ↦ differentiable_levelZeroDiagonal_apply (n := 2) sc K L x k') k i

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {g : D → LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} {Ω : Set D}

/-- **The level-zero fluctuation field along a holomorphic map**: if the entries of
`Γ_0(s'')` at the link field `e^{iqA'}` and the phases `e^{iqτA'}` are analytic on `W` and the cell
connections of `g` lie in `W` on `Ω`, the entries of `W_0^#(s'', g)` are holomorphic on `Ω` (the
diagonal factor does not depend on the connection; the Hölder rows through the entire transports
`U_g`). -/
theorem differentiableOn_levelZeroFluctuationField_comp_of_analyticOnNhd
    (s'' : (Fin 3 → ZMod K) → ℂ) {W : Set (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ)}
    (hCov : ∀ y y' : ChamberSite N × s, AnalyticOnNhd ℂ (fun A' ↦ levelZeroCovariance γ w ρ p β ℓ
      (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A') (expPhaseC q τ A') cubeNeighbours s'' y y') W)
    (hg : Differentiable ℂ g)
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (k : ChamberSite N × s) (i : ActivityLeg N sc s) :
    DifferentiableOn ℂ (fun ζ ↦
      levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L (g ζ) s'' k i) Ω := by
  have hgc : Differentiable ℂ fun ζ (c : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1) ↦
      g ζ (LatticeLink.equivCubicalCell.symm c) :=
    differentiable_pi.2 fun c ↦ differentiable_pi.1 hg _
  have hG : ∀ y y', DifferentiableOn ℂ (fun ζ ↦ levelZeroCovariance γ w ρ p β ℓ
      (m + ρ / 2 * ∑ i, w i) Γ bL sc
      (expLinkC q fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours s''
        y y') Ω :=
    fun y y' ζ hζ ↦ by
      have h := (hCov y y' _ (hΩ ζ hζ)).differentiableAt.comp ζ (hgc ζ)
      exact h.differentiableWithinAt
  have hP : ∀ (x k' : ChamberSite N × s), DifferentiableOn ℂ (fun ζ ↦
      (levelZeroDiagonal (n := 2) (N := N) (s := s) sc K L s'' * levelZeroCovariance γ w ρ p β ℓ
        (m + ρ / 2 * ∑ i, w i) Γ bL sc
        (expLinkC q fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ g ζ (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours s'')
        x k') Ω :=
    fun x k' ↦ by
      simp only [Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_const _).mul (hG j k')
  exact differentiableOn_evalMatrix_holderQuotient_apply
    (U := fun ζ (x : HolderPair N sc) ↦ pairTransport q (g ζ) x.1.1.1 x.1.2.1)
    (fun x ↦ (((differentiable_pairTransport q x.1.1.1 x.1.2.1).comp hg :
      Differentiable ℂ fun ζ ↦ pairTransport q (g ζ) x.1.1.1 x.1.2.1)).differentiableOn) hP k i

omit [NeZero K] in
/-- **The barred level-zero fluctuation field along a holomorphic map**: `H̄_0(s'') = H_0(s'')`
does not read the connection, so the entries of `W̄_0^#(s'', g)` are holomorphic wherever `g` is
(the entire transports `U_{-g}`). -/
theorem differentiableOn_barLevelZeroFluctuationField_comp (s'' : (Fin 3 → ZMod K) → ℂ)
    (hg : Differentiable ℂ g) (k : ChamberSite N × s) (i : ActivityLeg N sc s) :
    DifferentiableOn ℂ (fun ζ ↦ barLevelZeroFluctuationField (s := s) q α L (g ζ) s'' k i) Ω := by
  unfold barLevelZeroFluctuationField
  exact differentiableOn_evalMatrix_holderQuotient_apply
    (H := fun _ ↦ levelZeroDiagonal (n := 2) (N := N) (s := s) sc K L s'')
    (U := fun ζ (x : HolderPair N sc) ↦ pairTransport q (-g ζ) x.1.1.1 x.1.2.1)
    (fun x ↦ (((differentiable_pairTransport q x.1.1.1 x.1.2.1).comp hg.neg :
      Differentiable ℂ fun ζ ↦ pairTransport q (-g ζ) x.1.1.1 x.1.2.1)).differentiableOn)
    (fun _ _ ↦ differentiableOn_const _) k i

/-- **The premise `hshift` at level zero** (the `k = 0` form of
`differentiableOn_repr_fluctuationShift_weakenedFluctuationField_of_analyticOnNhd`; the
analyticity in the connection variables of prop:rgnl-finite-locality, QED3.tex 31a47c5
l.11589–11590, reduced to the analyticity of the entries of `Γ_0(t)` on `W`): on a set `Ω` of
pairs `ζ = (𝒜, 𝒞)` whose total connection `𝒜 + 𝒞` has its cell connection in `W`, the
coefficients of `ψ^# ↦ ψ^# + W_0^#(t, 𝒜 + 𝒞)`, `ψ̄^# ↦ ψ̄^# + W̄_0^#(t, 𝒜 + 𝒞)` on the basis
monomials of any basis `bF` of the generators are holomorphic on `Ω`. -/
theorem differentiableOn_repr_fluctuationShift_levelZeroFluctuationField_of_analyticOnNhd
    [LinearOrder (ActivityLeg N sc s)] [LinearOrder (ChamberSite N × s)]
    (t : (Fin 3 → ZMod K) → ℂ) {W : Set (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ)}
    (hCov : ∀ y y' : ChamberSite N × s, AnalyticOnNhd ℂ (fun A' ↦ levelZeroCovariance γ w ρ p β ℓ
      (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A') (expPhaseC q τ A') cubeNeighbours t y y') W)
    {I : Type*} [Finite I] [LinearOrder I]
    (bF : Module.Basis I ℂ (((ChamberSite N × s) ×ₗ Fin 2 → ℂ) ×
      (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)))
    {Ω : Set ((LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))}
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (T S : Finset I) :
    DifferentiableOn ℂ (fun ζ ↦ bF.ExteriorAlgebra.repr
      ((fluctuationShift (pairMap
        (levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2) t)
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ.1 + ζ.2) t))).toLinearMap
          (bF.ExteriorAlgebra T)) S) Ω := by
  have hg : Differentiable ℂ fun ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ↦ ζ.1 + ζ.2 :=
    differentiable_fst.add differentiable_snd
  have hW := differentiableOn_levelZeroFluctuationField_comp_of_analyticOnNhd γ w ρ p β ℓ m Γ bL
    τ q α L t hCov hg hΩ
  have hWb := differentiableOn_barLevelZeroFluctuationField_comp (s := s) (sc := sc) (Ω := Ω) q α
    L t hg
  simp only [fluctuationShift, AlgHom.toLinearMap_apply]
  refine ExteriorAlgebra.differentiableOn_repr_map bF _ (fun mv j ↦ ?_) _ S
  have h2 : DifferentiableOn ℂ (fun ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ↦ pairMap
        (levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2) t)
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ.1 + ζ.2) t) mv.2) Ω :=
    differentiableOn_pi.2 fun q' ↦ differentiableOn_pairMap_apply hW hWb mv.2 q'
  have h1 := (differentiableOn_const mv).add (h2.prodMk (differentiableOn_const 0))
  exact (LinearMap.toContinuousLinearMap (bF.coord j)).differentiable.comp_differentiableOn h1

/-- **The unbarred half of `hW` at level zero** (QED3.tex 31a47c5 prop:rgnl-finite-locality,
l.11585–11586, "fluctuation generators only at unit indices in `Y`", at `k = 0`, where the
fluctuation generators are the chamber spinors): on the `M`-cubes `(ℤ/K)³`, `sc K = N`, at
parameters `t` vanishing off `Y`, the entries of `W_0^#(t, B) = evalMatrix (H_0(t) Γ_0(t)) δ` at
every leg and at a chamber mode `v` whose cube `cubeIndex sc K v` is not in `Y` vanish: the column
`v` of `Γ_0(t)` vanishes (`levelZeroCovariance_apply_eq_zero_of_col`, the cube of `v` lies in
`□_k^{~1}` for every corner `k` with `h_k(v) ≠ 0`). -/
theorem levelZeroFluctuationField_apply_eq_zero (hn : sc * K = N) (hsc : 0 < sc)
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (Y : Finset (Fin 3 → ZMod K))
    (t : (Fin 3 → ZMod K) → ℂ) (ht : ∀ c ∉ Y, t c = 0) (v : ChamberSite N × s)
    (hv : cubeIndex sc K v.1.1 ∉ Y) (g : ActivityLeg N sc s) :
    levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L Bl t v g = 0 := by
  have hcol : ∀ x, levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
      (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours t x v = 0 :=
    fun x ↦ levelZeroCovariance_apply_eq_zero_of_col γ w ρ p β ℓ _ Γ bL sc _ _ cubeNeighbours t x
      v fun _ hk ↦ ⟨_, cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk, ht _ hv⟩
  have h0 : ∀ x : ChamberSite N × s, (levelZeroDiagonal (n := 2) (N := N) (s := s) sc K L t *
      levelZeroCovariance γ w ρ p β ℓ
      (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours t) x v = 0 :=
    fun x ↦ by
      rw [Matrix.mul_apply]
      exact sum_eq_zero fun j _ ↦ by rw [hcol j, mul_zero]
  rcases g with x | x
  · exact h0 x
  · rw [levelZeroFluctuationField, evalMatrix_apply_inr]
    exact sum_eq_zero fun x _ ↦ by rw [h0 x, mul_zero]

omit [NeZero K] in
/-- **The barred half of `hW` at level zero**: at parameters `t` vanishing off `Y`, the entries of
`W̄_0^#(t, B) = evalMatrix H_0(t) δ̄` at every leg and at a chamber mode `v` whose cube is not in
`Y` vanish, since `H_0(t)` is diagonal and the cube of `v` meets `K_v`
(`cubeIndex_mem_levelZeroCubes`, `levelZeroDiagonal_apply_eq_zero`). -/
theorem barLevelZeroFluctuationField_apply_eq_zero
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (Y : Finset (Fin 3 → ZMod K))
    (t : (Fin 3 → ZMod K) → ℂ) (ht : ∀ c ∉ Y, t c = 0) (v : ChamberSite N × s)
    (hv : cubeIndex sc K v.1.1 ∉ Y) (g : ActivityLeg N sc s) :
    barLevelZeroFluctuationField (s := s) q α L Bl t v g = 0 := by
  have h0 : ∀ x, levelZeroDiagonal (s := s) sc K L t x v = 0 := fun x ↦ by
    by_cases hx : x = v
    · subst hx
      exact levelZeroDiagonal_apply_eq_zero (cubeIndex_mem_levelZeroCubes sc K L _) (ht _ hv) _
    · rw [levelZeroDiagonal, diagonal_apply_ne _ hx]
  rcases g with x | x
  · exact h0 x
  · rw [barLevelZeroFluctuationField, evalMatrix_apply_inr]
    exact sum_eq_zero fun x _ ↦ by rw [h0 x, mul_zero]

end LevelZeroField

end AbelianGauge
