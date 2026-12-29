/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionLocality
public import GibbsMeasure.Model.ChamberDirac.LevelZeroSmallFieldGain

/-!
# Gauge covariance of the level-zero covariance and fluctuation fields

QED3.tex 31a47c5, the proof of eq:rgnl-gauge-symmetry (l.12320–12354) at `k = 0`: "Telescoping
the gradient along each path gives `U_{B-dΛ}(x, x') = U_B(x, x') exp(-ie(Λ(c') - Λ(c)))`"
(l.12329–12332), "the row of `Γ_k` has the corresponding two-sided gauge covariance. Its
composition with `H_k^#` thus gives the same covariance for `W_k^#`" (l.12344–12347). At `k = 0`
`H_0(s'')` is diagonal and does not read the connection (l.10975), `Γ_0(s'', B)` is the weakened
sum of FBM1's symmetrized level-zero polymer propagators at the link field `e^{iqB}` and the
phases `e^{iqτ₁B}` of `P_L` (eq:local-level-zero-families, l.7757–7767), and the unit site of a
fluctuation generator is the photon site of its chamber spinor.

* `levelZeroPolymerKernelLeft_mul_gaugeLinkField`,
  `levelZeroCovariance_mul_gaugeLinkField`: a gauge `h` of the link field and of the phases
  conjugates the left propagators (through the transpose) and `Γ_0(s'')` by `diag(h)`.
* `levelZeroPolymerKernelLeft_mul_of_block_eq`, `levelZeroCovariance_mul_of_block_eq`: phases
  constant on the blocks of `P_L` are invisible.
* `levelZeroCovariance_sub_gradient`: at the step data, `Γ_0(s'', B - ∇Λ) = D Γ_0(s'', B) D⁻¹`,
  `D = diag(e^{iqΛ})` (the window `3 s + L ≤ N` of the level-zero walk expansion).
* `levelZeroFluctuationField_sub_gradient`, `barLevelZeroFluctuationField_sub_gradient`:
  entrywise `W_0^#(B - ∇Λ) = D⁻¹ W_0^#(B) D_legs` and `W̄_0^#(B - ∇Λ) = D W̄_0^#(B) D_legs⁻¹`,
  `D_legs = diag(e^{iqΛ(legSite)})` on the activity legs (the Hölder rows by
  `pairTransport_sub_gradient_mul_div`: the phase of the first point).
* `gaugeSubst_comp_pairMap_levelZeroFluctuationField_sub_gradient`,
  `map_prodMap_gaugeSubst_fluctuationShift_levelZeroFluctuationField_sub_gradient`: the gauges
  `G^u_Λ` of the fluctuation generators and `G_Λ` of the activity legs intertwine the level-zero
  shift `ψ^# ↦ ψ^# + W_0^#` at `B - ∇Λ` and at `B`.

Homes for a later move (C9-B's files): the generic `AffineSignedPerm` lemmas belong in
`ChamberDirac/LevelZeroGauge`, after `levelZeroPolymerKernel_mul_gaugeLinkField`.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5), l.12320–12354.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace

namespace AffineSignedPerm

section Gauge

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] {B : Type*} [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B)
  (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) (sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
  (h : (Fin (n + 1) → ZMod N) → Circle)

/-- **The level-zero left polymer propagators are gauge covariant**: a gauge `h` of the link field
and of the phases conjugates `S'_{0,y}(Z)` by `diag(h)` (the transpose of the right propagator of
the transposed data at the inverse gauge, `levelZeroPolymerKernelLeft_eq_transpose`,
`levelZeroPolymerKernel_mul_gaugeLinkField`, `transpose_conj_gaugeDiag`). -/
theorem levelZeroPolymerKernelLeft_mul_gaugeLinkField [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    levelZeroPolymerKernelLeft γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc
        (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))
        (fun v ↦ φL v * Circle.toUnits (h v.1)) X' Z y =
      (gaugeDiag (n := n) (s := s) h)ᴴ *
        levelZeroPolymerKernelLeft γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL X' Z y *
        gaugeDiag (n := n) (s := s) h := by
  have hinv : gaugeLinkField (n := n) (ZMod.torusCast N) h⁻¹ =
      (gaugeLinkField (ZMod.torusCast N) h)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← gaugeLinkField_mul, inv_mul_cancel, gaugeLinkField_one])
  have hu : (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))⁻¹ =
      u⁻¹ * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h⁻¹ b : ℂ) := by
    funext b
    simp only [Pi.inv_apply, Pi.mul_apply, mul_inv, hinv, Circle.coe_inv]
  have hφ : (fun v ↦ (φL v * Circle.toUnits (h v.1))⁻¹) =
      fun v ↦ (φL v)⁻¹ * Circle.toUnits (h⁻¹ v.1) := by
    funext v
    rw [mul_inv, Pi.inv_apply, map_inv]
  rw [levelZeroPolymerKernelLeft_eq_transpose, levelZeroPolymerKernelLeft_eq_transpose, hu, hφ,
    levelZeroPolymerKernel_mul_gaugeLinkField (fun μ ↦ -(γ μ)ᵀ) w ρ β ℓ M Γᵀ bL sc u⁻¹
      (fun v ↦ (φL v)⁻¹) h⁻¹ y X' Z, transpose_conj_gaugeDiag, inv_inv]

/-- **The level-zero covariance is gauge covariant**: a gauge `h` of the link field and of the
phases conjugates `Γ_0(t) = ∑_Z t^Z S_{0,0}^{sy}(Z)` by `diag(h)` (both propagators,
`weakenedSum_eq_mul_mul_of_eq`). -/
theorem levelZeroCovariance_mul_gaugeLinkField [NeZero K] {κ' : Type*} [Fintype κ']
    [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (t : κ' → ℂ) :
    levelZeroCovariance γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc
        (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))
        (fun v ↦ φL v * Circle.toUnits (h v.1)) X' t =
      (gaugeDiag (n := n) (s := s) h)ᴴ *
        levelZeroCovariance γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL X' t *
        gaugeDiag (n := n) (s := s) h := by
  unfold levelZeroCovariance
  refine Parametrix.weakenedSum_eq_mul_mul_of_eq (fun Z ↦ ?_) t
  rw [levelZeroPolymerKernelSym, levelZeroPolymerKernelSym,
    levelZeroPolymerKernel_mul_gaugeLinkField, levelZeroPolymerKernelLeft_mul_gaugeLinkField]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

end Gauge

section BlockConst

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ)
  (bL : ℝ) (sc : ℕ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
  (c : (Fin (n + 1) → ZMod N) → ℂˣ)

/-- **The level-zero left polymer propagators ignore phases constant on the blocks** (through the
transpose; `levelZeroPolymerKernel_mul_of_block_eq` at the inverse phases). -/
theorem levelZeroPolymerKernelLeft_mul_of_block_eq [NeZero K] (hβ : IsTorusBlocks ℓ β)
    (hE : 2 * (ℓ * (3 * (sc / ℓ) / 2 + 1)) ≤ N) (hc : ∀ x x', β x = β x' → c x = c x')
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (y : ℝ) :
    levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u (fun v ↦ φL v * c v.1) X' Z y =
      levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL X' Z y := by
  have hφ : (fun v ↦ (φL v * c v.1)⁻¹) = fun v ↦ (φL v)⁻¹ * (c v.1)⁻¹ :=
    funext fun v ↦ mul_inv _ _
  rw [levelZeroPolymerKernelLeft_eq_transpose, levelZeroPolymerKernelLeft_eq_transpose, hφ,
    levelZeroPolymerKernel_mul_of_block_eq (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ bL sc u⁻¹
      (fun v ↦ (φL v)⁻¹) (fun x ↦ (c x)⁻¹) y hβ hE (fun x x' hx ↦ by rw [hc x x' hx]) X' Z]

/-- **The level-zero covariance ignores phases constant on the blocks.** -/
theorem levelZeroCovariance_mul_of_block_eq [NeZero K] (hβ : IsTorusBlocks ℓ β)
    (hE : 2 * (ℓ * (3 * (sc / ℓ) / 2 + 1)) ≤ N) (hc : ∀ x x', β x = β x' → c x = c x')
    {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (t : κ' → ℂ) :
    levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u (fun v ↦ φL v * c v.1) X' t =
      levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' t := by
  unfold levelZeroCovariance
  refine congrArg (weakenedSum · t) (funext fun Z ↦ ?_)
  rw [levelZeroPolymerKernelSym, levelZeroPolymerKernelSym,
    levelZeroPolymerKernel_mul_of_block_eq γ w ρ p β ℓ M Γ bL sc u φL c 0 hβ hE hc X' Z,
    levelZeroPolymerKernelLeft_mul_of_block_eq γ w ρ p β ℓ M Γ bL sc u φL c hβ hE hc X' Z 0]

end BlockConst

end AffineSignedPerm

namespace AbelianGauge

open Extraction

section LevelZeroGauge

variable {L N' K : ℕ} [NeZero L] [NeZero N'] [NeZero K]

/-- **The level-zero covariance at a real gauge, at the step data** ("the row of `Γ_k` has the
corresponding two-sided gauge covariance", QED3.tex 31a47c5 l.12344–12345, at `k = 0`): at the
link field `e^{iqB}`, the phases `e^{iqτ₁B}` of `P_L` (`nestedPhaseMap … L 1 torusLift`) and the
`L`-blocks of the level-zero torus, `Γ_0(t, B - ∇Λ) = D Γ_0(t, B) D⁻¹`, `D = diag(e^{iqΛ})`. The
gauge part is `levelZeroCovariance_mul_gaugeLinkField` at `h = e^{-iqΛ}`
(`expLinkC_sub_gradient`); the telescoped phases carry in addition the value of `Λ` at the centre
of the `L`-block (`expPhaseC_nestedPhaseMap_sub_gradient`), constant on the blocks
(`levelZeroCovariance_mul_of_block_eq`, FBM1's window `3 s + L ≤ N`). -/
theorem levelZeroCovariance_sub_gradient {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (bL : ℝ) {sc : ℕ} (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (q : ℝ)
    (B : LatticeLink (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) → ℂ)
    (Λ : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) → ℝ) {κ' : Type*} [Fintype κ']
    [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (t : κ' → ℂ) :
    levelZeroCovariance γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
        (expLinkC q fun c ↦ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
          (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) fun c ↦
          (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) (LatticeLink.equivCubicalCell.symm c))
        X' t =
      diagonal (fun a : ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
          (Circle.exp (q * Λ a.1.1) : ℂ)) *
        levelZeroCovariance γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) fun c ↦
            B (LatticeLink.equivCubicalCell.symm c)) X' t *
        diagonal (fun a : ((Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
          (Circle.exp (-(q * Λ a.1.1)) : ℂ)) := by
  have hz := expLinkC_sub_gradient (ZMod.torusCast (L ^ 0 * (L * N'))) q B Λ
  have hψ := expPhaseC_nestedPhaseMap_sub_gradient (ZMod.torusCast (L ^ 0 * (L * N'))) L 1
    (ZMod.torusCast_torusLift _) q B Λ
  simp only [ZMod.torusCast_single] at hz hψ
  have hc : ∀ x x' : Fin (n + 1) → ZMod (L ^ 0 * (L * N')),
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) =
        torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x') →
      (Circle.toUnits (Circle.exp (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ 1)
        (blockIndex (L ^ 1) (ZMod.torusLift x))))))))⁻¹ =
      (Circle.toUnits (Circle.exp (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ 1)
        (blockIndex (L ^ 1) (ZMod.torusLift x'))))))))⁻¹ := fun x x' hx ↦ by
    rw [pow_one, blockIndex_torusLift_eq_of_levelZero hx]
  rw [hz, hψ, levelZeroCovariance_mul_of_block_eq γ w ρ (ZMod.torusCast _) _ L M Γ bL sc _ _ _
    isTorusBlocks_levelZero ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3) hc
    X' t, levelZeroCovariance_mul_gaugeLinkField, conjTranspose_gaugeDiag_circleExp]

variable {sc : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL q α : ℝ)

omit [NeZero K] in
/-- **`H_0` is fixed by a diagonal conjugation by unimodular phases** (it is diagonal). -/
theorem diagonal_mul_levelZeroDiagonal_mul_diagonal (Λ : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ)
    (s'' : (Fin 3 → ZMod K) → ℂ) :
    diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦ (Circle.exp (-(q * Λ a.1.1)) : ℂ)) *
        levelZeroDiagonal (s := s) sc K L s'' *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦ (Circle.exp (q * Λ a.1.1) : ℂ)) =
      levelZeroDiagonal (s := s) sc K L s'' := by
  rw [levelZeroDiagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun a ↦ ?_)
  rw [mul_right_comm, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
    Circle.coe_one, one_mul]

/-- **The level-zero fluctuation field at a real gauge** (QED3.tex 31a47c5 l.12333–12347 at
`k = 0`: "its composition with `H_k^#` thus gives the same covariance for `W_k^#`"), at the step
data, entrywise: `W_0^#(B - ∇Λ)(e, g) = e^{-iqΛ(e)} W_0^#(B)(e, g) e^{iqΛ(legSite g)}`. The
ordinary columns are rows of `H_0 Γ_0` (`levelZeroCovariance_sub_gradient`, `H_0` diagonal), the
Hölder columns carry the phase of the first point (`holderQuotient_mul_apply`,
`pairTransport_sub_gradient_mul_div`). -/
theorem levelZeroFluctuationField_sub_gradient (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N'))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (Λ : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (e : ChamberSite (L ^ 0 * (L * N')) × s) (g : ActivityLeg (L ^ 0 * (L * N')) sc s) :
    levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L
        (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'' e g =
      (Circle.exp (-(q * Λ e.1.1)) : ℂ) *
        levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L B s'' e g *
        (Circle.exp (q * Λ (legSite g)) : ℂ) := by
  have hH : ∀ G : Matrix (ChamberSite (L ^ 0 * (L * N')) × s)
      (ChamberSite (L ^ 0 * (L * N')) × s) ℂ,
      levelZeroDiagonal (s := s) sc K L s'' *
        (diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦ (Circle.exp (q * Λ a.1.1) : ℂ)) *
          G * diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
            (Circle.exp (-(q * Λ a.1.1)) : ℂ))) =
      diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦ (Circle.exp (q * Λ a.1.1) : ℂ)) *
        (levelZeroDiagonal (s := s) sc K L s'' * G) *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          (Circle.exp (-(q * Λ a.1.1)) : ℂ)) := fun G ↦ by
    have hc : levelZeroDiagonal (s := s) sc K L s'' *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦ (Circle.exp (q * Λ a.1.1) : ℂ)) =
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦ (Circle.exp (q * Λ a.1.1) : ℂ)) *
          levelZeroDiagonal (s := s) sc K L s'' := by
      rw [levelZeroDiagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun a ↦ mul_comm _ _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc (diagonal _)]
  unfold levelZeroFluctuationField
  rw [levelZeroCovariance_sub_gradient γ w ρ _ Γ bL hdvd hodd hN3 q B Λ, hH]
  rcases g with x | ζ
  · rw [evalMatrix_apply_inl, evalMatrix_apply_inl, mul_diagonal, diagonal_mul]
    simp only [legSite, Sum.elim_inl]
    ring
  rw [evalMatrix, evalMatrix, fromCols_apply_inr, fromCols_apply_inr, transpose_apply,
    transpose_apply, holderQuotient_mul_apply, holderQuotient_mul_apply, mul_diagonal,
    mul_diagonal, diagonal_mul, diagonal_mul]
  have hU := pairTransport_sub_gradient_mul_div q B Λ ζ.1.1.1.1 ζ.1.1.2.1
  have hb : (Circle.exp (q * Λ ζ.1.1.1.1) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [← hU]
  dsimp only [legSite, Sum.elim_inr]
  field_simp

omit [NeZero K] in
/-- **The barred level-zero fluctuation field at a real gauge** ("the barred row has the inverse
phases", QED3.tex 31a47c5 l.12340–12341, at `k = 0`), entrywise:
`W̄_0^#(B - ∇Λ)(e, g) = e^{iqΛ(e)} W̄_0^#(B)(e, g) e^{-iqΛ(legSite g)}` (`H_0` diagonal,
`pairTransport_neg_sub_gradient_mul_div`). -/
theorem barLevelZeroFluctuationField_sub_gradient
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (Λ : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (e : ChamberSite (L ^ 0 * (L * N')) × s) (g : ActivityLeg (L ^ 0 * (L * N')) sc s) :
    barLevelZeroFluctuationField (s := s) (sc := sc) q α L
        (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'' e g =
      (Circle.exp (q * Λ e.1.1) : ℂ) *
        barLevelZeroFluctuationField (s := s) (sc := sc) q α L B s'' e g *
        (Circle.exp (-(q * Λ (legSite g))) : ℂ) := by
  unfold barLevelZeroFluctuationField
  conv_lhs => rw [← diagonal_mul_levelZeroDiagonal_mul_diagonal q Λ s'']
  rcases g with x | ζ
  · rw [evalMatrix_apply_inl, evalMatrix_apply_inl, mul_diagonal, diagonal_mul]
    simp only [legSite, Sum.elim_inl]
    ring
  rw [evalMatrix, evalMatrix, fromCols_apply_inr, fromCols_apply_inr, transpose_apply,
    transpose_apply, holderQuotient_mul_apply, holderQuotient_mul_apply, mul_diagonal,
    mul_diagonal, diagonal_mul, diagonal_mul]
  have hU := pairTransport_neg_sub_gradient_mul_div q B Λ ζ.1.1.1.1 ζ.1.1.2.1
  have hb : (Circle.exp (-(q * Λ ζ.1.1.1.1)) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [← hU]
  dsimp only [legSite, Sum.elim_inr]
  field_simp

/-- **The level-zero fluctuation fields intertwine the gauges** (QED3.tex 31a47c5 l.12345–12347 at
`k = 0`): with the phases `e^{iqΛ}` of the photon sites of the chamber spinors on the fluctuation
generators and those of `legSite` on the activity legs,
`G^u_Λ ∘ (W_0^#, W̄_0^#)(B - ∇Λ) = (W_0^#, W̄_0^#)(B) ∘ G_Λ`. -/
theorem gaugeSubst_comp_pairMap_levelZeroFluctuationField_sub_gradient
    [LinearOrder (ActivityLeg (L ^ 0 * (L * N')) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * N')) × s)] (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N'))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (Λ : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ (ofLex g).1.1.1) Λ ∘ₗ
      pairMap (levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L
          (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'')
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L
          (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'') =
      pairMap (levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L B s'')
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L B s'') ∘ₗ
        gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) Λ := by
  rw [gaugeSubst_barSign_eq_pairMap q (fun e : ChamberSite (L ^ 0 * (L * N')) × s ↦ e.1.1) Λ,
    gaugeSubst_barSign_eq_pairMap q legSite Λ, pairMap_comp_pairMap, pairMap_comp_pairMap]
  congr 1 <;> ext e g <;> simp only [diagonal_mul, mul_diagonal]
  · rw [levelZeroFluctuationField_sub_gradient γ w ρ m Γ bL q α hdvd hodd hN3 B Λ s'' e g,
      ← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, Circle.coe_one, one_mul]
  · rw [barLevelZeroFluctuationField_sub_gradient q α B Λ s'' e g, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul, Circle.exp_neg, Circle.coe_inv]

/-- **The level-zero shift at a real gauge** (the shift `ψ^# ↦ ψ^# + W_0^#` of `F` at `k = 0`,
QED3.tex 31a47c5 l.12345–12347): the product `G^u_Λ × G_Λ` of the gauges of the fluctuation
generators and of the activity legs carries the shift by `W_0^#(B - ∇Λ)` to the shift by
`W_0^#(B)` (`map_prodMap_fluctuationShift`). -/
theorem map_prodMap_gaugeSubst_fluctuationShift_levelZeroFluctuationField_sub_gradient
    [LinearOrder (ActivityLeg (L ^ 0 * (L * N')) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * N')) × s)] (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N'))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (Λ : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (x : ExteriorAlgebra ℂ (((ChamberSite (L ^ 0 * (L * N')) × s) ×ₗ Fin 2 → ℂ) ×
      (ActivityLeg (L ^ 0 * (L * N')) sc s ×ₗ Fin 2 → ℂ))) :
    map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ (ofLex g).1.1.1) Λ).prodMap
        (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) Λ))
      (fluctuationShift (pairMap (levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L
          (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'')
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L
          (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'')) x) =
      fluctuationShift (pairMap (levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L B s'')
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L B s''))
        (map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ (ofLex g).1.1.1) Λ).prodMap
          (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) Λ)) x) :=
  map_prodMap_fluctuationShift
    (gaugeSubst_comp_pairMap_levelZeroFluctuationField_sub_gradient γ w ρ m Γ bL q α hdvd hodd hN3
      B Λ s'') x

end LevelZeroGauge

end AbelianGauge
