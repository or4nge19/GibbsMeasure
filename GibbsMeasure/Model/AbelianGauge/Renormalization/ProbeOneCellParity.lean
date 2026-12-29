/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSymmetry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OperatorSymmetry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SeamWalkGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepFirstVertex
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.ChamberDirac.DeterminantQuotient
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationRecovery
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivitySpace
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsBar

/-!
# The free coarse log `g_D^0` is even: charge conjugation at the antiperiodic seam

QED3.tex 31a47c5 prop:interacting-one-cell l.18197–18202: `ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`
"is even"; `g_D^θ(t) = tr log (1 + D_*(c_θ)⁻¹ [D_*(c_θ + t ĉ_c) - D_*(c_θ)])`
(eq:interacting-free-coarse-log l.18169–18172), `c_0 = 0` (the harmonic twist, l.14040–14042), the
antiperiodic boundary character (l.948–949) carried by the seam connection `A_χ`. The print
argues through `N₀ = e^{ℓ₀}` and the fine determinant (l.18343–18346); here the coarse operator's
own charge conjugation is used, term by term in the trace series.

* `AffineSignedPerm.tsum_trace_log_coarseOperatorC_inv_eq`: at a base point whose link field and
  phases are their own inverses, the trace-log series at the inverse link field and phases equals
  the one at the link field and phases (`coarseOperatorC_inv_eq`, termwise).
* `linkPhaseC_chamberSeamField_inv`, `linkPhaseC_neg_mul_add_chamberSeamField`: the link field of
  `A_χ` is its own inverse when `χ² = 1`, so that of `-t B + A_χ` is the inverse of that of
  `t B + A_χ`.
* `chamberSitePhase_add`, `chamberSitePhase_neg_mul_add_chamberSeamField`: the block phases are
  multiplicative (and odd, `chamberSitePhase_neg`), and those of `A_χ` are one.
* `coarseOperatorC_neg_mul_add_chamberSeamField`: THE SIMILARITY at the seam,
  `D(-t) = (1 ⊗ V) D(t)ᵀ (1 ⊗ V')` with `D(t) = D_k(t ĉ + A_χ)`: the premise `hD` of
  `Matrix.tsum_trace_log_neg_eq_of_transpose`, derived.
* `tsum_trace_log_coarseOperatorC_chamberSeamField_neg_mul`,
  `tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField_neg_mul`: `g_D^0` is even, at any
  spin data with a charge conjugation and balanced weights, and at the chamber data with no
  premise but `χ² = 1`.
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph EuclideanSpace CubicalCochain
open scoped Kronecker Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) (η b μ : ℝ)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

include hw in
/-- **The trace-log series of the coarse operator is invariant under the charge conjugation**
(the matrix step of the evenness of `g_D^0`, QED3.tex 31a47c5 eq:interacting-free-coarse-log
l.18169–18172 with prop:interacting-one-cell l.18200–18202): for a charge conjugation matrix `V`
(`V V' = 1`, `V (-γ_νᵀ) V' = γ_ν`), balanced weights, blocks of a common size, and a base point
`(z₀, ψ₀)` with `z₀⁻¹ = z₀`, `ψ₀⁻¹ = ψ₀`, the series
`∑_i (-1)^{i+1} tr ((D(z₀, ψ₀)⁻¹ (D(z, ψ) - D(z₀, ψ₀)))^i) / i` takes the same value at
`(z⁻¹, ψ⁻¹)` and at `(z, ψ)`, term by term (no summability is needed). -/
theorem tsum_trace_log_coarseOperatorC_inv_eq (hη : η ≠ 0) {V V' : Matrix s s ℂ}
    (hV : V * V' = 1) (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N)
    {z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ₀ : X → ℂˣ} (hz₀ : z₀⁻¹ = z₀)
    (hψ₀ : ψ₀⁻¹ = ψ₀) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) :
    ∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)⁻¹ *
        (coarseOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹ - coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)) ^
          i).trace / i =
      ∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)⁻¹ *
        (coarseOperatorC p γ w ρ β η b μ z ψ - coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)) ^
          i).trace / i := by
  have hU : ((1 : Matrix B B ℂ) ⊗ₖ V) * ((1 : Matrix B B ℂ) ⊗ₖ V') = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hV, Matrix.one_kronecker_one]
  have h₀ : coarseOperatorC p γ w ρ β η b μ z₀ ψ₀ =
      ((1 : Matrix B B ℂ) ⊗ₖ V) * (coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)ᵀ *
        ((1 : Matrix B B ℂ) ⊗ₖ V') := by
    have h := coarseOperatorC_inv_eq p γ w ρ β η b μ hw z₀ ψ₀ hη hV hγV hN0 hN
    rwa [hz₀, hψ₀] at h
  have h₂ := coarseOperatorC_inv_eq p γ w ρ β η b μ hw z ψ hη hV hγV hN0 hN
  refine tsum_congr fun i ↦ ?_
  rw [Matrix.trace_pow_inv_mul_sub_eq_of_transpose hU h₀ h₂ i]

end AffineSignedPerm

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section Seam

/-- **The link field of the seam connection is its own inverse** when the character squares to
one (`χ_ν = e^{i q α_χ{ν}} = ±1`; the antiperiodic character of QED3.tex 31a47c5 l.948–949):
`(e^{i q A_χ})⁻¹ = e^{i q A_χ}`. -/
theorem linkPhaseC_chamberSeamField_inv {T : ℕ} (q : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) :
    (linkPhaseC q (chamberSeamField T αχ))⁻¹ = linkPhaseC q (chamberSeamField T αχ) := by
  funext c
  have hsq : linkPhaseC q (chamberSeamField T αχ) c *
      linkPhaseC q (chamberSeamField T αχ) c = 1 := by
    simp only [linkPhaseC, chamberSeamField, Equiv.apply_symm_apply, CubicalCochain.seam_apply]
    split_ifs with h
    · rw [← sq]
      exact hχ _
    · simp
  rw [Pi.inv_apply, inv_eq_of_mul_eq_one_right hsq]

/-- **The link field at the reversed probe on the seam is the inverse link field** (QED3.tex
31a47c5 l.15901–15906, the charge conjugation `B ↦ -B`, at the background `A_χ` of a character
with `χ² = 1`): `e^{i q (-t B + A_χ)} = (e^{i q (t B + A_χ)})⁻¹`. -/
theorem linkPhaseC_neg_mul_add_chamberSeamField {T : ℕ} (q : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (t : ℂ) :
    linkPhaseC q ((fun l ↦ -t * B l) + chamberSeamField T αχ) =
      (linkPhaseC q ((fun l ↦ t * B l) + chamberSeamField T αχ))⁻¹ := by
  have hneg : (fun l ↦ -t * B l) = -fun l ↦ t * B l := by
    funext l
    simp only [Pi.neg_apply, neg_mul]
  rw [linkPhaseC_add, linkPhaseC_add, hneg, linkPhaseC_neg, mul_inv,
    linkPhaseC_chamberSeamField_inv q hχ]

/-- **The block phases are multiplicative**: `e^{i q τ_k (B + A)} = e^{i q τ_k B} e^{i q τ_k A}`
(`τ_k` is complex linear). -/
theorem chamberSitePhase_add (L k : ℕ) {T : ℕ} (q : ℝ)
    (B A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberSitePhase L k q (B + A) = chamberSitePhase L k q B * chamberSitePhase L k q A := by
  funext x
  refine Units.ext ?_
  simp only [chamberSitePhase, Pi.mul_apply, Units.val_mul, coe_expPhaseC, ← Complex.exp_add]
  congr 1
  have h : (fun c ↦ (B + A) (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) +
        fun c ↦ A (LatticeLink.equivCubicalCell.symm c) := rfl
  rw [h, map_add]
  simp only [Pi.add_apply]
  ring

/-- **The block phases at the reversed probe on the seam are the inverse phases**: for
`L^k ∣ T` and every real character, `e^{i q τ_k (-t B + A_χ)} = (e^{i q τ_k (t B + A_χ)})⁻¹`
(the block phases of `A_χ` are one, `chamberSitePhase_chamberSeamField`). -/
theorem chamberSitePhase_neg_mul_add_chamberSeamField (L : ℕ) [NeZero L] (k : ℕ) {T : ℕ}
    [NeZero T] (hT : L ^ k ∣ T) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (t : ℂ) :
    chamberSitePhase L k q ((fun l ↦ -t * B l) + chamberSeamField T αχ) =
      (chamberSitePhase L k q ((fun l ↦ t * B l) + chamberSeamField T αχ))⁻¹ := by
  have hneg : (fun l ↦ -t * B l) = -fun l ↦ t * B l := by
    funext l
    simp only [Pi.neg_apply, neg_mul]
  rw [chamberSitePhase_add, chamberSitePhase_add, chamberSitePhase_chamberSeamField L k hT q αχ,
    mul_one, mul_one, hneg, chamberSitePhase_neg]

end Seam

section Parity

/-- **The coarse charge-conjugation similarity at the antiperiodic seam, derived** (QED3.tex
31a47c5 l.15901–15906 at the coarse operator; the premise `hD` of
`Matrix.tsum_trace_log_neg_eq_of_transpose` at `D(t) = D_k(t ĉ + A_χ)`). The frame, said first:
the background is the seam `A_χ` of a character with `χ² = 1` (the antiperiodic one of
l.948–949, or the periodic one), the coarse data of
`analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add` (level `k`, `(ℤ/T)³`, `T = L^k N'`, any
regulator, mass and charge), any complex probe `B`, and
spin data with a charge conjugation `V` (`V V' = 1`, `V (-γ_νᵀ) V' = γ_ν`) and balanced weights
(both hold at the chamber data). Then `D(-t) = (1 ⊗ V) D(t)ᵀ (1 ⊗ V')` for every complex `t`. -/
theorem coarseOperatorC_neg_mul_add_chamberSeamField {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (k : ℕ)
    {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N') (μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν)
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) (t : ℂ) :
    coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q ((fun l ↦ -t * B l) + chamberSeamField T αχ))
        (chamberSitePhase L k q ((fun l ↦ -t * B l) + chamberSeamField T αχ)) =
      ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ V) *
        (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q ((fun l ↦ t * B l) + chamberSeamField T αχ))
          (chamberSitePhase L k q ((fun l ↦ t * B l) + chamberSeamField T αχ)))ᵀ *
        ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ V') := by
  have hLk : L ^ k ∣ T := ⟨N', hT⟩
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have hN : ∀ e, #{v : (Fin 3 → ZMod T) × SignedPerm (Fin (2 + 1)) |
      torusBlockIndex (L ^ k) N' (siteCast hT v.1) = e} =
        (L ^ k) ^ 3 * Fintype.card (SignedPerm (Fin (2 + 1))) := fun e ↦
    card_filter_chamber_eq (n := 2)
      (fun x : Fin 3 → ZMod T ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
      (card_filter_torusBlockIndex_siteCast (L ^ k) hT) e
  have hN0 : (L ^ k) ^ 3 * Fintype.card (SignedPerm (Fin (2 + 1))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (NeZero.ne L))) Fintype.card_ne_zero
  rw [linkPhaseC_neg_mul_add_chamberSeamField q hχ, chamberSitePhase_neg_mul_add_chamberSeamField
    L k hLk q αχ]
  exact coarseOperatorC_inv_eq (n := 2) (ZMod.torusCast T) γ w ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μ hw _ _ hη hV hγV hN0 hN

/-- **`g_D^0` is even** (QED3.tex 31a47c5 prop:interacting-one-cell l.18200–18202, "is even", for
the term `g_D^0` of l.18197; eq:interacting-free-coarse-log l.18169–18172), a THEOREM in the frame
of `coarseOperatorC_neg_mul_add_chamberSeamField`, said first: the seam `A_χ` of a character with
`χ² = 1`, spin data with a charge conjugation and balanced weights, a real probe `ĉ`. At the data
of `analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add` with `C₀ = A_χ`, the trace-log series
`g(t) = ∑_i (-1)^{i+1} tr ((D(A_χ)⁻¹ (D(t ĉ + A_χ) - D(A_χ)))^i) / i` satisfies `g(-t) = g(t)`
for every complex `t`, term by term. The print's route (l.18343–18346) is through `N₀ = e^{ℓ₀}`;
this one needs neither `N₀` nor the convergence of the series (where it does not converge, both
sides are the same `tsum` value). -/
theorem tsum_trace_log_coarseOperatorC_chamberSeamField_neg_mul {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (k : ℕ)
    {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N') (μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν)
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) (t : ℂ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((fun l ↦ -t * (ĉ l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q ((fun l ↦ -t * (ĉ l : ℂ)) + chamberSeamField T αχ))) -
            (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))))) ^ i).trace / i =
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField T αχ))) -
            (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))))) ^ i).trace / i := by
  have hLk : L ^ k ∣ T := ⟨N', hT⟩
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have hN : ∀ e, #{v : (Fin 3 → ZMod T) × SignedPerm (Fin (2 + 1)) |
      torusBlockIndex (L ^ k) N' (siteCast hT v.1) = e} =
        (L ^ k) ^ 3 * Fintype.card (SignedPerm (Fin (2 + 1))) := fun e ↦
    card_filter_chamber_eq (n := 2)
      (fun x : Fin 3 → ZMod T ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
      (card_filter_torusBlockIndex_siteCast (L ^ k) hT) e
  have hN0 : (L ^ k) ^ 3 * Fintype.card (SignedPerm (Fin (2 + 1))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (NeZero.ne L))) Fintype.card_ne_zero
  have hψ₀ : (chamberSitePhase L k q (chamberSeamField T αχ))⁻¹ =
      chamberSitePhase L k q (chamberSeamField T αχ) := by
    rw [chamberSitePhase_chamberSeamField L k hLk q αχ, inv_one]
  rw [linkPhaseC_neg_mul_add_chamberSeamField q hχ, chamberSitePhase_neg_mul_add_chamberSeamField
    L k hLk q αχ]
  exact tsum_trace_log_coarseOperatorC_inv_eq (n := 2) (ZMod.torusCast T) γ w ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μ hw hη hV hγV hN0 hN (linkPhaseC_chamberSeamField_inv q hχ) hψ₀ _ _

/-- **`g_D^0` is even at the chamber data** (QED3.tex 31a47c5 prop:interacting-one-cell
l.18200–18202, "is even", for `g_D^0` of l.18197), a THEOREM whose only premise is the frame,
said first: the seam `A_χ` of a character with `χ² = 1` (the antiperiodic one, l.948–949). The
spin data are FBM1's `γ_μ = diag(σ_μ, -σ_μ)` (l.742–745) with the standard weights
`(6, 6√2, 6√2, 6)`; the charge conjugation is `exists_chargeConjugation_fromBlocks_pauli`
(l.1124) and the balance `sum_smul_bondDirection_standard`. For every level `k`, torus
`T = L^k N'`, regulator, mass, charge and real probe `ĉ`: `g(-t) = g(t)` for every complex `t`,
`g` the trace-log series of `tsum_trace_log_coarseOperatorC_chamberSeamField_neg_mul`. -/
theorem tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField_neg_mul (ρ : ℝ) (L : ℕ)
    [NeZero L] (k : ℕ) {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N') (μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) (t : ℂ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((fun l ↦ -t * (ĉ l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q ((fun l ↦ -t * (ĉ l : ℂ)) + chamberSeamField T αχ))) -
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))))) ^ i).trace / i =
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField T αχ))) -
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))))) ^ i).trace / i := by
  obtain ⟨V, V', _W, _W', hV, hγV, -, -, -, -⟩ := exists_chargeConjugation_fromBlocks_pauli
  exact tsum_trace_log_coarseOperatorC_chamberSeamField_neg_mul chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ L k hT μ q αχ ĉ sum_smul_bondDirection_standard hV hγV hχ t

end Parity

end AbelianGauge
