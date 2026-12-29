/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellParity

/-!
# The free coarse log `g_D^0` is real on the real axis

QED3.tex 31a47c5 prop:interacting-one-cell l.18200–18202: `ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`
is "real on the real axis"; the print argues through the positivity of the real ratio `N₀(t)`
(l.18347–18349). Here the reality of the free coarse log `g_D` (eq:interacting-free-coarse-log
l.18169–18172) is proved from the coarse operator itself, term by term in the trace series:
reality (`B ↦ B̄`, `coarseOperatorC_conj_eq`) and charge conjugation (`B ↦ -B`,
`coarseOperatorC_inv_eq`) together fix every REAL background, so `conj g(t) = g(t̄)` (a Schwarz
reflection) at every real background connection, with no condition on the character.

* `Matrix.trace_pow_inv_mul_sub_eq_star_of_conjTranspose`: a similarity by `U` (`U U' = 1`) of
  conjugate transposes conjugates the trace powers of the insertion.
* `AffineSignedPerm.coarseOperatorC_conj_inv_eq`: `D((z̄)⁻¹, (ψ̄)⁻¹) = U D(z, ψ)ᴴ U'`.
* `AffineSignedPerm.conj_tsum_trace_log_coarseOperatorC`: the conjugate of the trace-log series
  is the series at the conjugate-inverse link field and phases.
* `linkPhaseC_star`, `coe_chamberSitePhase_star`: the link field and the block phases of `B̄`.
* `conj_tsum_trace_log_coarseOperatorC_mul_add`: at every real background `C₀` and real probe,
  `conj g(t) = g(t̄)` for every complex `t`.
* `conj_tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField`,
  `conj_tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField_ofReal`: at the chamber data
  and the seam of every real character, `g_D^0` is real on the real axis, with no premise.
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph EuclideanSpace CubicalCochain
open scoped Kronecker Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A similarity of conjugate transposes conjugates the trace powers of the insertion** (the
matrix step behind the reality of `g_D^θ`, QED3.tex 31a47c5 eq:interacting-free-coarse-log
l.18169–18172): if `U U' = 1`, `E₀ = U D₀ᴴ U'` and `E₁ = U D₁ᴴ U'`, then
`tr((E₀⁻¹ (E₁ - E₀))^i) = conj tr((D₀⁻¹ (D₁ - D₀))^i)` for every `i`. -/
theorem trace_pow_inv_mul_sub_eq_star_of_conjTranspose {U U' D₀ D₁ E₀ E₁ : Matrix n n ℂ}
    (hU : U * U' = 1) (h₀ : E₀ = U * D₀ᴴ * U') (h₁ : E₁ = U * D₁ᴴ * U') (i : ℕ) :
    ((E₀⁻¹ * (E₁ - E₀)) ^ i).trace = star (((D₀⁻¹ * (D₁ - D₀)) ^ i).trace) := by
  have hU' : U' * U = 1 := by
    rw [← inv_eq_right_inv hU]
    exact nonsing_inv_mul (A := U) (isUnit_det_of_right_inverse hU)
  have hinv : E₀⁻¹ = U * D₀⁻¹ᴴ * U' := by
    rw [h₀, mul_inv_rev, mul_inv_rev, inv_eq_left_inv hU, inv_eq_right_inv hU,
      ← conjTranspose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  have hdiff : E₁ - E₀ = U * (D₁ - D₀)ᴴ * U' := by
    rw [h₁, h₀, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]
  have hX : E₀⁻¹ * (E₁ - E₀) = U * ((D₁ - D₀) * D₀⁻¹)ᴴ * U' := by
    rw [hdiff, hinv, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hU', Matrix.one_mul]
  have hpow : ∀ (Z : Matrix n n ℂ) (j : ℕ), (U * Z * U') ^ j = U * Z ^ j * U' := by
    intro Z j
    induction j with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU]
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U' U, hU', Matrix.one_mul]
  rw [hX, hpow, trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, ← conjTranspose_pow,
    trace_conjTranspose, trace_mul_pow_comm]

end Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) (η b μ : ℝ)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

include hw in
/-- **Reality and charge conjugation of the coarse operator together** (QED3.tex 31a47c5
l.15901–15908 at the coarse level): for a charge conjugation `V` (`V V' = 1`,
`V (-γ_νᵀ) V' = γ_ν`), a complex conjugation `W` (`W W' = 1`, `W conj(γ_ν) W' = γ_ν`), balanced
weights, blocks of a common size and phases `ψ₂` with `ψ₂ = conj ψ`:
`D((conj z)⁻¹, ψ₂⁻¹) = U D(z, ψ)ᴴ U'` with `U = (1 ⊗ V) (1 ⊗ W')ᵀ`, `U' = (1 ⊗ W)ᵀ (1 ⊗ V')`. -/
theorem coarseOperatorC_conj_inv_eq (hη : η ≠ 0) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N) {W W' : Matrix s s ℂ}
    (hW : W * W' = 1) (hγW : ∀ ν, W * (γ ν).map (starRingEnd ℂ) * W' = γ ν)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) {ψ₂ : X → ℂˣ}
    (hψ₂ : ∀ x, (ψ₂ x : ℂ) = starRingEnd ℂ (ψ x)) :
    coarseOperatorC p γ w ρ β η b μ (fun l ↦ starRingEnd ℂ (z l))⁻¹ ψ₂⁻¹ =
      (((1 : Matrix B B ℂ) ⊗ₖ V) * ((1 : Matrix B B ℂ) ⊗ₖ W')ᵀ) *
        (coarseOperatorC p γ w ρ β η b μ z ψ)ᴴ *
        (((1 : Matrix B B ℂ) ⊗ₖ W)ᵀ * ((1 : Matrix B B ℂ) ⊗ₖ V')) := by
  have hc : ∀ A : Matrix (B × s) (B × s) ℂ, (A.map (starRingEnd ℂ))ᵀ = Aᴴ := fun A ↦ by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [coarseOperatorC_inv_eq p γ w ρ β η b μ hw _ ψ₂ hη hV hγV hN0 hN,
    coarseOperatorC_conj_eq p γ w ρ β η b μ hw z ψ hη hψ₂ hW hγW, Matrix.transpose_mul,
    Matrix.transpose_mul, hc]
  simp only [Matrix.mul_assoc]

include hw in
/-- **The conjugate of the trace-log series of the coarse operator** (the reality of `g_D^θ`,
QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18169–18172 with prop:interacting-one-cell
l.18200–18202): with `V`, `W` as in `coarseOperatorC_conj_inv_eq` and `ψ₀₂ = conj ψ₀`,
`ψ₂ = conj ψ`, the conjugate of `∑_i (-1)^{i+1} tr ((D(z₀, ψ₀)⁻¹ (D(z, ψ) - D(z₀, ψ₀)))^i) / i` is
the same series at `((conj z₀)⁻¹, ψ₀₂⁻¹)` and `((conj z)⁻¹, ψ₂⁻¹)`, term by term. -/
theorem conj_tsum_trace_log_coarseOperatorC (hη : η ≠ 0) {V V' : Matrix s s ℂ}
    (hV : V * V' = 1) (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N) {W W' : Matrix s s ℂ}
    (hW : W * W' = 1) (hγW : ∀ ν, W * (γ ν).map (starRingEnd ℂ) * W' = γ ν)
    (z₀ z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ₀ ψ : X → ℂˣ) {ψ₀₂ ψ₂ : X → ℂˣ}
    (hψ₀₂ : ∀ x, (ψ₀₂ x : ℂ) = starRingEnd ℂ (ψ₀ x))
    (hψ₂ : ∀ x, (ψ₂ x : ℂ) = starRingEnd ℂ (ψ x)) :
    starRingEnd ℂ (∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)⁻¹ *
        (coarseOperatorC p γ w ρ β η b μ z ψ - coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)) ^
          i).trace / i) =
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC p γ w ρ β η b μ (fun l ↦ starRingEnd ℂ (z₀ l))⁻¹ ψ₀₂⁻¹)⁻¹ *
          (coarseOperatorC p γ w ρ β η b μ (fun l ↦ starRingEnd ℂ (z l))⁻¹ ψ₂⁻¹ -
            coarseOperatorC p γ w ρ β η b μ (fun l ↦ starRingEnd ℂ (z₀ l))⁻¹ ψ₀₂⁻¹)) ^
              i).trace / i := by
  have hWW : ((1 : Matrix B B ℂ) ⊗ₖ W) * ((1 : Matrix B B ℂ) ⊗ₖ W') = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hW, Matrix.one_kronecker_one]
  have hVV : ((1 : Matrix B B ℂ) ⊗ₖ V) * ((1 : Matrix B B ℂ) ⊗ₖ V') = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hV, Matrix.one_kronecker_one]
  have hU : (((1 : Matrix B B ℂ) ⊗ₖ V) * ((1 : Matrix B B ℂ) ⊗ₖ W')ᵀ) *
      (((1 : Matrix B B ℂ) ⊗ₖ W)ᵀ * ((1 : Matrix B B ℂ) ⊗ₖ V')) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix B B ℂ) ⊗ₖ W')ᵀ,
      ← Matrix.transpose_mul, hWW, Matrix.transpose_one, Matrix.one_mul, hVV]
  have h₀ := coarseOperatorC_conj_inv_eq p γ w ρ β η b μ hw hη hV hγV hN0 hN hW hγW z₀ ψ₀ hψ₀₂
  have h₁ := coarseOperatorC_conj_inv_eq p γ w ρ β η b μ hw hη hV hγV hN0 hN hW hγW z ψ hψ₂
  rw [Complex.conj_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [Matrix.trace_pow_inv_mul_sub_eq_star_of_conjTranspose hU h₀ h₁ i]
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast, starRingEnd_apply]

end AffineSignedPerm

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section Reality

/-- **The link field of the conjugate connection**: `e^{i q B̄} = (conj e^{i q B})⁻¹`. -/
theorem linkPhaseC_star {n : ℕ} {X : Type*} (q : ℝ) (B : LatticeLink X (Fin (n + 1)) → ℂ) :
    linkPhaseC q (star B) = (fun c ↦ starRingEnd ℂ (linkPhaseC q B c))⁻¹ := by
  funext c
  simp only [linkPhaseC, Pi.star_apply, Pi.inv_apply, ← Complex.exp_conj, ← Complex.exp_neg,
    map_mul, Complex.conj_I, Complex.conj_ofReal, RCLike.star_def]
  ring_nf

/-- **The block phases of the conjugate connection**: `e^{i q τ_k B̄} = (conj e^{i q τ_k B})⁻¹`
(the phase map `τ_k` is real, `nestedPhaseMap_star`). -/
theorem coe_chamberSitePhase_star (L k : ℕ) {T : ℕ} (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (x : Fin 3 → ZMod T) :
    (chamberSitePhase L k q (star B) x : ℂ) = (starRingEnd ℂ (chamberSitePhase L k q B x))⁻¹ :=
  coe_expPhaseC_star q _ (nestedPhaseMap_star (n := 2) (ZMod.torusCast T) L k ZMod.torusLift)
    (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) (x, 1)

/-- **`g_D` at a real background is real on the real axis: conjugation is the reflection
`t ↦ t̄`** (QED3.tex 31a47c5 prop:interacting-one-cell l.18200–18202, "real on the real axis", for
the term `g_D^0` of l.18197; eq:interacting-free-coarse-log l.18169–18172), a THEOREM. The frame,
said first: spin data with a charge conjugation `V`, a complex conjugation `W` and balanced
weights (all hold at the chamber data), a real probe `ĉ` and a background `C₀` with `C₀̄ = C₀`
(the seam `A_χ` of every real character; `A_χ + c_θ` at real `θ`). At the data of
`analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add`, the trace-log series `g(t)` satisfies
`conj g(t) = g(t̄)` for every complex `t`, term by term. GENERALISATION of the print: no condition
on the character and every complex `t`; the print uses the positivity of `N₀(t)` for real `t`
(l.18347–18349); here neither `N₀` nor the convergence of the series is used. -/
theorem conj_tsum_trace_log_coarseOperatorC_mul_add {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (k : ℕ)
    {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N') (μ q : ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (C₀ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (hC₀ : star C₀ = C₀)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν) {W W' : Matrix s s ℂ} (hW : W * W' = 1)
    (hγW : ∀ ν, W * (γ ν).map (starRingEnd ℂ) * W' = γ ν) (t : ℂ) :
    starRingEnd ℂ (∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q C₀) (chamberSitePhase L k q C₀))⁻¹ *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
            (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))) -
            (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q C₀) (chamberSitePhase L k q C₀)))) ^
                i).trace / i) =
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q C₀) (chamberSitePhase L k q C₀))⁻¹ *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((fun l ↦ starRingEnd ℂ t * (ĉ l : ℂ)) + C₀))
            (chamberSitePhase L k q ((fun l ↦ starRingEnd ℂ t * (ĉ l : ℂ)) + C₀))) -
            (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
              (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q C₀) (chamberSitePhase L k q C₀)))) ^
                i).trace / i := by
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
  have hB : star ((fun l ↦ t * (ĉ l : ℂ)) + C₀) =
      (fun l ↦ starRingEnd ℂ t * (ĉ l : ℂ)) + C₀ := by
    rw [star_add, hC₀]
    congr 1
    funext l
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hψ : ∀ (B' : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (x : Fin 3 → ZMod T),
      (((chamberSitePhase L k q (star B'))⁻¹ x : ℂˣ) : ℂ) =
        starRingEnd ℂ (chamberSitePhase L k q B' x) := fun B' x ↦ by
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, coe_chamberSitePhase_star, inv_inv]
  have key := conj_tsum_trace_log_coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μ hw hη hV hγV hN0 hN hW hγW (linkPhaseC q C₀)
    (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀)) (chamberSitePhase L k q C₀)
    (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀)) (hψ C₀) (hψ _)
  rw [← linkPhaseC_star, ← linkPhaseC_star] at key
  simp only [inv_inv] at key
  rw [hB, hC₀] at key
  exact key

/-- **`g_D^0` at the chamber data: conjugation is the reflection `t ↦ t̄`** (QED3.tex 31a47c5
prop:interacting-one-cell l.18200–18202, "real on the real axis", for `g_D^0` of l.18197), a
THEOREM with no premise. FBM1's `γ_μ = diag(σ_μ, -σ_μ)` (l.742–745), the standard weights
`(6, 6√2, 6√2, 6)`, the charge and complex conjugations of
`exists_chargeConjugation_fromBlocks_pauli` (l.1124, l.8386), the seam `A_χ` of EVERY real
character (no condition `χ² = 1`): for every level
`k`, torus `T = L^k N'`, regulator, mass, charge, real probe `ĉ` and complex `t`,
`conj g(t) = g(t̄)`, `g` the trace-log series of `conj_tsum_trace_log_coarseOperatorC_mul_add` at
`C₀ = A_χ`. -/
theorem conj_tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField (ρ : ℝ) (L : ℕ)
    [NeZero L] (k : ℕ) {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N') (μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (t : ℂ) :
    starRingEnd ℂ (∑' i : ℕ, (-1) ^ (i + 1) *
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
              (chamberSitePhase L k q (chamberSeamField T αχ))))) ^ i).trace / i) =
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((fun l ↦ starRingEnd ℂ t * (ĉ l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q
              ((fun l ↦ starRingEnd ℂ t * (ĉ l : ℂ)) + chamberSeamField T αχ))) -
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))))) ^ i).trace / i := by
  obtain ⟨V, V', W, W', hV, hγV, -, hW, hγW, -⟩ := exists_chargeConjugation_fromBlocks_pauli
  have hC₀ : star (chamberSeamField T αχ) = chamberSeamField T αχ := by
    funext l
    simp only [Pi.star_apply, chamberSeamField, Complex.star_def, Complex.conj_ofReal]
  exact conj_tsum_trace_log_coarseOperatorC_mul_add chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ L k
    hT μ q ĉ (chamberSeamField T αχ) hC₀ sum_smul_bondDirection_standard hV hγV hW hγW t

/-- **`g_D^0` is real on the real axis** (QED3.tex 31a47c5 prop:interacting-one-cell
l.18200–18202, "real on the real axis", for `g_D^0` of l.18197), a THEOREM with no premise, at the
data of `conj_tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField`: for real `t`,
`conj g(t) = g(t)`. -/
theorem conj_tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField_ofReal (ρ : ℝ)
    (L : ℕ) [NeZero L] (k : ℕ) {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N')
    (μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (t : ℝ) :
    starRingEnd ℂ (∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((fun l ↦ (t : ℂ) * (ĉ l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q ((fun l ↦ (t : ℂ) * (ĉ l : ℂ)) + chamberSeamField T αχ))) -
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))))) ^ i).trace / i) =
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((fun l ↦ (t : ℂ) * (ĉ l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q ((fun l ↦ (t : ℂ) * (ĉ l : ℂ)) + chamberSeamField T αχ))) -
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))))) ^ i).trace / i := by
  have h := conj_tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField ρ L k hT μ q αχ ĉ t
  rwa [Complex.conj_ofReal] at h

end Reality

end AbelianGauge
