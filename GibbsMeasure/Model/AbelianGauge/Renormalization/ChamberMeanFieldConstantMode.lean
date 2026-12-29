/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensityReading
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BarMeanFieldRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationRecovery
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsBar
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBackgroundGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators

/-!
# The field map at the constant field of a trivial total holonomy, on the constant mode

QED3_supplement.tex 4c4750b, Proposition 6.3, proof, Step 2 (l.5007): `H_k(Ω_k) Ψ_u = Z_k^{1/2} f`,
with `Z_k = (b_k / (μ_k + b_k))²` and `f` the fine constant mode. The field-map twins of the
coarse-operator statements of `TowerCoarseOperatorZero`:

* `AbelianGauge.meanFieldC_dirConst_add_chamberSeamField`: the level-`k` field map of a constant
  field at a trivial total holonomy is the free one conjugated by the transports of the fine sites
  and of the blocks;
* `AbelianGauge.meanFieldC_mulVec_towerConstantMode`: it sends the constant mode
  `Ψ_u(y) = e^{-i θ·y/N} u` to `b_k / (μ + b_k)` times the fine constant mode, the transports of
  the fine sites applied to `1 ⊗ u`, `μ = L^k m`;
* `AbelianGauge.barMeanFieldC_mulVec_towerConstantMode_neg`: the barred field map
  `H̄_k(Ω) = H_k(-γᵀ; -Ω)` sends the constant mode of the reversed holonomy `-θ` and the spinor
  `ū` to `b_k / (μ + b_k)` times the fine constant mode at `-θ` (l.5009,
  `H̄_k(Ω_k) Ψ̄_u = Z_k^{1/2} f̄`);
* `AbelianGauge.meanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode`: the same at the
  chamber spin matrices, the standard weights and the antiperiodic data of the input density.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3, proof, Step 2 (l.4995–5013); Theorem 5.16, proof,
  Step 7 (l.4577–4580).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

section Constant

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The level-`k` field map of a constant field at a trivial total holonomy is conjugate to the
free one** (QED3_supplement.tex 4c4750b l.5007; the field-map twin of
`coarseOperatorC_dirConst_add_chamberSeamField`): for balanced weights, a constant terminal field
`c` with `q (N c_ν + α_χ{ν}) ∈ 2πℤ` in every direction and a nonzero mesh, the field map of the
fine field `L^{-k} c + A_χ` with its level-`k` block phases is the field map of the trivial link
field and phases, multiplied on the left by the inverse transports `e^{-i q L^{-k} c·(x - L^k/2)}`
of the fine sites and on the right by the transports `e^{i q c·y}` of the blocks. -/
theorem meanFieldC_dirConst_add_chamberSeamField
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (c : Fin 3 → ℝ)
    (hhol : ∀ ν, ∃ n : ℤ, q * (N * c ν +
      αχ (Set.powersetCard.ofCard (Finset.card_singleton ν))) = 2 * Real.pi * n)
    (η b μ : ℝ) (hη : η ≠ 0) :
    meanFieldC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N) η b μ
        (linkPhaseC q ((fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
          ((((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + chamberSeamField (towerSize L N k) αχ))
        (chamberSitePhase L k q ((fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k))
          (Fin 3) ↦ ((((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) +
            chamberSeamField (towerSize L N k) αχ)) =
      diagonal (fun a : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s ↦
          (((Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * c μ *
            (((a.1.1 μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))))⁻¹ : ℂˣ) : ℂ)) *
        meanFieldC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N) η b
          μ (fun _ ↦ 1) (fun _ ↦ 1) *
        diagonal (fun e : (Fin 3 → ZMod N) × s ↦
          ((Circle.toUnits (Circle.exp (q * ∑ μ, c μ * ((e.1 μ).val : ℝ))) : ℂˣ) : ℂ)) := by
  have hT : ((towerSize L N k : ℕ) : ℝ) = (L : ℝ) ^ k * N := by
    rw [towerSize_eq, Nat.cast_mul, Nat.cast_pow]
  have hK : (L : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hhol' : ∀ ν, ∃ n : ℤ, q * ((towerSize L N k : ℕ) * (((L : ℝ) ^ k)⁻¹ * c ν) +
      αχ (Set.powersetCard.ofCard (Finset.card_singleton ν))) = 2 * Real.pi * n := by
    intro ν
    obtain ⟨n, hn⟩ := hhol ν
    refine ⟨n, ?_⟩
    rw [hT, ← hn, mul_comm ((L : ℝ) ^ k) (N : ℝ), mul_assoc, mul_inv_cancel_left₀ hK]
  have hψ : chamberSitePhase L k q ((fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k))
      (Fin 3) ↦ ((((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) +
        chamberSeamField (towerSize L N k) αχ) = fun x ↦
      (1 : ℂˣ) * Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * c μ *
          (((x μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))) *
        (Circle.toUnits (Circle.exp (q * ∑ μ, c μ *
          ((towerBlockMap L k N x μ).val : ℝ))))⁻¹ := by
    funext x
    rw [chamberSitePhase_dirConst_add_chamberSeamField L k N q αχ c x, one_mul]
  rw [hψ]
  exact meanFieldC_gauge (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N) η
    b μ hw (fun _ ↦ (1 : ℂ)) _ (fun _ ↦ (1 : ℂˣ))
    (fun y ↦ Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * c μ *
      (((y μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))))
    (fun y ↦ Circle.toUnits (Circle.exp (q * ∑ μ, c μ * ((y μ).val : ℝ)))) hη
    (fun x i ↦ bondPhaseC_linkPhaseC_dirConst_add_chamberSeamField q αχ
      (fun ν ↦ ((L : ℝ) ^ k)⁻¹ * c ν) ((L ^ k / 2 : ℕ) : ℝ) hhol' x i)

/-- **The field map on the constant mode** (QED3_supplement.tex 4c4750b l.5007,
`H_k(Ω_k) Ψ_u = Z_k^{1/2} f`; the field-map twin of
`towerCoarseOperator_zero_mulVec_towerConstantMode`): for a Hermitian spin family, nonnegative
balanced weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1`, a nonzero charge, a positive lattice mass and
holonomies `θ` with `θ_ν + q α_χ{ν} ∈ 2πℤ`, the level-`k` field map at the photon field of the
constant terminal field `θ / (q N)` and the boundary character sends the constant mode
`e^{-i θ·y/N} u` to `b_k / (μ + b_k)` times the fine constant mode: the inverse transports
`e^{-i q L^{-k} (θ/(q N))·(x - L^k/2)}` of the fine sites applied to `1 ⊗ u`, `μ = L^k m`. -/
theorem meanFieldC_mulVec_towerConstantMode (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) (θ : Fin 3 → ℝ)
    (hθ : ∀ ν, ∃ n : ℤ, θ ν + q * αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) =
      2 * Real.pi * n) (u : s → ℂ) :
    meanFieldC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (linkPhaseC q (chamberPhotonField L k N (towerSize_eq k) (fun l ↦ θ l.dir / (q * N)) +
          chamberSeamField (towerSize L N k) αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N (towerSize_eq k)
          (fun l ↦ θ l.dir / (q * N)) + chamberSeamField (towerSize L N k) αχ)) *ᵥ
        towerConstantMode N θ u =
      ((blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) •
        (diagonal (fun a : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s ↦
          (((Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * (θ μ / (q * N)) *
            (((a.1.1 μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))))⁻¹ : ℂˣ) : ℂ)) *ᵥ
          fun a ↦ u a.2) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hhol : ∀ ν, ∃ n : ℤ, q * (N * (θ ν / (q * N)) +
      αχ (Set.powersetCard.ofCard (Finset.card_singleton ν))) = 2 * Real.pi * n := by
    intro ν
    obtain ⟨n, hn⟩ := hθ ν
    refine ⟨n, ?_⟩
    have h1 : q * (N * (θ ν / (q * N)) +
        αχ (Set.powersetCard.ofCard (Finset.card_singleton ν))) =
        q * q⁻¹ * ((N : ℝ) * (N : ℝ)⁻¹) * θ ν +
          q * αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) := by ring
    rw [← hn, h1, mul_inv_cancel₀ hq, mul_inv_cancel₀ hN, one_mul, one_mul]
  have hPF : chamberPhotonField L k N (towerSize_eq k) (fun l ↦ θ l.dir / (q * N)) =
      fun l ↦ ((((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) : ℝ) : ℂ) := by
    have h1 : lineLandauMinimizer L N k (fun l ↦ θ l.dir / (q * N)) =
        fun l ↦ ((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) :=
      lineLandauMinimizer_dirConst (L := L) (N := N) k (fun μ ↦ θ μ / (q * N))
    funext l
    obtain ⟨x, ν⟩ := l
    simp only [chamberPhotonField, h1, linkTransport_apply]
  have hsurj : Function.Surjective (towerBlockMap L k N) := fun z ↦
    ⟨(siteCast (towerSize_eq k)).symm (torusBlockCenter (L ^ k) N z), by
      rw [towerBlockMap, Equiv.apply_symm_apply, torusBlockIndex_torusBlockCenter]⟩
  have hfree := meanFieldC_one_mulVec_const (ZMod.torusCast (towerSize L N k)) hγ hw0 hwb
    hρ (towerBlockMap L k N) hsurj hη hb hμ (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e) u
  obtain ⟨κ, hκ⟩ : ∃ κ : (Fin 3 → ZMod N) → ℂˣ, κ = fun y ↦
      Circle.toUnits (Circle.exp (q * ∑ μ, θ μ / (q * N) * ((y μ).val : ℝ))) := ⟨_, rfl⟩
  have hop : meanFieldC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
      (linkPhaseC q (chamberPhotonField L k N (towerSize_eq k) (fun l ↦ θ l.dir / (q * N)) +
        chamberSeamField (towerSize L N k) αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N (towerSize_eq k)
        (fun l ↦ θ l.dir / (q * N)) + chamberSeamField (towerSize L N k) αχ)) =
      diagonal (fun a : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s ↦
          (((Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * (θ μ / (q * N)) *
            (((a.1.1 μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))))⁻¹ : ℂˣ) : ℂ)) *
        meanFieldC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m) (fun _ ↦ 1)
          (fun _ ↦ 1) *
        diagonal (fun e : (Fin 3 → ZMod N) × s ↦ (κ e.1 : ℂ)) := by
    subst hκ
    rw [hPF]
    exact meanFieldC_dirConst_add_chamberSeamField L γ w ρ hwb k N q αχ
      (fun μ ↦ θ μ / (q * N)) hhol _ _ _ hη.ne'
  have hmode : towerConstantMode N θ u = diagonal (fun e : (Fin 3 → ZMod N) × s ↦
      (((κ e.1)⁻¹ : ℂˣ) : ℂ)) *ᵥ fun e : (Fin 3 → ZMod N) × s ↦ u e.2 := by
    subst hκ
    funext e
    have hsum : q * ∑ μ, θ μ / (q * N) * ((e.1 μ).val : ℝ) =
        (∑ μ, θ μ * ((e.1 μ).val : ℝ)) / N := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have h1 : q * (θ μ / (q * N) * ((e.1 μ).val : ℝ)) =
          q * q⁻¹ * (θ μ * ((e.1 μ).val : ℝ) / N) := by ring
      rw [h1, mul_inv_cancel₀ hq, one_mul]
    rw [Matrix.mulVec_diagonal, towerConstantMode]
    simp only [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0]
    rw [← Circle.coe_inv, ← Circle.exp_neg, hsum, cellGauge]
  have hκκ : diagonal (fun e : (Fin 3 → ZMod N) × s ↦ (κ e.1 : ℂ)) *
      diagonal (fun e : (Fin 3 → ZMod N) × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext e
    simp
  rw [hop, hmode, Matrix.mulVec_mulVec, Matrix.mul_assoc, hκκ, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hfree, Matrix.mulVec_smul]

/-- **The barred field map on the constant mode of the reversed holonomy** (QED3_supplement.tex
4c4750b l.5008–5009: `C Ψ̄_u` and `C f̄` are `Ψ_u` and `f` formed at `-Ω_k`, so
`H̄_k(Ω_k) Ψ̄_u = Z_k^{1/2} f̄`): under the hypotheses of `meanFieldC_mulVec_towerConstantMode`,
the barred field map `H̄_k = H_k(-γᵀ; z⁻¹, ψ⁻¹)` (`barMeanFieldC_eq_meanFieldC`) at the photon
field of `θ / (q N)` and the boundary character `α_χ` sends the constant mode
`e^{i θ·y/N} v` of the reversed holonomy `-θ` to `b_k / (μ + b_k)` times the fine constant mode
at `-θ`, for every spinor `v`. -/
theorem barMeanFieldC_mulVec_towerConstantMode_neg (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) (θ : Fin 3 → ℝ)
    (hθ : ∀ ν, ∃ n : ℤ, θ ν + q * αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) =
      2 * Real.pi * n) (v : s → ℂ) :
    barMeanFieldC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (linkPhaseC q (chamberPhotonField L k N (towerSize_eq k) (fun l ↦ θ l.dir / (q * N)) +
          chamberSeamField (towerSize L N k) αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N (towerSize_eq k)
          (fun l ↦ θ l.dir / (q * N)) + chamberSeamField (towerSize L N k) αχ)) *ᵥ
        towerConstantMode N (-θ) v =
      ((blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) •
        (diagonal (fun a : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s ↦
          (((Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * ((-θ) μ / (q * N)) *
            (((a.1.1 μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))))⁻¹ : ℂˣ) : ℂ)) *ᵥ
          fun a ↦ v a.2) := by
  have hA : (fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (-θ) l.dir / (q * N)) =
      (-1 : ℝ) • fun l ↦ θ l.dir / (q * N) := by
    funext l
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_div, neg_one_mul]
  have hχ : -αχ = (-1 : ℝ) • αχ := by
    funext I
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  have hneg : -(chamberPhotonField L k N (towerSize_eq k) (fun l ↦ θ l.dir / (q * N)) +
      chamberSeamField (towerSize L N k) αχ) =
      chamberPhotonField L k N (towerSize_eq k) (fun l ↦ (-θ) l.dir / (q * N)) +
        chamberSeamField (towerSize L N k) (-αχ) := by
    rw [hA, hχ, chamberPhotonField_smul, chamberSeamField_smul, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul, neg_one_smul, neg_add]
  rw [barMeanFieldC_eq_meanFieldC (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
      _ _ _ _ _ hwb, ← linkPhaseC_neg, ← chamberSitePhase_neg, hneg]
  exact meanFieldC_mulVec_towerConstantMode L (fun ν ↦ -(γ ν)ᵀ) w ρ (isHermitian_neg_transpose hγ)
    hw0 hwb hρ hL hk N hq (-αχ) hm (-θ) (fun ν ↦ (hθ ν).elim fun n hn ↦ ⟨-n, by
      simp only [Pi.neg_apply, Int.cast_neg]
      linear_combination -hn⟩) v

end Constant

section ChamberPi

variable (L : ℕ) [NeZero L]

/-- **The field map of the input density on the constant mode** (QED3_supplement.tex 4c4750b
l.5007, `H_k(Ω_k) Ψ_u = Z_k^{1/2} f`): for `ρ ≥ 0`, `L > 1`, `k ≥ 1`, every fine side
`T = L^k N`, a nonzero charge `q` and a positive mass `m`, the level-`k` field map of the input
density at the block field `π / (q N)`, the character `π / q` and zero external connection sends
`e^{-i π ∑ y / N} u` to `b_k / (μ + b_k)` times the fine constant mode (the inverse transports
`e^{-i q L^{-k} (π / (q N)) ∑ (x - L^k/2)}` of the fine sites applied to `1 ⊗ u`), `μ = L^k m`. -/
theorem meanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N) {q : ℝ} (hq : q ≠ 0) {m : ℝ} (hm : 0 < m) (u : Fin 2 ⊕ Fin 2 → ℂ) :
    meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (linkPhaseC q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
          chamberSeamField T (fun _ ↦ Real.pi / q)))
        (chamberSitePhase L k q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
          chamberSeamField T (fun _ ↦ Real.pi / q))) *ᵥ
        towerConstantMode N (fun _ ↦ Real.pi) u =
      ((blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) •
        (diagonal (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          (((Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * (Real.pi / (q * N)) *
            (((a.1.1 μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))))⁻¹ : ℂˣ) : ℂ)) *ᵥ
          fun a ↦ u a.2) := by
  obtain rfl : towerSize L N k = T := (towerSize_eq k).trans hT.symm
  rw [add_zero]
  exact meanFieldC_mulVec_towerConstantMode L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL hk N hq
    (fun _ ↦ Real.pi / q) hm (fun _ ↦ Real.pi) (fun _ ↦ ⟨1, by
      have h : q * (Real.pi / q) = Real.pi := by field_simp
      rw [h, Int.cast_one, mul_one, two_mul]⟩) u

end ChamberPi

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.meanFieldC_dirConst_add_chamberSeamField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.meanFieldC_dirConst_add_chamberSeamField

/-- info:
'AbelianGauge.meanFieldC_mulVec_towerConstantMode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.meanFieldC_mulVec_towerConstantMode

/-- info:
'AbelianGauge.meanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.meanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode

/-- info:
'AbelianGauge.barMeanFieldC_mulVec_towerConstantMode_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.barMeanFieldC_mulVec_towerConstantMode_neg
