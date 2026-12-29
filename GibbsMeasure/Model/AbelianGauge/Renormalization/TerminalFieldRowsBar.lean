/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsTwist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BarMeanFieldRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OperatorSymmetry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationRecovery
public import GibbsMeasure.Model.ChamberDirac.WeakenedChargeConjugation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedSharpRows

/-!
# The barred rows at the step data and the field rows of the step-data reduction

QED3.tex 31a47c5 eq:interacting-global-field-rows (l.17424–17434): "The barred map is
`𝖢⁻¹ H_*(-A) 𝖢`, with `𝖢` a signed component permutation commuting with scalar quotient phases,
so the same estimates apply" (l.17431–17434). In the carrier's transpose form
(`barMeanFieldC_eq_meanFieldC`) the barred map is the field map of `-γᵀ` at the reversed data,
and `-γᵀ = 𝖢⁻¹ γ 𝖢` at the chamber spins (`chamberChargeConj_spec`, `𝖢 = iγ₂`, l.1124), so the
barred rows at `B` are bounded by the blocked inverse at `-B`, which is again step data.

* `Matrix.blockMajorant_one_kronecker_le`, `Matrix.blockMajorantNorm_one_kronecker_le`: a spin
  matrix with row sums at most one has block norm at most one on site blocks.
* `AffineSignedPerm.sum_norm_barMeanFieldC_le_of_blockMajorantNorm_inv`: the rows of the barred
  map from the weight-one bound of the inverse at the reversed data and a charge conjugation.
* `AbelianGauge.chamberSitePhase_neg`: the block phases of the reversed connection.
* `AbelianGauge.exists_sum_norm_barMeanFieldC_stepTwist_le`: the rows of `H_k` and of `H̄_k` at
  the step data.
* `AbelianGauge.exists_sum_norm_evalMatrix_chamberPairQuotient_stepTwist_le`: the field rows of
  both substitutions at the step data (REDUCTION on the short Hölder rows).

## References

* QED3.tex 31a47c5: l.1124, l.6428–6431, l.14871–14875, l.17394–17434.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Kronecker

namespace Matrix

/-- **A spin matrix with row sums at most one has block majorant at most one on site blocks**:
for blocks read off the site (`p a = p b` when `a.1 = b.1`) and `∑_j |V(i, j)| ≤ 1`,
`|1 ⊗ V|(y, y') ≤ [y = y']`. -/
theorem blockMajorant_one_kronecker_le {Z Y t : Type*} [Fintype Z] [DecidableEq Z] [Fintype t]
    [DecidableEq Y] (p : Z × t → Y) (hp : ∀ a b : Z × t, a.1 = b.1 → p a = p b)
    (V : Matrix t t ℂ) (hV : ∀ i, ∑ j, ‖V i j‖ ≤ 1) (y y' : Y) :
    blockMajorant p p ((1 : Matrix Z Z ℂ) ⊗ₖ V) y y' ≤ if y = y' then 1 else 0 := by
  have hterm : ∀ a b : Z × t, ‖((1 : Matrix Z Z ℂ) ⊗ₖ V) a b‖ =
      if b.1 = a.1 then ‖V a.2 b.2‖ else 0 := fun a b ↦ by
    have hk : ((1 : Matrix Z Z ℂ) ⊗ₖ V) a b = (1 : Matrix Z Z ℂ) a.1 b.1 * V a.2 b.2 := rfl
    rw [hk]
    by_cases h : b.1 = a.1
    · rw [ite_eq_left h, h, one_apply_eq, one_mul]
    · rw [ite_eq_right h, one_apply_ne (Ne.symm h), zero_mul, norm_zero]
  refine blockMajorant_le (by split_ifs <;> norm_num) fun a ha ↦ ?_
  split_ifs with hyy
  · calc ∑ b ∈ univ.filter (fun b ↦ p b = y'), ‖((1 : Matrix Z Z ℂ) ⊗ₖ V) a b‖
        ≤ ∑ b : Z × t, ‖((1 : Matrix Z Z ℂ) ⊗ₖ V) a b‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ norm_nonneg _
      _ = ∑ j, ‖V a.2 j‖ := by
          rw [Fintype.sum_prod_type]
          simp only [hterm]
          rw [Finset.sum_eq_single a.1 (fun z _ hz ↦ by simp [hz])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
      _ ≤ 1 := hV a.2
  · refine le_of_eq (Finset.sum_eq_zero fun b hb ↦ ?_)
    rw [hterm, ite_eq_right]
    intro h
    exact hyy (ha.symm.trans ((hp a b h.symm).trans (Finset.mem_filter.1 hb).2))

/-- **A spin matrix with row sums at most one has block norm at most one on site blocks**, for
weights at most one on the diagonal. -/
theorem blockMajorantNorm_one_kronecker_le {Z Y t : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype t] [Fintype Y] [DecidableEq Y] {w : Y → Y → ℝ≥0} (hwd : ∀ y, w y y ≤ 1)
    (p : Z × t → Y) (hp : ∀ a b : Z × t, a.1 = b.1 → p a = p b) (V : Matrix t t ℂ)
    (hV : ∀ i, ∑ j, ‖V i j‖ ≤ 1) :
    (blockMajorantNorm w p p ((1 : Matrix Z Z ℂ) ⊗ₖ V) : ℝ) ≤ 1 :=
  blockMajorantNorm_le_of_diag hwd zero_le_one fun y y' ↦
    (blockMajorant_one_kronecker_le p hp V hV y y').trans (le_of_eq (one_mul _).symm)

end Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]

/-- **The rows of the barred field map from the inverse at the reversed data** (QED3.tex 31a47c5
l.17431–17434: the barred map is `𝖢⁻¹ H_*(-A) 𝖢`, "so the same estimates apply"): for a charge
conjugation `V` (`V V' = V' V = 1`, `V (-γ_νᵀ) V' = γ_ν`) whose two matrices have row sums at most
one, if the blocked operator at the reversed data `(z⁻¹, ψ⁻¹)` has `‖F_∞⁻¹‖ ≤ 𝒮` in the block
Schur norm of weight one and `|ψ| ≤ c`, then every row of the barred field map at `(z, ψ)` has
`∑_j |H̄(a, j)| ≤ b 𝒮 c` (`η > 0`, `b ≥ 0`, `c ≥ 0`). -/
theorem sum_norm_barMeanFieldC_le_of_blockMajorantNorm_inv (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) {η b : ℝ}
    (μ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) (hb : 0 ≤ b)
    {V V' : Matrix s s ℂ} (hVV' : V * V' = 1) (hV'V : V' * V = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν) (hV : ∀ i, ∑ j, ‖V i j‖ ≤ 1)
    (hV' : ∀ i, ∑ j, ‖V' i j‖ ≤ 1) {c 𝒮 : ℝ} (hc : 0 ≤ c)
    (hψ : ∀ x, ‖((ψ x : ℂˣ) : ℂ)‖ ≤ c)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (blockedOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹)⁻¹ : ℝ) ≤ 𝒮)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ j, ‖barMeanFieldC p γ w ρ β η b μ z ψ a j‖ ≤ b * 𝒮 * c := by
  have hP : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V) * ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hVV', one_kronecker_one]
  have hP' : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V') * ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV'V, one_kronecker_one]
  have hγ' : (fun ν ↦ V' * γ ν * V) = fun ν ↦ -(γ ν)ᵀ := by
    funext ν
    have h1 : V' * γ ν * V = V' * (V * (-(γ ν)ᵀ) * V') * V := by rw [hγV ν]
    rw [h1]
    simp only [← Matrix.mul_assoc, hV'V, Matrix.one_mul]
    rw [Matrix.mul_assoc, hV'V, Matrix.mul_one]
  have hk := kronecker_one_mul_blockedOperatorC_mul p γ w ρ β η b μ hw z⁻¹ ψ⁻¹ hη.ne' hV'V
  have hF : blockedOperatorC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z⁻¹ ψ⁻¹ =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
        blockedOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) := by
    rw [hk, hγ']
  have hinv : (blockedOperatorC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z⁻¹ ψ⁻¹)⁻¹ =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
        ((blockedOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹)⁻¹ *
          ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
            V)) := by
    rw [hF, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv hP, inv_eq_right_inv hP']
  have hw1 : ∀ i j k : B, (fun _ _ ↦ (1 : ℝ≥0)) i k ≤
      (fun _ _ ↦ (1 : ℝ≥0)) i j * (fun _ _ ↦ (1 : ℝ≥0)) j k := fun _ _ _ ↦ (mul_one 1).ge
  have hpb : ∀ a b : (X × SignedPerm (Fin (n + 1))) × s, a.1 = b.1 → β a.1.1 = β b.1.1 :=
    fun a b h ↦ by rw [h]
  have hV1 := Matrix.blockMajorantNorm_one_kronecker_le (w := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ ↦ le_rfl) (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) hpb V hV
  have hV'1 := Matrix.blockMajorantNorm_one_kronecker_le (w := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ ↦ le_rfl) (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) hpb V' hV'
  have hm1 := blockMajorantNorm_mul_le hw1
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
    (fun a ↦ β a.1.1)
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')
    ((blockedOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹)⁻¹ *
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V))
  have hm2 := blockMajorantNorm_mul_le hw1
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
    (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹)⁻¹
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V)
  have h𝒮 : 0 ≤ 𝒮 := (NNReal.coe_nonneg _).trans hS
  have hS' : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (blockedOperatorC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z⁻¹ ψ⁻¹)⁻¹ : ℝ) ≤ 𝒮 := by
    rw [hinv]
    have e1 := NNReal.coe_le_coe.2 hm1
    have e2 := NNReal.coe_le_coe.2 hm2
    rw [NNReal.coe_mul] at e1 e2
    calc _ ≤ _ := e1
      _ ≤ 1 * (𝒮 * 1) := mul_le_mul hV'1
          (e2.trans (mul_le_mul hS hV1 (NNReal.coe_nonneg _) h𝒮)) (NNReal.coe_nonneg _)
          zero_le_one
      _ = 𝒮 := by ring
  have hψ' : ∀ x, ‖(((ψ⁻¹ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c := fun x ↦ by
    rw [Pi.inv_apply, inv_inv]
    exact hψ x
  rw [barMeanFieldC_eq_meanFieldC p γ w ρ β η b μ z ψ hw]
  exact sum_norm_meanFieldC_le_of_blockMajorantNorm_inv p (fun ν ↦ -(γ ν)ᵀ) w ρ β μ z⁻¹ ψ⁻¹ hw
    hη hb hc hψ' hS' a

end AffineSignedPerm

namespace AbelianGauge

/-- The block phases of the reversed connection are the inverse phases. -/
theorem chamberSitePhase_neg (L : ℕ) [NeZero L] (k : ℕ) {T : ℕ} [NeZero T] (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberSitePhase L k q (-B) = (chamberSitePhase L k q B)⁻¹ := by
  funext x
  exact congrFun (expPhaseC_neg q (nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift)
    (fun b ↦ B (LatticeLink.equivCubicalCell.symm b))) (x, 1)

/-- **The rows of `H_k` and of `H̄_k` at the step data** (QED3.tex 31a47c5
eq:interacting-terminal-input l.17394–17397 and eq:interacting-global-field-rows l.17424–17434,
at `B_t = c_θ + C + A_χ`, l.14871–14875; the seam l.6428–6431). WEAKER than the print, first: as
`exists_sum_norm_meanFieldC_stepTwist_le` (existential constants, not the calibrated `C^F`; the
carrier's window; `C` real and within `δ ≤ c_δ L^{-k}` of a gradient on every cube neighbourhood);
the Hölder entries are not stated here. At the data of `exists_sum_norm_meanFieldC_stepTwist_le`,
every row of the field map `H_k(R_t)` and of the barred map `H̄_k(R_t)` has `∑_j |·| ≤ 𝒮`. The
barred rows: `H̄_k` at `R_t` is the field map of `-γᵀ = 𝖢⁻¹ γ 𝖢` (`𝖢 = iγ₂`) at the reversed data
`-R_t = -c_θ - C + A_{-χ}`, which is again step data (with `-C` within `δ` of `d(-g_j)`), so its
rows are bounded by the inverse at `-R_t`. The constants are those of
`exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le`, chosen before `L`. -/
theorem exists_sum_norm_barMeanFieldC_stepTwist_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N] {T : ℕ}
      [NeZero T] (hT : T = L ^ k * N), ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (cθ : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (C Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ),
      (∀ l, Rt l = cθ l.dir + C l +
        CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l)) →
      ∀ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * C ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) →
      (∀ a, ∑ j, ‖meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
          (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)) a j‖ ≤ 𝒮) ∧
      ∀ a, ∑ j, ‖barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
          (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)) a j‖ ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ := exists_sum_norm_meanFieldC_stepTwist_le hρ
  refine ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N _ T _ hT μ hμ hμ1 sc K' _ hNK
    hdvd hodd hN3 h4 hM q cθ αχ C Rt hRt g δ hδ hδℓ hC ↦ ?_⟩
  obtain ⟨-, -, hH⟩ := H L hL hL1 k hk N hT μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q cθ αχ C
    Rt hRt g δ hδ hδℓ hC
  have hRt' : ∀ l, -Rt l = -cθ l.dir + -C l +
      CubicalCochain.seam (n := fun _ ↦ T) (-αχ) (LatticeLink.equivCubicalCell l) := fun l ↦ by
    rw [hRt l, map_neg, Pi.neg_apply]
    ring
  have hC' : ∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
      |q * -C ⟨x, ν⟩ - (-g j (x + Pi.single ν 1) - -g j x)| ≤ δ := fun j x ν hx ↦ by
    rw [show q * -C ⟨x, ν⟩ - (-g j (x + Pi.single ν 1) - -g j x) =
      -(q * C ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)) by ring, abs_neg]
    exact hC j x ν hx
  obtain ⟨-, hS', -⟩ := H L hL hL1 k hk N hT μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q
    (fun ν ↦ -cθ ν) (-αχ) (fun l ↦ -C l) (fun l ↦ -Rt l) hRt' (fun j x ↦ -g j x) δ hδ hδℓ hC'
  have hneg : (fun l ↦ ((-Rt l : ℝ) : ℂ)) = -(fun l ↦ (Rt l : ℂ)) := funext fun l ↦ by simp
  rw [hneg, linkPhaseC_neg, chamberSitePhase_neg] at hS'
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb0 : 0 ≤ blockPenaltyCoeff (L : ℝ) k :=
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1'.le)).trans (sub_le_blockPenaltyCoeff hL1' hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (by exact_mod_cast pow_pos (NeZero.pos L) k)
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, -⟩ := chamberChargeConj_spec
  have h2' : -(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) = 1 := by
    rw [neg_mul, h2, neg_neg]
  have hI : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
  have hV : ∀ i, ∑ j, ‖(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) i j‖ ≤ 1 := fun i ↦
    (sum_norm_fromBlocks_smul_pauli_one_apply Complex.norm_I hI i).le
  have hV' : ∀ i, ∑ j, ‖(-(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) i j‖ ≤ 1 := fun i ↦ by
    simpa only [Matrix.neg_apply, norm_neg] using hV i
  have hψ : ∀ x, ‖(((chamberSitePhase L k q fun l ↦ (Rt l : ℂ)) x : ℂˣ) : ℂ)‖ ≤ 1 :=
    fun x ↦ le_of_eq (norm_chamberSitePhase_of_im_eq_zero L k q (fun l ↦ Complex.ofReal_im _) x)
  refine ⟨hH, fun a ↦ ?_⟩
  have h := sum_norm_barMeanFieldC_le_of_blockMajorantNorm_inv (ZMod.torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) μ
    (linkPhaseC q fun l ↦ (Rt l : ℂ)) (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))
    sum_smul_bondDirection_standard hη hb0 h1 h2' (fun ν ↦ h3 ν) hV hV' zero_le_one hψ hS' a
  rw [mul_one] at h
  exact h.trans (mul_le_of_le_one_left (zero_le_one.trans h𝒮) hb1)

/-- **The field rows of both substitutions at the step data** (QED3.tex 31a47c5
eq:interacting-global-field-rows l.17424–17431, at `B_t = c_θ + C + A_χ`, l.14871–14875):
REDUCTION, NOT the source statement. PREMISE, named first: the Hölder rows `δ_{α,B} H_k` and
`δ_{α,-B} H̄_k` on the pairs with `d_X^α < 1` (the entry `δ_{α,A} H_*` (short), l.17397), at most
`𝒮`. WEAKER than the print, first: the premise; as `exists_sum_norm_barMeanFieldC_stepTwist_le`
(existential constants, the carrier's window, the closeness of `C` on the cube neighbourhoods);
the constant `4 𝒮` for `C^F`. Discharged: the rows of `H_k` and `H̄_k` at `B_t`
(`exists_sum_norm_barMeanFieldC_stepTwist_le`), the long pairs and the column form
(`sum_norm_evalMatrix_chamberPairQuotient_le_of_short` at the real connection, `θ₁ = 0`).
Conclusion: the column sums of both substitution matrices at `B_t` are at most `4 𝒮`, the premises
`hH`, `hHb` of the step-data reductions with `C₀ ≥ 4 𝒮`. The constants are chosen before `L`. -/
theorem exists_sum_norm_evalMatrix_chamberPairQuotient_stepTwist_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N] {T : ℕ}
      [NeZero T] (hT : T = L ^ k * N), ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (cθ : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (C Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ),
      (∀ l, Rt l = cθ l.dir + C l +
        CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l)) →
      ∀ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * C ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) → ∀ α : ℝ,
      (∀ x : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ¬ 1 ≤ (max (ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α →
        ∑ j, ‖(chamberPairQuotient L k sc q α (fun l ↦ (Rt l : ℂ)) *
          meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))) x j‖ ≤ 𝒮 ∧
        ∑ j, ‖(chamberPairQuotient L k sc q α (-(fun l ↦ (Rt l : ℂ))) *
          barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))) x j‖ ≤ 𝒮) →
      (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
        (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))
        (chamberPairQuotient L k sc q α fun l ↦ (Rt l : ℂ)) i j‖ ≤ 4 * 𝒮) ∧
      (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
        (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))
        (chamberPairQuotient L k sc q α (-(fun l ↦ (Rt l : ℂ)))) i j‖ ≤ 4 * 𝒮) := by
  obtain ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ := exists_sum_norm_barMeanFieldC_stepTwist_le hρ
  refine ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N _ T _ hT μ hμ hμ1 sc K' _ hNK
    hdvd hodd hN3 h4 hM q cθ αχ C Rt hRt g δ hδ hδℓ hC α hshort ↦ ?_⟩
  obtain ⟨hH, hHb⟩ := H L hL hL1 k hk N hT μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q cθ αχ C Rt
    hRt g δ hδ hδℓ hC
  exact sum_norm_evalMatrix_chamberPairQuotient_le_of_short ρ μ L k N hT sc q α
    (fun l ↦ (Rt l : ℂ)) le_rfl (fun l ↦ by simp) (by simp) hH hHb hshort

end AbelianGauge
