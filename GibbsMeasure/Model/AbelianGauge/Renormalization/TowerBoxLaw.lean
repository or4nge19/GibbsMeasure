/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorChamber
public import GibbsMeasure.Model.ChamberDirac.BlockPenalty
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.BoxLaw
public import Mathlib.Probability.ConditionalProbability

/-!
# PROVISIONAL: the weighted box laws of the photon tower and the mean of the quadratic form

PROVISIONAL (ruling 212, 2026-11-24): this file is NOT part of the landing set of the photon
tower. Its definitions - `towerWeightedGaussian`, `towerBoxLaw`, `towerBlockedWeight`,
`towerMeanForm` - are tested at charge zero only (the integrand does not depend on the
fluctuation there); the index of the box radii is untested, the weight takes the real part of a
determinant whose reality is proved for a positive lattice mass only, and the tie of the mean to
the reading number of the density is open at a nonzero charge. Nothing outside the provisional
layer imports it.

The weights `det B(ζ)` on the basis coordinates of the tower, the weighted box laws
(QED3_supplement.tex l.4448–4451) and the mean `z̄ = ⟨v, 𝖤 𝒟 v⟩` of the quadratic form of the
coarse operator at a vector (l.4609; the mean of the source, not its reading number `𝗓_k`):

* `AbelianGauge.towerWeightedGaussian`, `AbelianGauge.towerBoxLaw`
  (`isProbabilityMeasure_towerBoxLaw`, `towerBoxLaw_eq_zero`, `towerBoxLaw_const_mul`);
* `AbelianGauge.towerBlockedWeight` (`towerBlockedWeight_pos`, `ofReal_towerBlockedWeight`: at a
  positive lattice mass the weight is the determinant, with no real part and no clipping);
* `AbelianGauge.towerMeanForm` (`towerMeanForm_charge_zero`: at charge zero it is
  `(b_k μ / (μ + b_k)) ⟨v, v⟩`, `μ = L^k m`, on a vector constant in the site), with the
  statements at the chamber spin matrices and the standard weights.

The tower step `i = 0` is the top step: the box radius `qb i` belongs to the level `k - 1 - i` of
the source.

## References

* QED3_supplement.tex: Theorem 5.16 (a) (l.4448–4466), its proof, Steps 6, 7 and 8 (l.4555–4609).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

open Extraction

/-! ### The weighted box laws -/

section BoxLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]

variable (ι L) in
/-- **The weighted Gaussian of the basis coordinates of the tower** (QED3_supplement.tex
l.4448–4451): the standard Gaussian of the coordinates with the density `wt`, clipped at `0`. -/
def towerWeightedGaussian (k N : ℕ) [NeZero N] (wt : (TowerBasisIndex ι L κ N k → ℝ) → ℝ) :
    Measure (TowerBasisIndex ι L κ N k → ℝ) :=
  (Measure.pi fun _ : TowerBasisIndex ι L κ N k ↦ gaussianReal 0 1).withDensity
    fun z ↦ ENNReal.ofReal (wt z)

variable (ι L) in
/-- **A weighted box law of the tower** (QED3_supplement.tex l.4448–4451, l.5144): the weighted
Gaussian of the basis coordinates conditioned on the box `∏_i [-qb i, qb i]`. The index `i` is
the tower's: `i = 0` is the top step, the level `k - 1 - i` of the source. It is the zero measure
when the mass of the box is `0` or `∞` (`towerBoxLaw_eq_zero`), and a probability measure
otherwise (`isProbabilityMeasure_towerBoxLaw`). -/
def towerBoxLaw (k N : ℕ) [NeZero N] (qb : Fin k → ℝ)
    (wt : (TowerBasisIndex ι L κ N k → ℝ) → ℝ) : Measure (TowerBasisIndex ι L κ N k → ℝ) :=
  ProbabilityTheory.cond (towerWeightedGaussian ι L k N wt) (towerBox ι L (κ := κ) k N qb)

/-- **A weighted box law is a probability measure** where the mass of the box is positive and
finite. -/
theorem isProbabilityMeasure_towerBoxLaw (k N : ℕ) [NeZero N] (qb : Fin k → ℝ)
    (wt : (TowerBasisIndex ι L κ N k → ℝ) → ℝ)
    (h0 : towerWeightedGaussian ι L k N wt (towerBox ι L (κ := κ) k N qb) ≠ 0)
    (htop : towerWeightedGaussian ι L k N wt (towerBox ι L (κ := κ) k N qb) ≠ ⊤) :
    IsProbabilityMeasure (towerBoxLaw ι L k N qb wt) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 htop

/-- **A weighted box law is the zero measure** where the mass of the box is `0` or `∞`. -/
theorem towerBoxLaw_eq_zero (k N : ℕ) [NeZero N] (qb : Fin k → ℝ)
    (wt : (TowerBasisIndex ι L κ N k → ℝ) → ℝ)
    (h : towerWeightedGaussian ι L k N wt (towerBox ι L (κ := κ) k N qb) = 0 ∨
      towerWeightedGaussian ι L k N wt (towerBox ι L (κ := κ) k N qb) = ⊤) :
    towerBoxLaw ι L k N qb wt = 0 := by
  rcases h with h | h
  · exact ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h
  · simp only [towerBoxLaw, ProbabilityTheory.cond, h, ENNReal.inv_top, zero_smul]

end BoxLaw

/-! ### The box law under scaling of the weight -/

section BoxLawScaling

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]

/-- **A weighted box law does not change when the weight is multiplied by a positive constant**
(QED3_supplement.tex l.4448–4451, `d𝖯_N ∝ det B ∏_j 1_{Box_j} dμ_I(ζ_j)`). -/
theorem towerBoxLaw_const_mul (k N : ℕ) [NeZero N] (qb : Fin k → ℝ) {c : ℝ} (hc : 0 < c)
    (wt : (TowerBasisIndex ι L κ N k → ℝ) → ℝ) :
    towerBoxLaw ι L k N qb (fun z ↦ c * wt z) = towerBoxLaw ι L k N qb wt := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hf : (fun z : TowerBasisIndex ι L κ N k → ℝ ↦ ENNReal.ofReal (c * wt z)) =
      ENNReal.ofReal c • fun z ↦ ENNReal.ofReal (wt z) := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc.le]
  have h1 : towerWeightedGaussian ι L k N (fun z ↦ c * wt z) =
      ENNReal.ofReal c • towerWeightedGaussian ι L (κ := κ) k N wt := by
    unfold towerWeightedGaussian
    rw [hf, withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  simp only [towerBoxLaw, ProbabilityTheory.cond, h1, Measure.smul_apply,
    Measure.restrict_smul, smul_smul, smul_eq_mul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_right_comm,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

end BoxLawScaling

/-! ### The weights, the box laws and the mean of the quadratic form in the basis coordinates -/

section Reading

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))

/-- **The weight of the blocked operator on the tower** `det B(ζ)` (QED3_supplement.tex
l.4448–4451, l.4555–4557): the real part of the determinant of the blocked operator of the tower
at the fluctuations of the basis coordinates. -/
def towerBlockedWeight (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (m : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (z : TowerBasisIndex (Fin 3) L κ N k → ℝ) : ℝ :=
  (towerBlockedOperator L γ w ρ k N q αχ m A
    fun i l ↦ towerFluctOfBasis (Fin 3) L b k N z ⟨i, l⟩).det.re

/-- **The mean of the quadratic form of the coarse operator of the tower** `⟨v, 𝖤 𝒟 v⟩`
(QED3_supplement.tex l.4448–4451, l.4609): the integral of `⟨v, 𝒟(ζ) v⟩` under the box law with
the weight of the blocked operator. It is formed with the level-zero charge `q` and character
`α_χ`, the fine side `towerSize L N k`, the level `k`, the box radii and the lattice mass `m`;
`qb i` is the radius of the tower step `i` (`i = 0` the top step). -/
def towerMeanForm (k N : ℕ) [NeZero N] (qb : Fin k → ℝ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (v : (Fin 3 → ZMod N) × s → ℂ) : ℂ :=
  ∫ z, star v ⬝ᵥ (towerCoarseOperator L γ w ρ k N q αχ m A
      (fun i l ↦ towerFluctOfBasis (Fin 3) L b k N z ⟨i, l⟩) *ᵥ v)
    ∂(towerBoxLaw (Fin 3) L k N qb fun z ↦ towerBlockedWeight L γ w ρ b k N q αχ m A z)

end Reading

/-! ### The weight at a positive lattice mass -/

section BlockedWeight

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s]

variable {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))

/-- **The weight of the blocked operator on the tower is positive at a positive lattice mass**
(QED3_supplement.tex l.4448–4451, l.4458–4460): no clipping is needed. -/
theorem towerBlockedWeight_pos {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (z : TowerBasisIndex (Fin 3) L κ N k → ℝ) :
    0 < towerBlockedWeight L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N q αχ m A z :=
  (Complex.pos_iff.1 (det_towerBlockedOperator_pos L hσ hw0 hwb hρ hL hk N q αχ hm A _)).1

/-- **The weight of the blocked operator on the tower is its determinant at a positive lattice
mass** (QED3_supplement.tex l.4448–4451, l.4562–4568): the determinant is real, so no real part
is taken. -/
theorem ofReal_towerBlockedWeight {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (z : TowerBasisIndex (Fin 3) L κ N k → ℝ) :
    ((towerBlockedWeight L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N q αχ m A z : ℝ) :
        ℂ) =
      (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
        fun i l ↦ towerFluctOfBasis (Fin 3) L b k N z ⟨i, l⟩).det :=
  Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans
    (Complex.pos_iff.1 (det_towerBlockedOperator_pos L hσ hw0 hwb hρ hL hk N q αχ hm A _)).2)

end BlockedWeight

/-! ### The box law and the mean at charge zero -/

section Reading

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))

/-- **The box law of the tower at charge zero is a probability measure** (QED3_supplement.tex
l.4448–4451, l.4458–4460 at `q = 0`): for the doubled spins `γ_μ = diag(σ_μ, -σ_μ)` with
Hermitian `σ`, nonnegative balanced weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1`, positive box radii and a
positive lattice mass, the weight of the blocked operator is a positive constant and the box law
with this weight is a probability measure, whatever the boundary character and the terminal
field. -/
theorem isProbabilityMeasure_towerBoxLaw_charge_zero {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] {qb : Fin k → ℝ} (hqb : ∀ i, 0 < qb i)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    IsProbabilityMeasure (towerBoxLaw (Fin 3) L k N qb fun z ↦
      towerBlockedWeight L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N 0 αχ m A z) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (blockedOperatorC (n := 2)
      (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
      (towerBlockMap L k N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
      (fun _ ↦ 1) (fun _ ↦ 1)).det.re := ⟨_, rfl⟩
  have hWpos : 0 < W := by
    rw [hW]
    exact (Complex.pos_iff.1 (det_blockedOperatorC_one_pos (ZMod.torusCast (towerSize L N k))
      hσ hw0 hwb hρ (towerBlockMap L k N) hη hb.le hμ)).1
  have hwt : (fun z ↦ towerBlockedWeight L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N 0
      αχ m A z) = fun _ ↦ W := by
    funext z
    rw [towerBlockedWeight, towerBlockedOperator_charge_zero, hW]
  have hprob : IsProbabilityMeasure (towerBoxLaw (Fin 3) L (κ := κ) k N qb fun _ ↦ W) := by
    refine isProbabilityMeasure_towerBoxLaw k N qb _ ?_ ?_
    · simp only [towerWeightedGaussian, withDensity_const, Measure.smul_apply, smul_eq_mul,
        pi_gaussianReal_towerBox]
      exact mul_ne_zero (ENNReal.ofReal_pos.2 hWpos).ne' (Finset.prod_ne_zero_iff.2 fun i _ ↦
        pow_ne_zero _ (gaussianReal_Icc_pos (hqb i)).ne')
    · simp only [towerWeightedGaussian, withDensity_const, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [hwt]
  exact hprob

/-- **The mean of the quadratic form of the coarse operator of the tower at charge zero**
(QED3_supplement.tex l.4448–4451, l.4458–4466, l.4577–4580 at `q = 0`): for the doubled spins
`γ_μ = diag(σ_μ, -σ_μ)` with Hermitian `σ`, nonnegative balanced weights, `ρ ≥ 0`, `L > 1`,
`k ≥ 1`, positive box radii and a positive lattice mass, the mean of `⟨v, 𝒟(ζ) v⟩` under the box
law with the weight of the blocked operator, at a vector `v = 1 ⊗ u` constant in the site, is
exactly `(b_k μ / (μ + b_k)) ⟨v, v⟩`, `μ = L^k m`, whatever the boundary character and the
terminal field. -/
theorem towerMeanForm_charge_zero {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    {qb : Fin k → ℝ} (hqb : ∀ i, 0 < qb i) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ}
    (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (u : s ⊕ s → ℂ) :
    towerMeanForm L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb 0 αχ m A
        (fun e ↦ u e.2) =
      ((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
        ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) *
          (star (fun e : (Fin 3 → ZMod N) × (s ⊕ s) ↦ u e.2) ⬝ᵥ
            fun e : (Fin 3 → ZMod N) × (s ⊕ s) ↦ u e.2) := by
  have hγ : ∀ μ, (fromBlocks (σ μ) 0 0 (-σ μ)).IsHermitian := fun μ ↦
    (hσ μ).fromBlocks (by simp) (hσ μ).neg
  have := isProbabilityMeasure_towerBoxLaw_charge_zero L b hσ hw0 hwb hρ hL hk N hqb αχ hm A
  rw [towerMeanForm]
  simp only [towerCoarseOperator_charge_zero_mulVec_const L _ w ρ hγ hw0 hwb hρ hL hk N αχ hm A
    _ u, dotProduct_smul, smul_eq_mul, integral_const, probReal_univ, one_smul]

end Reading

/-! ### At the chamber spin matrices and the standard weights -/

section ChamberData

variable (L : ℕ) [NeZero L]

variable {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))

/-- **The weight of the blocked operator on the tower is positive at a positive lattice mass,
at the chamber spin matrices and the standard weights** (QED3_supplement.tex l.4448–4451,
l.4458–4460): no clipping is needed. -/
theorem towerBlockedWeight_chamberGamma_standard_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {m : ℝ} (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (z : TowerBasisIndex (Fin 3) L κ N k → ℝ) :
    0 < towerBlockedWeight L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b k N q αχ m A z :=
  towerBlockedWeight_pos L b isHermitian_pauli (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hρ hL hk N q αχ hm A z

/-- **The weight of the blocked operator on the tower is its determinant at a positive lattice
mass, at the chamber spin matrices and the standard weights** (QED3_supplement.tex
l.4448–4451, l.4562–4568): the determinant is real, so no real part is taken. -/
theorem ofReal_towerBlockedWeight_chamberGamma_standard {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {m : ℝ} (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (z : TowerBasisIndex (Fin 3) L κ N k → ℝ) :
    ((towerBlockedWeight L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b k N q αχ m A z : ℝ) : ℂ) =
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A
        fun i l ↦ towerFluctOfBasis (Fin 3) L b k N z ⟨i, l⟩).det :=
  ofReal_towerBlockedWeight L b isHermitian_pauli (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hρ hL hk N q αχ hm A z

/-- **The box law of the tower at charge zero is a probability measure, at the chamber spin
matrices and the standard weights** (QED3_supplement.tex l.4448–4451, l.4458–4460 at `q = 0`):
for `ρ ≥ 0`, `L > 1`, `k ≥ 1`, positive box radii and a positive lattice mass. -/
theorem isProbabilityMeasure_towerBoxLaw_chamberGamma_standard_charge_zero {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {qb : Fin k → ℝ}
    (hqb : ∀ i, 0 < qb i) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    IsProbabilityMeasure (towerBoxLaw (Fin 3) L k N qb fun z ↦
      towerBlockedWeight L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b k N 0 αχ m A z) :=
  isProbabilityMeasure_towerBoxLaw_charge_zero L b isHermitian_pauli
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL hk N hqb αχ hm A

/-- **The mean of the quadratic form of the coarse operator of the tower at charge zero, at the
chamber spin matrices and the standard weights** (QED3_supplement.tex l.4448–4451, l.4458–4466,
l.4577–4580 at `q = 0`): for `ρ ≥ 0`, `L > 1`, `k ≥ 1`, positive box radii and a positive
lattice mass, the mean of `⟨v, 𝒟(ζ) v⟩` under the box law with the weight of the blocked
operator, at a vector `v = 1 ⊗ u` constant in the site, is exactly
`(b_k μ / (μ + b_k)) ⟨v, v⟩`, `μ = L^k m`. -/
theorem towerMeanForm_chamberGamma_standard_charge_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {qb : Fin k → ℝ} (hqb : ∀ i, 0 < qb i)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (u : Fin 2 ⊕ Fin 2 → ℂ) :
    towerMeanForm L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b k N qb 0 αχ m A (fun e ↦ u e.2) =
      ((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
        ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) *
          (star (fun e : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ u e.2) ⬝ᵥ
            fun e : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ u e.2) :=
  towerMeanForm_charge_zero L b isHermitian_pauli (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hρ hL hk N hqb αχ hm A u

end ChamberData

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerBoxLaw_const_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerBoxLaw_const_mul

/-- info:
'AbelianGauge.isProbabilityMeasure_towerBoxLaw_charge_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.isProbabilityMeasure_towerBoxLaw_charge_zero

/-- info:
'AbelianGauge.towerMeanForm_charge_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerMeanForm_charge_zero

/-- info:
'AbelianGauge.towerMeanForm_chamberGamma_standard_charge_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerMeanForm_chamberGamma_standard_charge_zero
