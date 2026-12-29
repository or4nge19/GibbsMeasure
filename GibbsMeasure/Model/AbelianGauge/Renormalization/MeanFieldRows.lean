/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedWalkHolder
public import GibbsMeasure.Model.ChamberDirac.CoarseFamiliesComplex
public import GibbsMeasure.Model.ChamberDirac.TerminalInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.MeanFieldDifference
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedPerturbationLeft
public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderRowBounds

/-!
# Row bounds of the exact field map at complex connections

Reductions (NOT the source statements: the carrier's `ℓ¹`-weighted pair-row norm and existential
constants, uncalibrated to `N_γ` and the printed `a'`, Divergences DEF-W111-SCALE (13)) of FBM1
Propositions 4.1 and 4.3 at complex connections (three dimensions, `s'' = 1`), stated for the exact
field map `H_k = meanFieldC` of the fine block operator. NLM1 Theorem 1.1 (i) assumes these bounds.

* `exists_inv_and_holder_le_of_perturbation`: with constants chosen before the volume, the block
  sides and the data, every matrix `F'` within `v` of the real blocked operator `F`, in the
  weighted row norm of decay `ϑ / ℓ₁`, with `v · 2⁵ C ℓ₁ ≤ 1/2`, is invertible. Its inverse has
  weighted rows at most `2 · 2⁵ C ℓ₁`, and its Hölder rows on short pairs are at most
  `2 · 16 (2 + 2 θ + 3 π) C ℓ₁`. The proof combines the walk expansion of `F⁻¹`
  (`exists_isUnit_and_hasSum_walkProd_blockedChamberDirac`) and its Hölder bound
  (`exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk`) with the
  perturbation lemmas `Matrix.isUnit_add_and_weightedRowNorm_ringInverse_add_le` and
  `Matrix.weightedRowNorm_mul_ringInverse_add_le`.
* `exists_sum_norm_meanFieldC_le`: the instance at `meanFieldC`. Complex data are given by the
  fine operator `chamberDiracC` and the phases `ψ` of the unit blocks, within `v₁` and `v₂` of
  the real reference. Then the fine block operator is invertible, the rows of `H_k` are at most
  `η b c₁ · 2 · 2⁵ C ℓ₁`, and the Hölder rows `δ_U H_k` on short pairs are at most
  `η b c₁ · 2 · 16 (2 + 2 θ + 3 π) C ℓ₁`. These are the hypotheses `hH`, `hshort` of
  `Matrix.sum_norm_holderQuotient_mul_rows_le_four_mul` for `H = meanFieldC`.

The barred map `H̄_k` and `Γ_k` at complex connections are `barWeakenedMeanField`
(WeakenedChargeConjugation) and `weakenedCovariance` with `WeakenedCovarianceGaugeBounds`
(WeakenedCovarianceGauge); their rows are `Extraction.sum_norm_evalMatrix_weakenedMeanField_le` and
`Extraction.sum_norm_evalMatrix_weakenedMeanField_mul_weakenedCovariance_le`.

## References

* FBM1: *Chamber fermion locality and local integration*, Propositions 3.3, 4.1 and 4.3.
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix Metric
open scoped Kronecker NNReal

namespace AffineSignedPerm

section Walk

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The inverse and Hölder bounds of a perturbation of the blocked operator** (reduction of FBM1
Propositions 3.3 and 4.3 at `s = 1`, NOT the source statements: the carrier's `ℓ¹`-weighted pair-row
norm and existential constants, uncalibrated to `N_γ` and the printed `a'`, Divergences
DEF-W111-SCALE (13); three dimensions, at complex data; the short pairs are FBM1's and in addition
`d_X = 1`): in the setting of the walk expansion, with one set of constants, every matrix `F'` with
`N(F' - F) ≤ v`, `v · 2⁵ C ℓ₁ ≤ 1/2`, `F` the real blocked operator, is invertible with
`N(F'⁻¹) ≤ 2 · 2⁵ C ℓ₁`, and for every family `Q` of short pairs and phases `U` as in
`exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk`,
`N(δ_U F'⁻¹) ≤ 2 · 16 (2 + 2 θ + 3 π) C ℓ₁`
(`Matrix.isUnit_add_and_weightedRowNorm_ringInverse_add_le`,
`Matrix.weightedRowNorm_mul_ringInverse_add_le`). -/
theorem exists_inv_and_holder_le_of_perturbation
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (2 : ℝ) ^ (2 + 3) * CC * (C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      ∀ (F' : Matrix (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s)
        (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ℂ) (v : ℝ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (F' - blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤ v →
      v * (2 ^ (2 + 3) * (C * ℓ₁)) ≤ 1 / 2 →
      IsUnit F' ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (Ring.inverse F') : ℝ) ≤ 2 * (2 ^ (2 + 3) * (C * ℓ₁)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (Matrix.holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
              Ring.inverse F') : ℝ) ≤
        2 * (16 * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁)) := by
  obtain ⟨ϑ₁, hϑ₁, C₁, hC₁, CV₁, hCV₁, CC₁, hCC₁, hW⟩ :=
    exists_isUnit_and_hasSum_walkProd_blockedChamberDirac γ w ρ (by norm_num) hγ hγγ hw hρ hw0
      L hb hκ (s := s)
  obtain ⟨ϑ₂, hϑ₂, C₂, hC₂, CV₂, hCV₂, CC₂, hCC₂, hH⟩ :=
    exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk γ w ρ hγ hγγ hw
      hρ hw0 L hb hκ (s := s) hα0 hα1
  refine ⟨min ϑ₁ ϑ₂, lt_min hϑ₁ hϑ₂, max C₁ C₂, le_max_of_le_left hC₁, max CV₁ CV₂,
    le_max_of_le_left hCV₁, max CC₁ CC₂, le_max_of_le_left hCC₁, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt
      β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM u φ₁'
        φL g δ hδ
      hu hφ₁ hφL hsmall Q _ fst snd hshort U θ hU F' v hv hvC ↦ ?_⟩
  have hℓ₁0 : (0 : ℝ) ≤ ℓ₁ := Nat.cast_nonneg _
  have hC0 : 0 ≤ max C₁ C₂ := le_max_of_le_left hC₁
  have hCℓ0 : 0 ≤ 2 ^ (2 + 3) * (max C₁ C₂ * ℓ₁) := mul_nonneg (by norm_num) (mul_nonneg hC0 hℓ₁0)
  have hCC0 : 0 ≤ (2 : ℝ) ^ (2 + 3) * max CC₁ CC₂ :=
    mul_nonneg (by norm_num) (le_max_of_le_left hCC₁)
  have hC₁ℓ : C₁ * ℓ₁ ≤ max C₁ C₂ * ℓ₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ₁0
  have hC₂ℓ : C₂ * ℓ₁ ≤ max C₁ C₂ * ℓ₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ₁0
  have hM₁ : (2 : ℝ) ^ (2 + 3) * CC₁ * (C₁ * ℓ₁) ≤ sc :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hC₁ℓ
      (mul_nonneg hC₁ hℓ₁0) hCC0) hM
  have hM₂ : (2 : ℝ) ^ (2 + 3) * CC₂ * (C₂ * ℓ₁) ≤ sc :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hC₂ℓ
      (mul_nonneg hC₂ hℓ₁0) hCC0) hM
  have hCVδ : 0 ≤ max CV₁ CV₂ * δ := mul_nonneg (le_max_of_le_left hCV₁) hδ
  have hsmall₁ : CV₁ * δ * (C₁ * ℓ₁) ≤ 1 / 2 :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ) hC₁ℓ
      (mul_nonneg hC₁ hℓ₁0) hCVδ) hsmall
  have hsmall₂ : CV₂ * δ * (C₂ * ℓ₁) ≤ 1 / 2 :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ) hC₂ℓ
      (mul_nonneg hC₂ hℓ₁0) hCVδ) hsmall
  obtain ⟨hFu, -, hFN⟩ := hW N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse
    m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM₁ u φ₁' φL g δ hδ hu hφ₁ hφL hsmall₁
  have hHQ := hH N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc
    K hNK hdvd hodd hN3 hsc hM₂ u φ₁' φL g δ hδ hu hφ₁ hφL hsmall₂ Q fst snd hshort U θ hU
  have hϑ0 : 0 ≤ min ϑ₁ ϑ₂ / ℓ₁ := div_nonneg (le_min hϑ₁.le hϑ₂.le) hℓ₁0
  have hd0 (x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) : 0 ≤ torusDist x.1.1 x'.1.1 := by
    unfold torusDist
    positivity
  have hd0' (r : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) :
      0 ≤ torusDist (fst r.1).1 x'.1.1 := by
    unfold torusDist
    positivity
  have hexp {ϑ' d : ℝ} (hϑ' : min ϑ₁ ϑ₂ ≤ ϑ') (hd : 0 ≤ d) :
      Real.exp (min ϑ₁ ϑ₂ / ℓ₁ * d) ≤ Real.exp (ϑ' / ℓ₁ * d) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hϑ' hℓ₁0) hd)
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set wt := expWeight (min ϑ₁ ϑ₂ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hwtdef
  set wt' := expWeight (min ϑ₁ ϑ₂ / ℓ₁)
    (fun (r : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst r.1).1 x'.1.1) with hwt'def
  set HQ := Matrix.holderQuotient (s := s) fst snd
    (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U with hHQdef
  have hFN' : (weightedRowNorm wt (Ring.inverse F) : ℝ) ≤ 2 ^ (2 + 3) * (max C₁ C₂ * ℓ₁) := by
    refine le_trans (NNReal.coe_le_coe.2 (weightedRowNorm_mono (fun x x' ↦ ?_) fun _ _ ↦ le_rfl))
      (hFN.trans (mul_le_mul_of_nonneg_left hC₁ℓ (by norm_num)))
    rw [hwtdef, ← NNReal.coe_le_coe, coe_expWeight, coe_expWeight]
    exact hexp (min_le_left _ _) (hd0 x x')
  have hHQ' : (weightedRowNorm wt' (HQ * Ring.inverse F) : ℝ) ≤
      16 * (2 + 2 * θ + 3 * Real.pi) * (max C₁ C₂ * ℓ₁) := by
    rw [← nonsing_inv_eq_ringInverse]
    refine le_trans (NNReal.coe_le_coe.2 (weightedRowNorm_mono (fun r x' ↦ ?_) fun _ _ ↦ le_rfl))
      (hHQ.trans (mul_le_mul_of_nonneg_left hC₂ℓ (by positivity)))
    rw [hwt'def, ← NNReal.coe_le_coe, coe_expWeight, coe_expWeight]
    exact hexp (min_le_right _ _) (hd0' r x')
  have hw0' : ∀ i j, wt i j ≠ 0 := expWeight_ne_zero _ _
  have hwm : ∀ i j k, wt i k ≤ wt i j * wt j k :=
    expWeight_le_mul hϑ0 fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hw'm : ∀ q b c, wt' q c ≤ wt' q b * wt b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑ0
  have hv0 : 0 ≤ v := le_trans (NNReal.coe_nonneg _) hv
  have hCN : weightedRowNorm wt (Ring.inverse F) ≤ (2 ^ (2 + 3) * (max C₁ C₂ * ℓ₁)).toNNReal :=
    (Real.le_toNNReal_iff_coe_le hCℓ0).2 hFN'
  have hVN : weightedRowNorm wt (F' - F) ≤ v.toNNReal := (Real.le_toNNReal_iff_coe_le hv0).2 hv
  have hCη : v.toNNReal * (2 ^ (2 + 3) * (max C₁ C₂ * ℓ₁)).toNNReal ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hv0, Real.coe_toNNReal _ hCℓ0]
    push_cast
    linarith
  have hF'eq : F + (F' - F) = F' := add_sub_cancel _ _
  obtain ⟨hU', hN'⟩ := isUnit_add_and_weightedRowNorm_ringInverse_add_le hw0' hwm hFu hCN hVN hCη
  have hHQN := weightedRowNorm_mul_ringInverse_add_le hw0' hwm hw'm hFu hCN hVN hCη HQ
  rw [hF'eq] at hU' hN' hHQN
  refine ⟨hU', ?_, ?_⟩
  · have h := NNReal.coe_le_coe.2 hN'
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hCℓ0] at h
    exact_mod_cast h
  · have h := NNReal.coe_le_coe.2 hHQN
    rw [NNReal.coe_mul] at h
    calc _ ≤ ((2 : ℝ≥0) : ℝ) * (weightedRowNorm wt' (HQ * Ring.inverse F) : ℝ) := h
      _ ≤ 2 * (16 * (2 + 2 * θ + 3 * Real.pi) * (max C₁ C₂ * ℓ₁)) := by
        push_cast
        exact mul_le_mul_of_nonneg_left hHQ' (by norm_num)

/-- **Reduction of FBM1 Propositions 4.1 and 4.3 at the exact field map at complex connections,
with the weighted rows of the fine inverse and of its Hölder quotient** (NOT the source statements:
the carrier's `ℓ¹`-weighted pair-row norm and existential constants, uncalibrated to `N_γ` and the
printed `a'`, Divergences DEF-W111-SCALE (13); three dimensions, `s'' = 1`). At the data of
`exists_sum_norm_meanFieldC_le` (its first conjunct, which is that statement): the fine inverse
`S = F_k⁻¹` has weighted rows at most `η · 2 · 2⁵ C ℓ₁`, and the Hölder quotient `δ_U S` on every
family of short pairs has rows at most `η · 2 · 16 (2 + 2 θ + 3 π) C ℓ₁`, both in the weight
`e^{(ϑ/ℓ₁) d₁}` of the `ℓ¹` distance of the fine sites (from the first point of the pair): the
decaying forms of the propagator entries `|S_*|` and `|δ_{α,A} S_*|` (short) that the localised
terminal input uses. Proof: as `exists_sum_norm_meanFieldC_le`, with `F_k⁻¹ = η F'⁻¹` and the
weighted bounds of `exists_inv_and_holder_le_of_perturbation`. -/
theorem exists_sum_norm_meanFieldC_le_and_weightedRowNorm_inv
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {bmax κ : ℝ} (hb : 0 ≤ bmax) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α <
      1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ η b μ : ℝ, 0 < η → κ ≤ ℓ₁ * (η * b) → ℓ₁ * (η * b) ≤ bmax → 0 ≤ η * μ →
      η * μ ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (2 : ℝ) ^ (2 + 3) * CC * (C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      ∀ (z : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) (ψ : (Fin 3 → ZMod N) → ℂˣ)
        (v₁ v₂ c₁ : ℝ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (chamberDiracC p γ w ρ (η * μ + ρ / 2 * ∑ i, w i) z -
            chamberDirac p γ w ρ (η * μ + ρ / 2 * ∑ i, w i) u) : ℝ) ≤ v₁ →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockLiftUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
              (fun v ↦ ψ v.1) *
            blockAverageUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
              (fun v ↦ ψ v.1) - blockMean (fun v ↦ β₁ v.1) φ₁') : ℝ) ≤ v₂ →
      (v₁ + η * b * v₂) * (2 ^ (2 + 3) * (C * ℓ₁)) ≤ 1 / 2 →
      0 ≤ c₁ → (∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) →
      (IsUnit (blockedOperatorC p γ w ρ β₁ η b μ z ψ).det ∧
      (∀ a, ∑ j, ‖meanFieldC p γ w ρ β₁ η b μ z ψ a j‖ ≤
        η * b * c₁ * (2 * (2 ^ (2 + 3) * (C * ℓ₁)))) ∧
      ∀ q, ∑ j, ‖(Matrix.holderQuotient (s := s) fst snd
          (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
            meanFieldC p γ w ρ β₁ η b μ z ψ) q j‖ ≤
        η * b * c₁ * (2 * (16 * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁)))) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedOperatorC p γ w ρ β₁ η b μ z ψ)⁻¹ : ℝ) ≤
        η * (2 * (2 ^ (2 + 3) * (C * ℓ₁))) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (Matrix.holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
              (blockedOperatorC p γ w ρ β₁ η b μ z ψ)⁻¹) : ℝ) ≤
        η * (2 * (16 * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hP⟩ := exists_inv_and_holder_le_of_perturbation γ w ρ
    hγ hγγ hw hρ hw0 L hb hκ hα0 hα1
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ
    hΓ hΓΓ
    η b μ hη hκb hbb hμ0 hμ1 sc K _ hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q _
      fst snd
    hshort U θ hU z ψ v₁ v₂ c₁ hv₁ hv₂ hvC hc₁ hψ ↦ ?_⟩
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hηb : 0 < η * b := by
    by_contra h
    have h' := not_lt.1 h
    nlinarith
  set c : Bool × Bool → ℂ := fun _ ↦ ((η * b : ℝ) : ℂ) with hcdef
  have hdisk : ∀ a, ‖c a‖ ^ 2 ≤ bmax / ℓ₁ * (c a).re := fun a ↦ by
    simp only [hcdef, Complex.norm_real, Real.norm_of_nonneg hηb.le, Complex.ofReal_re]
    rw [sq, div_mul_eq_mul_div, le_div_iff₀ hℓ₁0]
    nlinarith
  have hfine : ∀ σ, 0 ≤ (c (σ, false)).re := fun σ ↦ by simp [hcdef, hηb.le]
  have hcoarse : ∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re := fun σ ↦ by
    simp only [hcdef, Complex.ofReal_re]
    rw [div_le_iff₀ hℓ₁0]
    linarith
  set P₁ := blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
      (fun v ↦ ψ v.1) *
    blockAverageUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
      (fun v ↦ ψ v.1) with hP₁def
  set F' := chamberDiracC p γ w ρ (η * μ + ρ / 2 * ∑ i, w i) z + ((η * b : ℝ) : ℂ) • P₁
    with hF'def
  have hF'F : F' - blockedChamberDirac γ w ρ p (η * μ + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
      (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c =
      (chamberDiracC p γ w ρ (η * μ + ρ / 2 * ∑ i, w i) z -
        chamberDirac p γ w ρ (η * μ + ρ / 2 * ∑ i, w i) u) +
        ((η * b : ℝ) : ℂ) • (P₁ - blockMean (fun v ↦ β₁ v.1) φ₁') := by
    rw [blockedChamberDirac, hcdef, ChamberDirac.sum_smul_penaltyPiece_const, hF'def, smul_sub]
    abel
  have hv : (weightedRowNorm (expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
      (F' - blockedChamberDirac γ w ρ p (η * μ + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤
      v₁ + η * b * v₂ := by
    rw [hF'F]
    refine (NNReal.coe_le_coe.2 weightedRowNorm_add_le).trans ?_
    rw [NNReal.coe_add]
    refine add_le_add hv₁ ((NNReal.coe_le_coe.2 (weightedRowNorm_smul_le _ _ _)).trans ?_)
    rw [NNReal.coe_mul, coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg hηb.le]
    exact mul_le_mul_of_nonneg_left hv₂ hηb.le
  obtain ⟨hU', hN', hHQ'⟩ := hP N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse (η * μ) hμ0 hμ1 sc K hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q fst
      snd
    hshort U θ hU F' (v₁ + η * b * v₂) hv hvC
  have hη' : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  have hBO : blockedOperatorC p γ w ρ β₁ η b μ z ψ = (η : ℂ)⁻¹ • F' := by
    rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ β₁ η b μ z ψ hw hη.ne',
      ChamberDirac.terminalFineMaps, hF'def, add_comm (ρ / 2 * ∑ i, w i) (η * μ)]
  have hleft : ((η : ℂ) • Ring.inverse F') * blockedOperatorC p γ w ρ β₁ η b μ z ψ = 1 := by
    rw [hBO, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hη', one_smul,
      Ring.inverse_mul_cancel _ hU']
  have hright : blockedOperatorC p γ w ρ β₁ η b μ z ψ * ((η : ℂ) • Ring.inverse F') = 1 := by
    rw [hBO, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hη', one_smul,
      Ring.mul_inverse_cancel _ hU']
  have hinv : (blockedOperatorC p γ w ρ β₁ η b μ z ψ)⁻¹ = (η : ℂ) • Ring.inverse F' :=
    Matrix.inv_eq_left_inv hleft
  set Q' := blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
    (fun v ↦ ψ v.1) with hQ'def
  have hMF : meanFieldC p γ w ρ β₁ η b μ z ψ = ((η * b : ℝ) : ℂ) • (Ring.inverse F' * Q') := by
    have h : meanFieldC p γ w ρ β₁ η b μ z ψ =
        (b : ℂ) • ((blockedOperatorC p γ w ρ β₁ η b μ z ψ)⁻¹ * Q') := rfl
    rw [h, hinv, Matrix.smul_mul, smul_smul]
    push_cast
    ring_nf
  have hnorm : ‖((η * b : ℝ) : ℂ)‖ = η * b := by
    rw [Complex.norm_real, Real.norm_of_nonneg hηb.le]
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  refine ⟨⟨Matrix.isUnit_det_of_right_inverse hright, fun a ↦ ?_, fun q ↦ ?_⟩, ?_, ?_⟩
  · rw [hMF]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, hnorm, ← Finset.mul_sum]
    have h1 := sum_norm_mul_blockLiftUnits_apply_le
      (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) (fun v ↦ ψ v.1)
      (fun v ↦ hψ v.1) (Ring.inverse F') a
    have h2 := NNReal.coe_le_coe.2 (sum_nnnorm_le_weightedRowNorm (A := Ring.inverse F')
      (w := expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
      (fun i j ↦ one_le_expWeight hϑℓ (by unfold torusDist; positivity)) a)
    simp only [NNReal.coe_sum, coe_nnnorm] at h2
    calc η * b * ∑ j, ‖(Ring.inverse F' * Q') a j‖
        ≤ η * b * (c₁ * (2 * (2 ^ (2 + 3) * (C * ℓ₁)))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (h2.trans hN') hc₁))
            hηb.le
      _ = _ := by ring
  · set HQ := Matrix.holderQuotient (s := s) fst snd
      (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U with hHQdef
    rw [hMF, Matrix.mul_smul, ← Matrix.mul_assoc]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, hnorm, ← Finset.mul_sum]
    have h1 := sum_norm_mul_blockLiftUnits_apply_le
      (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) (fun v ↦ ψ v.1)
      (fun v ↦ hψ v.1) (HQ * Ring.inverse F') q
    have h2 := NNReal.coe_le_coe.2 (sum_nnnorm_le_weightedRowNorm (A := HQ * Ring.inverse F')
      (w := expWeight (ϑ / ℓ₁)
        (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × s).1.1))
      (fun i j ↦ one_le_expWeight hϑℓ (by unfold torusDist; positivity)) q)
    simp only [NNReal.coe_sum, coe_nnnorm] at h2
    calc η * b * ∑ j, ‖(HQ * Ring.inverse F' * Q') q j‖
        ≤ η * b * (c₁ * (2 * (16 * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁)))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (h2.trans hHQ') hc₁))
            hηb.le
      _ = _ := by ring
  · rw [hinv]
    refine (NNReal.coe_le_coe.2 (weightedRowNorm_smul_le _ _ _)).trans ?_
    rw [NNReal.coe_mul, coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left hN' hη.le
  · rw [hinv, Matrix.mul_smul]
    refine (NNReal.coe_le_coe.2 (weightedRowNorm_smul_le _ _ _)).trans ?_
    rw [NNReal.coe_mul, coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left hHQ' hη.le

/-- **Reduction of FBM1 Propositions 4.1 and 4.3 at the exact field map at complex connections**
(NOT the source statements: the carrier's `ℓ¹`-weighted pair-row norm and existential constants,
uncalibrated to `N_γ` and the printed `a'`, Divergences DEF-W111-SCALE (13); three dimensions,
`s'' = 1`): the field map `H_k = meanFieldC` of the fine operator `η⁻¹ ∑ᵢ Δᵢ(z) + μ` and the block
maps of the complex phases `ψ` on the unit blocks `β₁`. With the constants of
`exists_inv_and_holder_le_of_perturbation`, for real reference data as there with the constant
penalty `c = η b` (`κ ≤ ℓ₁ η b ≤ b_max`) and mass `m = η μ`, and complex data whose chamber operator
is within `v₁` of the reference one and whose fine mean `Q♯(ψ) Q(ψ)` is within `v₂` of the reference
mean, `(v₁ + η b v₂) 2⁵ C ℓ₁ ≤ 1/2`, and `|ψ⁻¹| ≤ c₁`: the fine block operator is invertible, the
rows of `H_k` are at most `η b c₁ · 2 · 2⁵ C ℓ₁`, and the Hölder rows `δ_U H_k` on every family of
short pairs with phases as in `exists_inv_and_holder_le_of_perturbation` are at most
`η b c₁ · 2 · 16 (2 + 2 θ + 3 π) C ℓ₁`. These are the primitive bounds `hH` and `hshort` of
`Matrix.sum_norm_holderQuotient_mul_rows_le_four_mul` at `meanFieldC`. -/
theorem exists_sum_norm_meanFieldC_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {bmax κ : ℝ} (hb : 0 ≤ bmax) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α <
      1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ η b μ : ℝ, 0 < η → κ ≤ ℓ₁ * (η * b) → ℓ₁ * (η * b) ≤ bmax → 0 ≤ η * μ →
      η * μ ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (2 : ℝ) ^ (2 + 3) * CC * (C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      ∀ (z : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) (ψ : (Fin 3 → ZMod N) → ℂˣ)
        (v₁ v₂ c₁ : ℝ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (chamberDiracC p γ w ρ (η * μ + ρ / 2 * ∑ i, w i) z -
            chamberDirac p γ w ρ (η * μ + ρ / 2 * ∑ i, w i) u) : ℝ) ≤ v₁ →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockLiftUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
              (fun v ↦ ψ v.1) *
            blockAverageUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
              (fun v ↦ ψ v.1) - blockMean (fun v ↦ β₁ v.1) φ₁') : ℝ) ≤ v₂ →
      (v₁ + η * b * v₂) * (2 ^ (2 + 3) * (C * ℓ₁)) ≤ 1 / 2 →
      0 ≤ c₁ → (∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) →
      IsUnit (blockedOperatorC p γ w ρ β₁ η b μ z ψ).det ∧
      (∀ a, ∑ j, ‖meanFieldC p γ w ρ β₁ η b μ z ψ a j‖ ≤
        η * b * c₁ * (2 * (2 ^ (2 + 3) * (C * ℓ₁)))) ∧
      ∀ q, ∑ j, ‖(Matrix.holderQuotient (s := s) fst snd
          (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
            meanFieldC p γ w ρ β₁ η b μ z ψ) q j‖ ≤
        η * b * c₁ * (2 * (16 * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, H⟩ :=
    exists_sum_norm_meanFieldC_le_and_weightedRowNorm_inv γ w ρ hγ hγγ hw hρ hw0 L hb hκ hα0 hα1
  exact ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ
    hΓΓ η b μ hη hκb hbb hμ0 hμ1 sc K _ hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
    Q _ fst snd hshort U θ hU z ψ v₁ v₂ c₁ hv₁ hv₂ hvC hc₁ hψ ↦
    (H N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ η b μ hη hκb hbb hμ0 hμ1 sc K hNK hdvd hodd hN3 hsc
      hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q fst snd hshort U θ hU z ψ v₁ v₂ c₁ hv₁ hv₂ hvC hc₁
      hψ).1⟩

end Walk

end AffineSignedPerm

/-- info:
'AffineSignedPerm.exists_sum_norm_meanFieldC_le_and_weightedRowNorm_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.exists_sum_norm_meanFieldC_le_and_weightedRowNorm_inv
