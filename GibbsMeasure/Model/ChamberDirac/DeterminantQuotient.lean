/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantDomain
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# The symmetrized determinant quotient on `G̃_k`

The second identity of FBM1 (eq:local-determinant-quotient) (QED3.tex 31a47c5 l.8290–8292,
proof l.8382–8398): on FBM1's domain `G̃_k` the normalized determinant `δZ_k(A) / δZ_k(0)` is
`exp (∑_X (E^d_k(X, A) - E^d_k(X, 0)))` with the symmetrized terms `E^d_k`, without a choice of
logarithm branch.

## Main results

* `IsLocallyGaugeBounded.smul`: `G̃_k` is star-shaped (closed under `A ↦ c A`, `0 ≤ c ≤ 1`).
* `coarseDetC_coarseTransportMap_neg`, `conj_coarseDetC_coarseTransportMap_star`: FBM1's
  `δZ_k(-A) = δZ_k(A) = conj δZ_k(Ā)` at the transported coarse mean `P_L(A)` (QED3.tex 31a47c5
  l.8384–8387), from the coarse determinant one level up with the untransported mean `Π`
  (`coarseDetC_succ_torusLift_eq`).
* `exists_chargeCeiling_coarseDetC_div_eq_exp_sum_symmetrizedTerm`: **reduction of the second
  identity of FBM1 (eq:local-determinant-quotient) at `k ≥ 1`** to a charge conjugation `V` and a
  complex conjugation `W` of the spin matrices (periodic boundary, carrier threshold `M₀`; NOT
  the source statement — Divergences rows DEF-W111-SCALE, DEF-W111-CHAR).
* `exists_chargeConjugation_fromBlocks_pauli`: the witnesses `V = C = σ₂ ⊕ σ₂` and
  `W = γ₅ C` (QED3.tex 31a47c5 l.1124, l.8386) at FBM1's `γ_μ = diag(σ_μ, -σ_μ)` and
  `γ₅ = (0 1; 1 0)` (l.742–745, l.6477–6479).

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.1; QED3.tex 31a47c5
  `prop:local-determinant-expansion`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell EuclideanSpace

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **`G̃_k` is star-shaped**: it is closed under `A ↦ c A` for `0 ≤ c ≤ 1` (QED3.tex 31a47c5
l.7215–7218: the real part, the gauge representatives and the potentials scale together; the
proof of `prop:local-determinant-expansion` uses that `G̃_k` is star-shaped, l.8376–8377). -/
theorem IsLocallyGaugeBounded.smul {n N M : ℕ} {R t c : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (h : IsLocallyGaugeBounded n N M R t B)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : IsLocallyGaugeBounded n N M R t (c • B) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  have key : ∀ x : ℝ, 0 ≤ x → (n : ℝ) * x ≤ t → (n : ℝ) * (c * x) ≤ t := fun x hx hxt ↦
    (le_of_eq (by ring)).trans ((mul_le_of_le_one_left (by positivity) hc1).trans hxt)
  refine ⟨c • B₀, c • B₁, by rw [hB, smul_add], fun l ↦ by simp [hre l], fun l ↦ ?_,
    fun z₀ ↦ ?_⟩
  · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact key _ (norm_nonneg _) (hB₁ l)
  · obtain ⟨ν, hν⟩ := h₀ z₀
    refine ⟨c • ν, fun y hy μ hyμ ↦ ?_⟩
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul,
      ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact key _ (norm_nonneg _) (hν y hy μ hyμ)

end LatticeGauge.Abelian

namespace AffineSignedPerm

section Transported

open ZMod LatticeGauge LatticeGauge.Abelian Complex
open scoped Kronecker

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The unit blocks of the torus have `ℓ₁^{n+1} |G|` chamber sites**: the block-cardinality
hypothesis `hN` of `coarseDetC_neg` at the unit blocks `torusCoarse (L^k) (L N')`. -/
theorem card_filter_torusCoarse_fst {L N' : ℕ} [NeZero L] [NeZero N'] (k : ℕ)
    (e : Fin (n + 1) → ZMod (L * N')) :
    #{v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k) (L * N') v.1 = e} =
        (L ^ k) ^ Fintype.card (Fin (n + 1)) * Fintype.card (SignedPerm (Fin (n + 1))) := by
  rw [← card_filter_torusCoarse_eq (ι := Fin (n + 1)) (L := L ^ k) (N' := L * N') e]
  exact card_filter_fst_eq_mul (C := SignedPerm (Fin (n + 1)))
    fun x : Fin (n + 1) → ZMod (L ^ k * (L * N')) ↦ torusCoarse (L ^ k) (L * N') x = e

omit [Fintype s] in
/-- The untransported coarse mean `Π` is symmetric. -/
theorem transpose_blockMean_one {V B : Type*} [Fintype V] [DecidableEq B] (β : V → B) :
    (blockMean (s := s) β 1)ᵀ = blockMean β 1 := by
  rw [blockMean_one, transpose_blockMeanUnits]
  congr 1

omit [Fintype s] in
/-- The untransported coarse mean `Π` is real. -/
theorem map_conj_blockMean_one {V B : Type*} [Fintype V] [DecidableEq B] (β : V → B) :
    (blockMean (s := s) β 1).map (starRingEnd ℂ) = blockMean β 1 := by
  have h := (isHermitian_blockMean_one (s := s) β).eq
  rw [conjTranspose, transpose_blockMean_one] at h
  exact h

/-- **FBM1's `δZ_k(-A) = δZ_k(A)`** at the transported coarse mean `P_L(A)` (QED3.tex 31a47c5
l.8384–8385, the charge-conjugation transpose): with a charge conjugation `V` of the spin
matrices (`V V' = 1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = ±Γ`) and `F_∞(A)` invertible, on the torus
`(ℤ/L^k L N')^{n+1}` with the unit blocks `torusCoarse (L^k) (L N')`. Proof: `coarseDetC_neg` at
depth `k + 1` with the untransported mean `Π` (`coarseDetC_succ_torusLift_eq`). -/
theorem coarseDetC_coarseTransportMap_neg {L N' : ℕ} [NeZero L] [NeZero N'] (k : ℕ) (M : ℝ)
    (Γ : Matrix s s ℂ) {b c a q : ℝ} (hb : 0 < b) (hc : 0 ≤ c) {V V' : Matrix s s ℂ}
    (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
    (hF : IsUnit (blockedChamberDiracC γ w ρ (torusCast (L ^ k * (L * N'))) M (expLinkC q A)
      (1 ⊗ₖ Γ)
      (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦ torusCoarse (L ^ k) (L * N') v.1)
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) A) *
          blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) A))
      (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦ torusCoarse (L ^ k) (L * N') v.1)
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) A) *
          blockMeanUnits (torusCoarse L N') (expPhaseC q
            (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) A) *
          blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) A))
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det) :
    coarseDetC γ w ρ (torusCast (L ^ k * (L * N'))) M (torusCoarse (L ^ k) (L * N')) Γ
        (blockMeanUnits (torusCoarse L N') (expPhaseC q
          (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) (-A)))
        b c a q L k torusLift (-A) =
      coarseDetC γ w ρ (torusCast (L ^ k * (L * N'))) M (torusCoarse (L ^ k) (L * N')) Γ
        (blockMeanUnits (torusCoarse L N') (expPhaseC q
          (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) A))
        b c a q L k torusLift A := by
  refine (coarseDetC_succ_torusLift_eq γ w ρ k _ M Γ b c a q (-A)).symm.trans
    ((coarseDetC_neg γ w ρ _ M _ Γ _ b c a q L (k + 1) torusLift hb hc hV hγV hΓV
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (NeZero.ne L)))
        (Fintype.card_pos_iff.2 ⟨1⟩).ne') (card_filter_torusCoarse_fst k)
      (blockMean_mul_self _ _) (transpose_blockMean_one _) (kronecker_one_mul_blockMean _ _ _)
      (kronecker_one_mul_blockMean _ _ _) A ?_).trans
      (coarseDetC_succ_torusLift_eq γ w ρ k _ M Γ b c a q A))
  rw [expPhaseC_nestedPhaseMap_succ_torusLift L k _ q A,
    blockLiftUnits_mul_blockAverageUnits_mul_comp,
    blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp]
  exact hF

/-- **FBM1's `conj δZ_k(Ā) = δZ_k(A)`** at the transported coarse mean `P_L(A)` (QED3.tex
31a47c5 l.8384–8387, the spin matrix `ϰ = γ₅ C`): with the charge conjugation `V` of
`coarseDetC_coarseTransportMap_neg`, a complex conjugation `W` (`W W' = 1`,
`W conj(γ_μ) W' = γ_μ`, `W conj(Γ) W' = ±Γ`) and `F_∞(A)` invertible. Proof:
`conj_coarseDetC_star` at depth `k + 1` with `Π` (`coarseDetC_succ_torusLift_eq`). -/
theorem conj_coarseDetC_coarseTransportMap_star {L N' : ℕ} [NeZero L] [NeZero N'] (k : ℕ)
    (M : ℝ) (Γ : Matrix s s ℂ) {b c a q : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    {V V' W W' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ) (hW : W * W' = 1)
    (hγW : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓW : W * Γ.map (starRingEnd ℂ) * W' = Γ ∨ W * Γ.map (starRingEnd ℂ) * W' = -Γ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
    (hF : IsUnit (blockedChamberDiracC γ w ρ (torusCast (L ^ k * (L * N'))) M (expLinkC q A)
      (1 ⊗ₖ Γ)
      (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦ torusCoarse (L ^ k) (L * N') v.1)
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) A) *
          blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) A))
      (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦ torusCoarse (L ^ k) (L * N') v.1)
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) A) *
          blockMeanUnits (torusCoarse L N') (expPhaseC q
            (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) A) *
          blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) A))
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det) :
    starRingEnd ℂ (coarseDetC γ w ρ (torusCast (L ^ k * (L * N'))) M
        (torusCoarse (L ^ k) (L * N')) Γ (blockMeanUnits (torusCoarse L N') (expPhaseC q
          (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) (star A)))
        b c a q L k torusLift (star A)) =
      coarseDetC γ w ρ (torusCast (L ^ k * (L * N'))) M (torusCoarse (L ^ k) (L * N')) Γ
        (blockMeanUnits (torusCoarse L N') (expPhaseC q
          (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) A))
        b c a q L k torusLift A := by
  refine (congrArg (starRingEnd ℂ)
    (coarseDetC_succ_torusLift_eq γ w ρ k _ M Γ b c a q (star A))).symm.trans
    ((conj_coarseDetC_star γ w ρ _ M _ Γ _ b c a q L (k + 1) torusLift hb hc hV hγV hΓV hW hγW
      hΓW (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (NeZero.ne L)))
        (Fintype.card_pos_iff.2 ⟨1⟩).ne') (card_filter_torusCoarse_fst k)
      (blockMean_mul_self _ _) (transpose_blockMean_one _) (map_conj_blockMean_one _)
      (kronecker_one_mul_blockMean _ _ _) (kronecker_one_mul_blockMean _ _ _)
      (kronecker_one_mul_blockMean _ _ _) A ?_).trans
      (coarseDetC_succ_torusLift_eq γ w ρ k _ M Γ b c a q A))
  rw [expPhaseC_nestedPhaseMap_succ_torusLift L k _ q A,
    blockLiftUnits_mul_blockAverageUnits_mul_comp,
    blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp]
  exact hF

/-- **Input of `exists_chargeCeiling_localDeterminantExpansion_pos_level`, hence of the corrected
finals**: the reduction of FBM1 Proposition 6.1, the second identity of
eq:local-determinant-quotient, at `k ≥ 1` on `G̃_k` (periodic boundary, carrier threshold `M₀` — NOT
the source statement;
QED3.tex 31a47c5 l.8290–8292, proof l.8380–8398): with a charge conjugation `V` and a complex
conjugation `W` of the spin matrices (`V V' = 1`, `V (-γ_μᵀ) V' = γ_μ`, `W W' = 1`,
`W conj(γ_μ) W' = γ_μ`; at FBM1's matrices `exists_chargeConjugation_fromBlocks_pauli`), for every
bound `K_c` on the number of polymers per cube there are a charge ceiling `ē₀ > 0` and a
threshold `M₀` for `M = sc / L^{k₀}`, uniform in `b ∈ [b₀, b₁]`, such that for every `k₀`, every
`Γ` with `V Γᵀ V' = ±Γ`, `W conj(Γ) W' = ±Γ`, every `M ≥ M₀`, every charge `0 < e ≤ ē₀` and every
connection `A` of `G̃_k` with bound `e^{-1+ε}`,
`δZ_{k₀}(A) / δZ_{k₀}(0) = exp (∑_Z (E^d_{k₀}(Z, A) - E^d_{k₀}(Z, 0)))`, `E^d_{k₀}` the
symmetrized local determinant terms (`symmetrizedTerm`). Proof: the first identity
`exists_chargeCeiling_coarseDetC_eq_exp_sum_localDeterminantC` on `G̃_k`, continuity of
`t ↦ Ẽ_{k₀}(Z, t A)` from `exists_chargeCeiling_analyticAt_localDeterminantC` on the segment
(`IsLocallyGaugeBounded.smul`), `δZ_{k₀}(-A) = δZ_{k₀}(A) = conj δZ_{k₀}(Ā)`
(`coarseDetC_coarseTransportMap_neg`, `conj_coarseDetC_coarseTransportMap_star`) and
`div_eq_exp_sum_symmetrizedTerm_sub_of_segment`. -/
theorem exists_chargeCeiling_coarseDetC_div_eq_exp_sum_symmetrizedTerm (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL)
    {ε : ℝ} (hε : 0 < ε) {V V' W W' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (hW : W * W' = 1)
    (hγW : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ) :
    ∀ Kc : ℕ, ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ) →
      (W * Γ.map (starRingEnd ℂ) * W' = Γ ∨ W * Γ.map (starRingEnd ℂ) * W' = -Γ) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ'),
      (∀ k, #(X' k) ≤ Kc) → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
        (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      coarseDetC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
          (torusCoarse (L ^ k₀) (L * N')) Γ (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
          b bL ((L ^ k₀ : ℕ) : ℝ)⁻¹ e L k₀ torusLift A /
        coarseDetC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
          (torusCoarse (L ^ k₀) (L * N')) Γ (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) 0))
          b bL ((L ^ k₀ : ℕ) : ℝ)⁻¹ e L k₀ torusLift 0 =
        Complex.exp (∑ Z : Finset κ',
          (symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
              (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
              torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
                (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B)) X' Z B)
              A -
            symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
              (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
              torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
                (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B)) X' Z B)
              0)) := by
  intro Kc
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ := exists_chargeCeiling_coarseDetC_eq_exp_sum_localDeterminantC γ w ρ
    hn hγ hγγ hw hρ hw0 L hL hb₀ hb₀₁ hbL hε (s := s)
  obtain ⟨_ϑ, -, C, -, M₂, H₂⟩ := exists_chargeCeiling_analyticAt_localDeterminantC γ w ρ hn hγ
    hγγ hw hρ hw0 L hL hb₀ hb₀₁ hbL hε (s := s)
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂ 1 le_rfl Kc
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, max M₁ (M₂ * 1 ^ Kc), fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ hΓV
    hΓW m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM κ' _ _ X' hX' e he he₀ A hA ↦ ?_⟩
  have hb : 0 < b := hb₀.trans_le hb₀b
  have hδ := fun B hB ↦ H₁ b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
    ((le_max_left _ _).trans hM) κ' X' e he (he₀.trans (min_le_left _ _)) B hB
  have han := fun B hB Z ↦ (H₂ b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
    ((le_max_right _ _).trans hM) κ' X' hX' e he (he₀.trans (min_le_right _ _)) B hB Z).2.1
  refine div_eq_exp_sum_symmetrizedTerm_sub_of_segment
    (V := {B | IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀)
      ((5 * (sc / L ^ k₀) : ℕ) : ℝ) (e ^ (-1 + ε)) (fun l ↦ B (LatticeLink.equivCubicalCell l))})
    (fun B hB t ht ↦ IsLocallyGaugeBounded.smul hB ht.1 ht.2)
    (fun B hB ↦ IsLocallyGaugeBounded.neg hB) (fun B hB ↦ IsLocallyGaugeBounded.star hB) univ
    ?_ (Complex.exp_ne_zero _) ?_ (fun B hB ↦ (hδ B hB).2.1.trans (Complex.exp_add _ _)) ?_ ?_ hA
  · intro Z _ B hB t ht
    exact ((han (t • B) (IsLocallyGaugeBounded.smul hB ht.1 ht.2) Z).continuousAt.comp
      (f := fun t : ℝ ↦ t • B)
      (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
  · rw [← Complex.exp_conj, Complex.conj_ofReal]
  · exact fun B hB ↦ coarseDetC_coarseTransportMap_neg γ w ρ k₀ _ Γ hb hbL.le hV hγV hΓV B
      (hδ B hB).1
  · exact fun B hB ↦ conj_coarseDetC_coarseTransportMap_star γ w ρ k₀ _ Γ hb hbL.le hV hγV hΓV hW
      hγW hΓW B (hδ B hB).1

end Transported

section Witness

/-- **FBM1's charge and complex conjugations** (QED3.tex 31a47c5 l.1124: `C = σ₂ ⊕ σ₂`; l.8386:
`ϰ = γ₅ C`) at FBM1's spin matrices `γ_μ = diag(σ_μ, -σ_μ)` and `γ₅ = (0 1; 1 0)` (l.742–745,
l.6477–6479): `V = V' = C` and `W = W' = γ₅ C` satisfy the hypotheses on the spin matrices of
`exists_chargeCeiling_coarseDetC_div_eq_exp_sum_symmetrizedTerm`, with `V γ₅ᵀ V' = γ₅` and
`W conj(γ₅) W' = γ₅`. -/
theorem exists_chargeConjugation_fromBlocks_pauli :
    ∃ V V' W W' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, V * V' = 1 ∧
      (∀ μ, V * (-(fromBlocks (pauli μ) 0 0 (-pauli μ))ᵀ) * V' =
        fromBlocks (pauli μ) 0 0 (-pauli μ)) ∧
      V * (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ * V' =
        fromBlocks 0 1 1 0 ∧ W * W' = 1 ∧
      (∀ μ, W * (fromBlocks (pauli μ) 0 0 (-pauli μ)).map (starRingEnd ℂ) * W' =
        fromBlocks (pauli μ) 0 0 (-pauli μ)) ∧
      W * (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).map (starRingEnd ℂ) *
        W' = fromBlocks 0 1 1 0 := by
  have hT : ∀ μ, (pauli μ)ᵀ = (pauli μ).map star := fun μ ↦ by
    ext i j
    exact ((isHermitian_pauli μ).apply j i).symm
  have hσ : ∀ μ, pauli 1 * (pauli μ)ᵀ * pauli 1 = -pauli μ := fun μ ↦ by
    rw [hT]
    exact pauli_one_mul_map_star_mul_pauli_one μ
  have hσ' : ∀ μ, pauli 1 * (pauli μ).map (starRingEnd ℂ) * pauli 1 = -pauli μ := fun μ ↦
    pauli_one_mul_map_star_mul_pauli_one μ
  have h11 := pauli_one_mul_pauli_one
  refine ⟨fromBlocks (pauli 1) 0 0 (pauli 1), fromBlocks (pauli 1) 0 0 (pauli 1),
    fromBlocks 0 (pauli 1) (pauli 1) 0, fromBlocks 0 (pauli 1) (pauli 1) 0, ?_, fun μ ↦ ?_, ?_, ?_,
    fun μ ↦ ?_, ?_⟩
  · simp [fromBlocks_multiply, h11, fromBlocks_one]
  · simp [fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply, hσ]
  · simp [fromBlocks_transpose, fromBlocks_multiply, h11]
  · simp [fromBlocks_multiply, h11, fromBlocks_one]
  · have hneg : (-pauli μ).map (starRingEnd ℂ) = -(pauli μ).map (starRingEnd ℂ) := by
      ext i j
      simp
    simp [fromBlocks_map, fromBlocks_multiply, hneg, hσ']
  · simp [fromBlocks_map, fromBlocks_multiply, h11]

end Witness

end AffineSignedPerm
