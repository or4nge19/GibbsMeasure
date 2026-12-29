/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroGauge
public import GibbsMeasure.Model.ChamberDirac.LevelZeroDomain
public import GibbsMeasure.Model.ChamberDirac.DeterminantSmallFieldGain

/-!
# Reductions of FBM1 Proposition 6.2 at `k = 0`, and Propositions 6.1, 6.2 at every level

FBM1 §6 (QED3.tex 31a47c5 `prop:determinant-small-field-gain`, l.8411–8502) at the first level
`k = 0`: the small-field gain `|E^d₀(X, 𝒜 + 𝒞) - E^d₀(X, 𝒞)| ≤ 8 C_d M³ e^{1/4} e^{-κ d_M(X)}`
for `𝒜 ∈ R̃₀`, `𝒞 ∈ 𝔛₀` and `X ∈ 𝒫₀` under eq:determinant-gain-conditions, for FBM1's level-zero
term `E^d₀ = symmetrizedTerm Ẽ₀` (`localDeterminantZero` of `F₀(A) = D_A + μ + b_L P_L(A)` and the
level-zero polymer propagators) on the unit torus `(ℤ/L^0 L N')³` with `M = s` unit sites per
cube, from the printed `k = 0` bound
`exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed`.

* `exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_lt_size`: the large-polymer
  case `d_M(X) > v / 4` (l.8452–8454).
* `exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_norm_le`: the disc step
  (l.8483–8502) for `L^0 ‖ℬ‖_∞ ≤ (3/2) e^{-3/4+ε}`.
* `exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_size_le`: the small-polymer
  case `d_M(X) ≤ v / 4` (l.8455–8502), through FBM1's axial gauge of the box of `X` and the
  locality with local gauge invariance of `E^d₀`
  (`symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near`).
* `exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le`: **reduction of FBM1
  Proposition 6.2 at `k = 0`** (carrier `C_w`, periodic boundary; NOT the source statement), in the
  printed-numeral form.
* `exists_chargeCeiling_norm_localDeterminant_le_printed_forall_level`,
  `exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_forall_level`: **reductions of FBM1
  Propositions 6.1 (bound and analyticity) and 6.2 at every level with one tuple** `(ē₀, M₀)`, at
  FBM1's coefficients `b = 1`, `b_L = b / L` and the running `b_{k₀}` at every depth `k₀ ≥ 1`,
  with FBM1's `C_d` at its calibrated `C_w = 64 K_pol C_w^{(1)}` (Prop 6.1: every `C_P^ph`,
  `γ_w ≥ 0` and every `C^F ≥ 32 a' e^{27 κ_w}`, `γd`, `a'` the exposed rate and constant of FBM1's
  polymer-propagator bound; Prop 6.2: every `C^F`, `C_P^ph`, `γ_w ≥ 0`, the threshold absorbing
  `M ≥ (e^{27(κ+2)} C)²`), uniformly in the spin matrix (`γ₅` at `k = 0`, `Γ'` at depth `k₀`);
  periodic
  boundary and a carrier threshold `M₀` — NOT the source statements (the other conjuncts of
  Prop 6.1 and FBM1's boundary characters are not assembled here).

The comparison with FBM1's calibrated constants (eq:constants-fermion-calibration,
eq:rgcov-top-constants) is `mul_exp_le_fermionCalibrationConstant`,
`le_calibrated_walkConstant_of_le` and `printed_le_calibrated_localDeterminantConstant_of_le`.

The geometric facts of FBM1's level-zero objects (the `L`-blocks `β` of the unit torus, the
section `torusLift`) are `isTorusBlocks_levelZero`, `blockIndex_torusLift_eq_of_levelZero` and
`levelZero_torusCast_eq_of_blockIndex_eq`.

Also here (homes of inputs): `torusCoarse_levelZero_apply`, `card_filter_torusCoarse_levelZero`,
`card_filter_torusCoarse_levelZero_mod`, `card_filter_torusCoarse_levelZero_fst` (counting facts of
the cornered level-zero blocks).

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell EuclideanSpace LatticeGauge LatticeGauge.Abelian
open ZMod Complex SimpleGraph AbelianGauge.Extraction
open scoped Kronecker

namespace AffineSignedPerm

/-! ### FBM1's level-zero blocks -/

section Blocks

variable {L N' : ℕ} [NeZero L] [NeZero N']

/-- **FBM1's level-zero `L`-blocks are aligned blocks of side `L`** of the unit torus
`(ℤ/L^0 L N')^ι` (`isTorusBlocks_torusCoarse_torusCoarse` at `k₀ = 0`). -/
theorem isTorusBlocks_levelZero {ι : Type*} :
    IsTorusBlocks L fun x : ι → ZMod (L ^ 0 * (L * N')) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) :=
  Eq.subst (motive := fun a ↦ IsTorusBlocks a fun x : ι → ZMod (L ^ 0 * (L * N')) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) (by rw [pow_zero, mul_one])
    (isTorusBlocks_torusCoarse_torusCoarse (L ^ 0) L N')

/-- **FBM1's level-zero blocks are the `L`-blocks of `torusLift`**: equal blocks have equal
`L`-block indices of their lifts (`blockIndex_pow_succ_torusLift` at `k = 0`). -/
theorem blockIndex_torusLift_eq_of_levelZero {ι : Type*} {x x' : ι → ZMod (L ^ 0 * (L * N'))}
    (h : torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) =
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x')) :
    blockIndex L (torusLift x) = blockIndex L (torusLift x') := by
  have h1 := blockIndex_pow_succ_torusLift (L := L) (N' := N') 0 x
  have h2 := blockIndex_pow_succ_torusLift (L := L) (N' := N') 0 x'
  rw [zero_add, pow_one] at h1 h2
  rw [h1, h2, h]

/-- **Integer sites in the `L`-block of a lift lie over the same level-zero block**
(`torusCoarse_torusCoarse_torusCast` at `k = 0`). -/
theorem levelZero_torusCast_eq_of_blockIndex_eq {ι : Type*} {z : ι → ℤ}
    {x : ι → ZMod (L ^ 0 * (L * N'))} (h : blockIndex L z = blockIndex L (torusLift x)) :
    torusCoarse L N' (torusCoarse (L ^ 0) (L * N') (torusCast (L ^ 0 * (L * N')) z)) =
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) := by
  have h1 := torusCoarse_torusCoarse_torusCast (ι := ι) (L := L) (N' := N') 0 z
  have h2 := torusCoarse_torusCoarse_torusCast (ι := ι) (L := L) (N' := N') 0 (torusLift x)
  rw [zero_add, pow_one] at h1 h2
  rw [torusCast_torusLift] at h2
  rw [h1, h, ← h2]

end Blocks

/-! ### FBM1 Proposition 6.2 at `k = 0` -/

section Gain

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (ρ : ℝ)

/-- **The large-polymer case of FBM1 Proposition 6.2 at `k = 0`** (QED3.tex 31a47c5
`prop:determinant-small-field-gain` l.8444–8454, the case `d_M(X) > v / 4`): with the constants of
`exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed` and odd `L ≥ 5`, if
`v = -log e ≥ 9` and `e^ε ≤ 1/4`, then for `𝒜 ∈ R̃₀` (`gaugeDomain`, `R = L M`), `𝒞 ∈ 𝔛₀`
(`differenceDomain`) and face-connected `X` with `d_M(X) > v / 4`,
`|E^d₀(X, 𝒜 + 𝒞) - E^d₀(X, 𝒞)| ≤ 8 C_d M³ e^{1/4} e^{-κ d_M(X)}`. Proof: `𝒜 + 𝒞, 𝒞 ∈ G̃₀`
(`isLocallyGaugeBounded_add_of_mem_gaugeDomain`, `isLocallyGaugeBounded_of_mem_differenceDomain`),
the printed bound at both and `norm_sub_le_eight_mul_rpow_quarter_mul_exp_of_lt`. -/
theorem exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_lt_size
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {b bL : ℝ}
    (hbL : 0 < bL) (hbLb : bL ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (N' : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ (sc : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
      (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) ∈ gaugeDomain (L ^ 0) (L * N') sc
        ((L * sc : ℕ) : ℝ) θ (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) →
      (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ 0)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      -Real.log e / 4 < AbelianGauge.Polymer.size K X →
      ‖symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) (𝒜 + 𝒞) -
        symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) 𝒞‖ ≤
        8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1)) * (sc : ℝ) ^ 3 *
          e ^ (1 / 4 : ℝ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X)) := by
  obtain ⟨_γd, -, C, hC, M₀, H⟩ :=
    exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed γ ρ hs hγ hγγ hρ hρ1 L hL
      hbL hbLb hε
  refine ⟨C, hC, M₀, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ (κ + 2) le_rfl
  refine ⟨ē₀, hē₀, fun N' _ Γ hΓ hΓΓ hanti m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he
    he₀ hv heε θ 𝒜 𝒞 h𝒜 h𝒞 X hX hd ↦ ?_⟩
  have hθ := rpow_add_rpow_le_rpow_of_le_neg_log he hv heε
  have ht₁ : 0 ≤ e ^ (-1 + 2 * ε) := Real.rpow_nonneg he.le _
  have hR : ((5 * sc : ℕ) : ℝ) ≤ ((L * sc : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right _ hL5
  have hG₁ := isLocallyGaugeBounded_add_of_mem_gaugeDomain h𝒜 h𝒞 hR ht₁ hθ
  have hG₀ := isLocallyGaugeBounded_of_mem_differenceDomain (N := L * N') (M := sc)
    (R := ((5 * sc : ℕ) : ℝ)) h𝒞 ht₁ (by linarith [Real.rpow_nonneg he.le (-3 / 4 + ε)])
  have h₁ := (H N' Γ hΓ hΓΓ hanti m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM e he he₀ (𝒜 + 𝒞) hG₁ X
    hX).2.1
  have h₀ := (H N' Γ hΓ hΓΓ hanti m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM e he he₀ 𝒞 hG₀ X hX).2.1
  have hb : 0 < b := hbL.trans_le hbLb
  have hmx : 0 ≤ max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + b * Real.exp 1) := le_max_of_le_left (by positivity)
  have hK : 0 ≤ (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1)) * (sc : ℝ) ^ 3 := by positivity
  exact (norm_sub_le_eight_mul_rpow_quarter_mul_exp_of_lt he hK hd h₁ h₀).trans_eq (by ring)

/-- **The disc step of FBM1 Proposition 6.2 at `k = 0`** (QED3.tex 31a47c5
`prop:determinant-small-field-gain` l.8483–8502): with the constants of
`exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed`, if `v = -log e ≥ 9` and
`e^ε ≤ 1/4`, then for every connection `ℬ` with `L^0 ‖ℬ‖_∞ ≤ (3/2) e^{-3/4+ε}`, `𝒞 ∈ 𝔛₀` and
face-connected `X`, `|E^d₀(X, ℬ + 𝒞) - E^d₀(X, 𝒞)| ≤ 8 C_d M³ e^{1/4} e^{-(κ+1) d_M(X)}`. Proof:
for `|t| < e^{-1/4} / 4`, `t ℬ + 𝒞 ∈ G̃₀`
(`isLocallyGaugeBounded_smul_add_of_mem_differenceDomain`), where `E^d₀(X, ·)` is analytic and
bounded by the printed bound, and the Cauchy step
`norm_sub_le_eight_mul_rpow_quarter`. -/
theorem exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_norm_le
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) {b bL : ℝ}
    (hbL : 0 < bL) (hbLb : bL ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (N' : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ (sc : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      ∀ ℬ 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      (∀ l, ((L ^ 0 : ℕ) : ℝ) * ‖ℬ l‖ ≤ 3 / 2 * e ^ (-3 / 4 + ε)) →
      (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ 0)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      ‖symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) (ℬ + 𝒞) -
        symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) 𝒞‖ ≤
        8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1)) * (sc : ℝ) ^ 3 *
          e ^ (1 / 4 : ℝ) * Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) := by
  obtain ⟨_γd, -, C, hC, M₀, H⟩ :=
    exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed γ ρ hs hγ hγγ hρ hρ1 L hL
      hbL hbLb hε
  refine ⟨C, hC, M₀, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ (κ + 2) le_rfl
  refine ⟨ē₀, hē₀, fun N' _ Γ hΓ hΓΓ hanti m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he
    he₀ hv heε ℬ 𝒞 hℬ h𝒞 X hX ↦ ?_⟩
  have hG : ∀ t ∈ Metric.ball (0 : ℂ) (4 * e ^ (1 / 4 : ℝ))⁻¹,
      IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ (t • ℬ + 𝒞) (LatticeLink.equivCubicalCell l)) := fun t ht ↦
    isLocallyGaugeBounded_smul_add_of_mem_differenceDomain (fun l ↦ hℬ _) h𝒞
      (mul_add_rpow_le_rpow_of_lt_inv he heε (by rwa [mem_ball_zero_iff] at ht))
  have hH := fun t (ht : t ∈ Metric.ball (0 : ℂ) (4 * e ^ (1 / 4 : ℝ))⁻¹) ↦
    H N' Γ hΓ hΓΓ hanti m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM e he he₀ (t • ℬ + 𝒞) (hG t ht) X hX
  have key := norm_sub_le_eight_mul_rpow_quarter he (two_fifty_six_mul_lt_one_of_le_neg_log he hv)
    (f := fun t : ℂ ↦ symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) (t • ℬ + 𝒞))
    (fun t ht ↦ ((hH t ht).2.2.2.1.comp (f := fun u : ℂ ↦ u • ℬ + 𝒞) (x := t)
      ((analyticAt_id.smul analyticAt_const).add analyticAt_const)).differentiableAt
        |>.differentiableWithinAt) (fun t ht ↦ (hH t ht).2.1)
  beta_reduce at key
  rw [one_smul, zero_smul ℂ ℬ, zero_add 𝒞] at key
  exact key.trans_eq (by ring)

/-- **The small-polymer case of FBM1 Proposition 6.2 at `k = 0`** (QED3.tex 31a47c5
`prop:determinant-small-field-gain` l.8455–8502, the case `d_M(X) ≤ v / 4`): under
eq:determinant-gain-conditions at `M = s` (`v = -log e ≥ 9`, `e^ε ≤ 1/4`,
`8 M (v/4 + 4) e^ε ≤ 1`, `ℓ = L N' ≥ M v²`), for `𝒜 ∈ R̃₀`, `𝒞 ∈ 𝔛₀` and face-connected `X`
with `d_M(X) ≤ v / 4`, `|E^d₀(X, 𝒜 + 𝒞) - E^d₀(X, 𝒞)| ≤ 8 C_d M³ e^{1/4} e^{-(κ+1) d_M(X)}`.
Proof: the box of `X` (`EuclideanSpace.exists_corner_of_torusFreeTreeLength_le`), FBM1's axial
gauge `χ` with `ℬ = 𝒜 - dχ` on the links based in the cubes of `X` and `0` elsewhere,
`L^0 ‖ℬ‖_∞ ≤ (3/2) e^{-3/4+ε}` (`exists_norm_sub_gradient_lt_of_mem_gaugeDomain`,
`mul_rpow_add_rpow_le_of_mul_le_one`), the locality with local gauge invariance of `E^d₀`
(`symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near`; the `L`-blocks lie in the cubes,
`cubeIndex_eq_of_block_eq`) and the disc step
`exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_norm_le`. -/
theorem exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_size_le
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) {b bL : ℝ}
    (hbL : 0 < bL) (hbLb : bL ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (N' : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ (sc : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      8 * (sc : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
      (sc : ℝ) * (-Real.log e) ^ 2 ≤ ((L * N' : ℕ) : ℝ) →
      ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
      (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) ∈ gaugeDomain (L ^ 0) (L * N') sc
        ((L * sc : ℕ) : ℝ) θ (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) →
      (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ 0)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      AbelianGauge.Polymer.size K X ≤ -Real.log e / 4 →
      ‖symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) (𝒜 + 𝒞) -
        symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) 𝒞‖ ≤
        8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1)) * (sc : ℝ) ^ 3 *
          e ^ (1 / 4 : ℝ) * Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) := by
  obtain ⟨C, hC, M₀, H⟩ :=
    exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_norm_le
    γ ρ hs hγ hγγ hρ hρ1 L hL hbL hbLb hε
  refine ⟨C, hC, M₀, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun N' _ Γ hΓ hΓΓ hanti m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he
    he₀ hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞 X hX hd ↦ ?_⟩
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hMpos : 0 < sc := by omega
  have hMK' : (sc : ℝ) * K = ((L * N' : ℕ) : ℝ) := by
    have : sc * K = L * N' := by rw [hNK, pow_zero, one_mul]
    exact_mod_cast this
  have hMr : (0 : ℝ) < sc := by exact_mod_cast hMpos
  have hvK : (-Real.log e) ^ 2 ≤ K := le_of_mul_le_mul_left (hℓ.trans_eq hMK'.symm) hMr
  have hD := Nat.ceil_lt_add_one (AbelianGauge.Polymer.size_nonneg X)
  have hDK : ⌈AbelianGauge.Polymer.size K X⌉₊ + 1 + 2 ≤ K := by
    have : ((⌈AbelianGauge.Polymer.size K X⌉₊ + 1 + 2 : ℕ) : ℝ) ≤ K := by
      push_cast
      nlinarith
    exact_mod_cast this
  obtain ⟨q, hq⟩ := EuclideanSpace.exists_corner_of_torusFreeTreeLength_le
    (torusFreeTreeLength_le_ofReal_of_size_le hX (Nat.le_ceil _))
  have hR : (1 : ℝ) ≤ ((L * sc : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (NeZero.ne L) hMpos.ne')
  obtain ⟨χ, hχ⟩ := exists_norm_sub_gradient_lt_of_mem_gaugeDomain hMpos hR
    (Real.rpow_nonneg he.le _) h𝒜 (by rw [pow_zero, one_mul]) hNK hDK
    (X := (X : Set (Fin 3 → ZMod K))) fun x hx ↦ (hq x hx).imp fun z hz ↦ ⟨hz.1, fun i ↦
      ⟨(hz.2 i).1, by
        push_cast
        exact (hz.2 i).2⟩⟩
  have hb3 : 2 * ((Fintype.card (Fin 3) : ℝ) - 1) * (sc : ℝ) *
      (((⌈AbelianGauge.Polymer.size K X⌉₊ + 1 : ℕ) : ℝ) + 1) * e ^ (-3 / 4 + 2 * ε) +
        e ^ (-3 / 4 + ε) ≤ 3 / 2 * e ^ (-3 / 4 + ε) := by
    rw [Fintype.card_fin]
    push_cast
    exact mul_rpow_add_rpow_le_of_mul_le_one he hMr.le (by linarith) hgain
  obtain ⟨ℬ, hℬdef⟩ : ∃ ℬ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      ℬ = fun l ↦ if cubeIndex sc K (linkEquiv.symm l).1 ∈ X then 𝒜 l -
        ((χ ((linkEquiv.symm l).1 + torusCast (L ^ 0 * (L * N'))
          (Pi.single (linkEquiv.symm l).2 1)) - χ (linkEquiv.symm l).1 : ℝ) : ℂ) else 0 :=
    ⟨_, rfl⟩
  have hℬ : ∀ l, ((L ^ 0 : ℕ) : ℝ) * ‖ℬ l‖ ≤ 3 / 2 * e ^ (-3 / 4 + ε) := fun l ↦ by
    obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective l
    rw [hℬdef]
    dsimp only
    rw [Equiv.symm_apply_apply]
    split_ifs with hx
    · rw [torusCast_single]
      exact (hχ x hx μ).le.trans hb3
    · rw [norm_zero, mul_zero]
      positivity
  have hβt := isTorusBlocks_levelZero (ι := Fin 3) (L := L) (N' := N')
  have hnear : ∀ k, cubeNeighbours k ⊆ X → ∀ x μ,
      (∃ x', torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x') =
        torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) →
      linkEquiv (x, μ) ∈ {l : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 |
        cubeIndex sc K (linkEquiv.symm l).1 ∈ X} := by
    rintro k hk x μ ⟨x', hb, hx'⟩
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply, ← cubeIndex_eq_of_block_eq hdvd hβt hb]
    exact hk hx'
  have hA : ∀ l ∈ {l : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 |
      cubeIndex sc K (linkEquiv.symm l).1 ∈ X}, (ℬ + 𝒞) l = (𝒜 + 𝒞) l -
        ((χ ((linkEquiv.symm l).1 + torusCast (L ^ 0 * (L * N'))
          (Pi.single (linkEquiv.symm l).2 1)) - χ (linkEquiv.symm l).1 : ℝ) : ℂ) := fun l hl ↦ by
    rw [Pi.add_apply, Pi.add_apply, hℬdef]
    dsimp only
    split_ifs with h
    · ring
    · exact absurd hl h
  rw [← symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near γ ![6, 6 * √2, 6 * √2, 6] ρ
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL hNK hdvd hodd hN3 hsc hβt hL
    (torusCast_torusLift _) (fun x x' h ↦ blockIndex_torusLift_eq_of_levelZero h)
    (fun z x h ↦ levelZero_torusCast_eq_of_blockIndex_eq h) e (fun k ↦ cubeNeighbours k) X _ hnear
    χ hA]
  exact H N' Γ hΓ hΓΓ hanti m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM e he he₀ hv heε ℬ 𝒞 hℬ h𝒞 X hX

/-- **Input of `exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_forall_level`, hence of the
corrected finals**: the reduction of FBM1 Proposition 6.2 at `k = 0` (carrier `C_w`, periodic
boundary) — NOT the source statement: the small-field gain of the level-zero determinant terms
(QED3.tex 31a47c5 `prop:determinant-small-field-gain`, eq:determinant-small-field-gain,
l.8444–8502): for FBM1's four-component spinors in dimension three at FBM1's weights, odd
`L ≥ 5`, `0 < ρ ≤ 1`, `0 < b_L ≤ b` and the constants of
`exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed` (uniform in `γ₅`), under
eq:determinant-gain-conditions at `M = s` (`v = -log e ≥ 9`, `e^ε ≤ 1/4`,
`8 M (v/4 + 4) e^ε ≤ 1`, `ℓ = L N' ≥ M v²`), for `𝒜 ∈ R̃₀` (`gaugeDomain`, `R = L M`, bounds
`e^{-3/4+iε}`, any Hölder exponent `θ`), `𝒞 ∈ 𝔛₀` (`differenceDomain`) and `X ∈ 𝒫₀`
(face-connected), `|E^d₀(X, 𝒜 + 𝒞) - E^d₀(X, 𝒞)| ≤ 8 C_d M³ e^{1/4} e^{-κ d_M(X)}` with the printed
`C_d = 16 c_X C_w max{π/2 b e(1+2e), 2+58e+be}`. Proof: by cases on `d_M(X) ≶ v / 4`
(`exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_lt_size`,
`exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_size_le`). -/
theorem exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {b bL : ℝ}
    (hbL : 0 < bL) (hbLb : bL ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (N' : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ (sc : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      8 * (sc : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
      (sc : ℝ) * (-Real.log e) ^ 2 ≤ ((L * N' : ℕ) : ℝ) →
      ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
      (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) ∈ gaugeDomain (L ^ 0) (L * N') sc
        ((L * sc : ℕ) : ℝ) θ (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) →
      (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ 0)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      ‖symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) (𝒜 + 𝒞) -
        symmetrizedTerm (fun B ↦ localDeterminantZero
          (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc (expLinkC e B)
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
            X)) 𝒞‖ ≤
        8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1)) * (sc : ℝ) ^ 3 *
          e ^ (1 / 4 : ℝ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X)) := by
  obtain ⟨C₁, hC₁, M₁, H₁⟩ :=
    exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_lt_size
    γ ρ hs hγ hγγ hρ hρ1 L hL hL5 hbL hbLb hε
  obtain ⟨C₂, hC₂, M₂, H₂⟩ :=
    exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le_of_size_le
    γ ρ hs hγ hγγ hρ hρ1 L hL hbL hbLb hε
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), max M₁ M₂, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₁, hē₁, H₁⟩ := H₁ κ hκ
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂ κ hκ
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun N' _ Γ hΓ hΓΓ hanti m hm0 hm1 sc K _ hNK
    hdvd hodd hN3 hsc hM e he he₀ hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞 X hX ↦ ?_⟩
  have hb : 0 < b := hbL.trans_le hbLb
  have hP : 0 ≤ max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + b * Real.exp 1) := le_max_of_le_left (by positivity)
  have hmono : ∀ {C Y Y' : ℝ}, 0 ≤ C → C ≤ max C₁ C₂ → 0 ≤ Y → Y ≤ Y' →
      8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
        max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
          (2 + 58 * Real.exp 1 + b * Real.exp 1)) * (sc : ℝ) ^ 3 *
        e ^ (1 / 4 : ℝ) * Y ≤
      8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * max C₁ C₂) *
        max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
          (2 + 58 * Real.exp 1 + b * Real.exp 1)) * (sc : ℝ) ^ 3 *
        e ^ (1 / 4 : ℝ) * Y' := fun hC hCC hY hYY ↦ by
    have hC' := hC.trans hCC
    gcongr
  have hd0 := AbelianGauge.Polymer.size_nonneg X
  by_cases hd : -Real.log e / 4 < AbelianGauge.Polymer.size K X
  · exact (H₁ N' Γ hΓ hΓΓ hanti m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
      (mul_exp_le_of_max_mul_exp_le_left hM) e he (he₀.trans (min_le_left _ _)) hv heε θ 𝒜 𝒞 h𝒜
      h𝒞 X hX hd).trans
      (hmono hC₁ (le_max_left _ _) (Real.exp_pos _).le le_rfl)
  · exact (H₂ N' Γ hΓ hΓΓ hanti m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
      (mul_exp_le_of_max_mul_exp_le_right hM) e he (he₀.trans (min_le_right _ _)) hv heε hgain hℓ
      θ 𝒜 𝒞 h𝒜 h𝒞 X hX
      (not_lt.1 hd)).trans
      (hmono hC₂ (le_max_right _ _) (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith)))

end Gain

/-! ### FBM1's calibrated `C_w` along the fermion constant `C^F` -/

section Calibration

/-- **FBM1's fermion constant dominates its polymer-propagator constant** (QED3.tex 31a47c5
eq:constants-fermion-calibration l.20974–20982, `α₀ = 1/54`:
`C_1 = max{304 e max(1, b) a' M^{27 α₀}, C_Γ M^{27 α₀}, 32 e max(1, b²) a' e^{27 κ'}}`,
`C^F = 2 max{C_1, C_By, 304 e max(1, b) a', C_Γ, e b² (32 a')²}`): for `a' ≥ 0` and `κ_w ≤ κ'`
(FBM1's `κ' = κ_w + κ₀`, l.20907), `32 a' e^{27 κ_w} ≤ C^F` for every `b`, `M`, `C_Γ`, `C_By`.
`32 a' e^{27 κ'}` is the constant of FBM1's polymer-propagator bound
(eq:polymer-propagator-bound, l.7531–7534). -/
theorem mul_exp_le_fermionCalibrationConstant {a' κw κ' b M CΓ CBy : ℝ} (ha : 0 ≤ a')
    (hκ : κw ≤ κ') :
    32 * a' * Real.exp (27 * κw) ≤
      2 * max (max (304 * Real.exp 1 * max 1 b * a' * M ^ (27 * (1 / 54 : ℝ)))
        (max (CΓ * M ^ (27 * (1 / 54 : ℝ)))
          (32 * Real.exp 1 * max 1 (b ^ 2) * a' * Real.exp (27 * κ'))))
        (max CBy (max (304 * Real.exp 1 * max 1 b * a')
          (max CΓ (Real.exp 1 * b ^ 2 * (32 * a') ^ 2)))) := by
  have he : 1 ≤ Real.exp 1 * max 1 (b ^ 2) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (le_max_left _ _)
  have hk : Real.exp (27 * κw) ≤ Real.exp (27 * κ') := Real.exp_le_exp.2 (by linarith)
  have h0 : 0 ≤ 32 * a' * Real.exp (27 * κw) := by positivity
  have h1 : 32 * a' * Real.exp (27 * κw) ≤
      32 * Real.exp 1 * max 1 (b ^ 2) * a' * Real.exp (27 * κ') :=
    calc 32 * a' * Real.exp (27 * κw) ≤ 32 * a' * Real.exp (27 * κ') :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ 32 * a' * Real.exp (27 * κ') * (Real.exp 1 * max 1 (b ^ 2)) :=
          le_mul_of_one_le_right (by positivity) he
      _ = _ := by ring
  refine le_trans ?_ (le_mul_of_one_le_left ?_ one_le_two)
  · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h1))
  · exact h0.trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h1)))

/-- **A factor below `C^F` is at most FBM1's calibrated `C_w`** (QED3.tex 31a47c5
eq:rgcov-top-constants l.12901–12905, again l.21001–21003: `α₀ = 1/54`,
`C_w = 64 K_pol max{C^F, 116 C_P^ph M^{402 α₀}, 4 e^{2γ_w} M^{27 α₀}}`, `K_pol = 72^54/36`
l.8843): every `0 ≤ P ≤ C^F` is at most `C_w`, for every `M`, `C_P^ph` and `γ_w` (no condition
on `M`; `le_calibrated_walkConstant` instead uses `4 e^{2γ_w} M^{27 α₀}` for large `M`). -/
theorem le_calibrated_walkConstant_of_le {P CF M CPph γw : ℝ} (hP0 : 0 ≤ P) (hP : P ≤ CF) :
    P ≤ 64 * (72 ^ 54 / 36) * max CF (max (116 * CPph * M ^ (402 * (1 / 54 : ℝ)))
        (4 * Real.exp (2 * γw) * M ^ (27 * (1 / 54 : ℝ)))) := by
  have hm : P ≤ max CF (max (116 * CPph * M ^ (402 * (1 / 54 : ℝ)))
      (4 * Real.exp (2 * γw) * M ^ (27 * (1 / 54 : ℝ)))) := hP.trans (le_max_left _ _)
  exact hm.trans (le_mul_of_one_le_left (hP0.trans hm) (by norm_num))

/-- **The printed `C_d` at `b ∈ [0, 1]` and a factor `0 ≤ P ≤ C^F` is at most FBM1's `C_d` at
`b = 1` with the calibrated `C_w`** (QED3.tex 31a47c5 l.8274–8277 with `b = 1` l.6893,
eq:rgcov-top-constants l.12901–12905): `le_calibrated_walkConstant_of_le` and the monotonicity of
`max{π/2 b e (1 + 2e), 2 + 58 e + b e}` in `b`; no condition on `M`. -/
theorem printed_le_calibrated_localDeterminantConstant_of_le {P CF M CPph γw b : ℝ}
    (hP0 : 0 ≤ P) (hP : P ≤ CF) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    16 * 54 * P * max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
          (2 + 58 * Real.exp 1 + b * Real.exp 1) ≤
      16 * 54 * (64 * (72 ^ 54 / 36) * max CF (max (116 * CPph * M ^ (402 * (1 / 54 : ℝ)))
          (4 * Real.exp (2 * γw) * M ^ (27 * (1 / 54 : ℝ))))) *
        max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
          (2 + 58 * Real.exp 1 + Real.exp 1) := by
  have hT : 0 ≤ Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1) := by positivity
  have hmx : max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + b * Real.exp 1) ≤
        max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1)) (2 + 58 * Real.exp 1 + Real.exp 1) :=
    max_le_max (by nlinarith [mul_le_mul_of_nonneg_left hb1 hT])
      (by nlinarith [mul_le_mul_of_nonneg_right hb1 (Real.exp_pos 1).le])
  have hmx0 : 0 ≤ max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + b * Real.exp 1) := le_max_of_le_left (by positivity)
  have hw := le_calibrated_walkConstant_of_le (M := M) (CPph := CPph) (γw := γw) hP0 hP
  exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hmx hmx0
    (mul_nonneg (by norm_num) (hP0.trans hw))

end Calibration

/-! ### FBM1 Propositions 6.1 and 6.2 at every level -/

section AllLevels

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (ρ : ℝ)

/-- **Input of `exists_chargeCeiling_localDeterminantExpansion_pos_level` and
`exists_chargeCeiling_localDeterminantExpansion_levelZero`, hence of the corrected finals**: the
reduction of FBM1 Proposition 6.1 at every level to the activity bound, analyticity and the `C_w`
witness, at FBM1's coefficients and calibrated constant (these clauses only, periodic
boundary — NOT the source statement; QED3.tex 31a47c5 `prop:local-determinant-expansion`
l.8275–8288).
At FBM1's data (dimension three, weights `(6, 6√2, 6√2, 6)`, `0 < ρ ≤ 1`, four-component spinors,
odd `L > 1`) and FBM1's coefficients (l.6893–6895: `b = 1`, `b_L = b / L`, at depth `k₀ ≥ 1`
the running `b_{k₀} = (1 - L⁻¹)/(1 - L^{-k₀})`, `blockPenaltyCoeff`), there are a rate `γd > 0`
and a constant `a' ≥ 0` such that for every `κ ≥ 0` and every `κ_w ≥ κ + 2` (FBM1's
`κ_w = κ + κ₀ + 3`, `κ₀ > 0`, l.8242, is a case) one charge ceiling `ē₀` and the threshold
`M ≥ M₀ e^{27 κ_w}` (one constant `M₀` fixed before `κ`) serve the level-zero terms `Ẽ₀`,
`E^d₀` for every `γ₅ = Γ` (Hermitian, `Γ² = 1`, anticommuting with the `γ_μ`) and the terms
`Ẽ_{k₀}`, `E^d_{k₀}` of every depth `k₀ ≥ 1` with any `Γ'` (Hermitian, `Γ'² = 1`) in place of
`γ₅`:
* `γd` and `a'` are a rate and a constant of FBM1's polymer-propagator bound
  (eq:polymer-propagator-bound l.7531–7534, `32 a' e^{27 κ'} w_k(y) e^{-γ d(z, z') - κ' d_M(X)}`,
  here at `κ' = κ_w` and every rate `0 ≤ γ_w ≤ γd`):
  `∑_j |S_{0,y}(X, A)(v, (v', j))| ≤ 32 a' e^{27 κ_w} (1 + |y|)⁻¹ e^{-γ_w d(c, c') - κ_w d_M(X)}`
  at level zero (`v' = (c', g')` a chamber point; the rows of the spinor block, whose maximum is
  `|·|_c`) and
  `ℓ₁⁻¹ ∑_{x' ∈ Δ_{z'}} |S_{k₀,y}(X, A)(x, x')| ≤ 32 a' e^{27 κ_w} e^{-γ_w d(z, z') - κ_w d_M(X)}`
  at depth `k₀ ≥ 1` (`ℓ₁ = L^{k₀}`, `S_{k₀,y}` the propagator `blockedPropagatorAtC` inserted in
  `Ẽ_{k₀}`);
* for every fermion constant `C^F ≥ 32 a' e^{27 κ_w}` — FBM1's formula for `C^F`
  (eq:constants-fermion-calibration l.20974–20982) at this `a'` and `κ' = κ_w + κ₀` is one
  (`mul_exp_le_fermionCalibrationConstant`) — every `C_P^ph` and every `γ_w ≥ 0`, the terms are
  analytic and bounded by `C_d M³ e^{-(κ+1) d_M(X)}` with FBM1's
  `C_d = 16 c_X C_w max{π/2 b e (1 + 2e), 2 + 58 e + b e}` at `b = 1`, `c_X = 54`, and FBM1's
  calibrated `C_w = 64 K_pol max{C^F, 116 C_P^ph M^{402 α₀}, 4 e^{2γ_w} M^{27 α₀}}`
  (eq:rgcov-top-constants l.12901–12905, `K_pol = 72^54/36`, `α₀ = 1/54`). Since
  `C_w ≥ C^F ≥ 32 a' e^{27 κ_w}`, the same `C_w` witnesses FBM1's component bounds of the
  propagators (l.8246–8252).
FBM1's own `γ = min(γ_5', a_z)/2` and `a' = max(C_5, C_00) ∑_n e^{-γ |n|_∞}` (l.7152–7153) are
built from proof-internal constants (`γ_5' = a_0/L`, `a_0 = min(1/3, (2 C_I c_w)⁻¹)`, `a_z`;
l.6993, l.7057, l.7071) and have no printed value; `γd`, `a'` are the carrier's, in the same
place of the quantifier order (before `κ`, the volume, the depth and the field). The threshold
`M₀ e^{27 κ_w}` has the `κ`-dependence of FBM1's fermion threshold `108 π C_V a' e^{27 κ'}`
(eq:constants-M, `M_F`, l.20909–20910); its constant `M₀` is the carrier's (Divergences
DEF-W111-SCALE). Proof: `exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed` at
`b = 1`, `exists_chargeCeiling_norm_localDeterminantC_le_printed` uniform in `b ∈ [1 - L⁻¹, 1]`
at `b = b_{k₀}` (`sub_le_blockPenaltyCoeff`, `blockPenaltyCoeff_le_one`), with
`a' = 2 max(C₀, C₁)` for their walk constants (`2^6 e^{27 κ_w} C = 32 (2C) e^{27 κ_w}`), and
`printed_le_calibrated_localDeterminantConstant_of_le`; `γd` is the smaller of the two levels'
rates. -/
theorem exists_chargeCeiling_norm_localDeterminant_le_printed_forall_level
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * κw) ≤ CF →
      (∀ (N' : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
        3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ * Real.exp (27 * κw) ≤ (sc : ℝ) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ →
        ∀ A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
        IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
          (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
        ∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖localDeterminantZero
            (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e A) +
              (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (L : ℝ)⁻¹ sc (expLinkC e
                A)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A) (fun k ↦ cubeNeighbours
                  k)
              X)‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        ‖symmetrizedTerm (fun B ↦ localDeterminantZero
            (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
              (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (L : ℝ)⁻¹ sc (expLinkC e
                B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours
                  k)
              X)) A‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        AnalyticAt ℂ (fun B ↦ localDeterminantZero
            (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
              (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (L : ℝ)⁻¹ sc (expLinkC e
                B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours
                  k)
              X)) A ∧
        AnalyticAt ℂ (symmetrizedTerm (fun B ↦ localDeterminantZero
            (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
              (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (L : ℝ)⁻¹ sc (expLinkC e
                B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours
                  k)
              X))) A ∧
        (γw ≤ γd → ∀ (y : ℝ)
          (v : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × s)
          (v' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)),
          ∑ j : s, ‖levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (L : ℝ)⁻¹ sc
              (expLinkC e A) (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) A)
              (fun k ↦ cubeNeighbours k) X y v (v', j)‖ ≤
            32 * a' * Real.exp (27 * κw) * (1 + |y|)⁻¹ *
            Real.exp (-(γw * ZMod.torusSupDist v.1.1 v'.1) -
              κw * AbelianGauge.Polymer.size K X))) ∧
      (∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian →
        Γ * Γ = 1 →
        ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
        Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
        4 * (L * L ^ k₀) < sc → M₀ * Real.exp (27 * κw) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ →
        ∀ A : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
        IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
          (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
        ∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖localDeterminantC γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N'))) (torusCoarse
            (L ^ k₀) (L * N'))
            L (L ^ k₀) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc Γ
              (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀
                torusLift (1 ⊗ₖ Γ)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
            (fun k ↦ cubeNeighbours k) X A‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        ‖symmetrizedTerm (fun B ↦ localDeterminantC γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀
            * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] :
                Fin 4 → ℝ) i) sc Γ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀
            torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (fun k ↦ cubeNeighbours k) X B) A‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        AnalyticAt ℂ (fun B ↦ localDeterminantC γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L
            * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] :
                Fin 4 → ℝ) i) sc Γ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀
            torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (fun k ↦ cubeNeighbours k) X B) A ∧
        AnalyticAt ℂ (symmetrizedTerm (fun B ↦ localDeterminantC γ ![6, 6 * √2, 6 * √2, 6] ρ
            (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc Γ (blockPenaltyCoeff L
              k₀) (L : ℝ)⁻¹ e k₀ torusLift (1
                ⊗ₖ Γ)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (fun k ↦ cubeNeighbours k) X B)) A ∧
        (γw ≤ γd → ∀ (y : ℝ)
          (x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × s)
          (z' : Fin 3 → ZMod (L * N')),
          ((L ^ k₀ : ℕ) : ℝ)⁻¹ * ∑ x' ∈ univ.filter
              (fun x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × s ↦
                torusCoarse (L ^ k₀) (L * N') x'.1.1 = z'),
            ‖blockedPropagatorAtC γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
              (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc Γ
              (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift
              (blockMeanUnits (torusCoarse L N') (expPhaseC e
                (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
              (fun k ↦ cubeNeighbours k) X A y x x'‖ ≤
            32 * a' * Real.exp (27 * κw) *
            Real.exp (-(γw * ZMod.torusSupDist (torusCoarse (L ^ k₀) (L * N') x.1.1) z') -
              κw * AbelianGauge.Polymer.size K X))) := by
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hLi : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hLi1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1'.le
  have hb₀ : (0 : ℝ) < 1 - (L : ℝ)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hL1']
  obtain ⟨γ₁, hγ₁, C₁, hC₁, M₁, H₁⟩ :=
    exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed γ ρ hs hγ hγγ hρ hρ1 L hL
      hLi hLi1 hε
  obtain ⟨γ₂, hγ₂, C₂, hC₂, M₂, H₂⟩ := exists_chargeCeiling_norm_localDeterminantC_le_printed γ
      ![6, 6 * √2, 6 * √2, 6] ρ hs hγ hγγ sum_smul_bondDirection_standard hρ standardWeights_pos
    L hL hb₀ (sub_le_self _ hLi.le) hLi hε
  have hPa : ∀ κw : ℝ, (0 ≤ 2 ^ 6 * Real.exp (27 * κw) * C₁ ∧
      2 ^ 6 * Real.exp (27 * κw) * C₁ ≤ 32 * (2 * max C₁ C₂) * Real.exp (27 * κw)) ∧
      (0 ≤ 2 ^ 6 * Real.exp (27 * κw) * C₂ ∧
      2 ^ 6 * Real.exp (27 * κw) * C₂ ≤ 32 * (2 * max C₁ C₂) * Real.exp (27 * κw)) := fun κw ↦
    ⟨⟨by positivity, by
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.exp_pos (27 * κw)).le]⟩,
      ⟨by positivity, by
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.exp_pos (27 * κw)).le]⟩⟩
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, 2 * max C₁ C₂, by positivity, max M₁ M₂,
    fun κ hκ κw hκw ↦ ?_⟩
  obtain ⟨ē₁, hē₁, H₁⟩ := H₁ κ hκ κw hκw
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂ κ hκ κw hκw
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun CF CPph γw hγw hCF ↦ ⟨fun N' _ Γ hΓ hΓΓ
    hanti m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he he₀ A hA X hX ↦ ?_, fun N' k₀ _ hk₀ Γ'
    hΓ' hΓΓ' m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he he₀ A hA X hX ↦ ?_⟩⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := H₁ N' Γ hΓ hΓΓ hanti m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
      (mul_exp_le_of_max_mul_exp_le_left hM) e he (he₀.trans (min_le_left _ _)) A hA X hX
    have key := printed_le_calibrated_localDeterminantConstant_of_le (M := (sc : ℝ))
      (CPph := CPph) (γw := γw) (hPa κw).1.1 ((hPa κw).1.2.trans hCF) zero_le_one le_rfl
    have hP : (0 : ℝ) ≤ (sc : ℝ) ^ 3 := by positivity
    have hQ := (Real.exp_pos (-((κ + 1) * AbelianGauge.Polymer.size K X))).le
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key hP) hQ),
      h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key hP) hQ), h₃, h₄,
      fun hγd y v v' ↦ (h₅ γw hγw (hγd.trans (min_le_left _ _)) y v v').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPa κw).1.2 (by positivity))
          (Real.exp_pos _).le)⟩
  · have hbk := sub_le_blockPenaltyCoeff hL1' hk₀
    have hbk1 := blockPenaltyCoeff_le_one hL1' hk₀
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := H₂ (blockPenaltyCoeff L k₀) hbk hbk1 N' k₀ Γ' hΓ' hΓΓ' m hm0 hm1
      sc K hNK hdvd hodd hN3 hsc (mul_exp_le_of_max_mul_exp_le_right hM) e he
      (he₀.trans (min_le_right _ _)) A hA X hX
    have key := printed_le_calibrated_localDeterminantConstant_of_le
      (M := ((sc / L ^ k₀ : ℕ) : ℝ)) (CPph := CPph) (γw := γw) (hPa κw).2.1
      ((hPa κw).2.2.trans hCF) (hb₀.le.trans hbk) hbk1
    have hP : (0 : ℝ) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 := by positivity
    have hQ := (Real.exp_pos (-((κ + 1) * AbelianGauge.Polymer.size K X))).le
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key hP) hQ),
      h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key hP) hQ), h₃, h₄,
      fun hγd y x z' ↦ (h₅ γw hγw (hγd.trans (min_le_right _ _)) y x z').trans
        (mul_le_mul_of_nonneg_right (hPa κw).2.2 (Real.exp_pos _).le)⟩

/-- **Input of `exists_chargeCeiling_norm_symmetrizedTerm_add_seam_sub_le_forall_level`, hence of
the corrected finals**: the reduction of FBM1 Proposition 6.2 at every level, at FBM1's coefficients
and calibrated constant (periodic boundary — NOT the source statement; QED3.tex 31a47c5
`prop:determinant-small-field-gain`, eq:determinant-small-field-gain): at FBM1's data, odd
`L ≥ 5` and FBM1's coefficients (`b = 1`, `b_L = b / L`, running `b_{k₀}` at depth `k₀ ≥ 1`), for
every `κ ≥ 0` one charge ceiling and the threshold `M ≥ M₀ e^{27 (κ + 2)}` (one constant `M₀`
fixed before `κ`) give
`|E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)| ≤ 8 C_d M³ e^{1/4} e^{-κ d_M(X)}` under
eq:determinant-gain-conditions for the level-zero term `E^d₀` at every `γ₅ = Γ` (`M = s`) and
for the terms of every depth `k₀ ≥ 1` with any `Γ'` (`M = s / L^{k₀}`), with FBM1's `C_d` at
`b = 1` and the calibrated `C_w`, for every `C^F ≥ 32 a' e^{27 (κ + 2)}`, `C_P^ph`, `γ_w` (the
`C^F` route of `exists_chargeCeiling_norm_localDeterminant_le_printed_forall_level`; FBM1's printed
`C^F` satisfies it, `mul_exp_le_fermionCalibrationConstant` at `κ_w = κ + 2 ≤ κ'`; `a'` is the
carrier's constant of this bound, not identified with FBM1's eq:zero-row-bounds `a'`). The
threshold has the `κ`-dependence of FBM1's `108 π C_V a' e^{27 κ'}` (eq:constants-M, `M_F`); its
constant `M₀` is the carrier's (Divergences DEF-W111-SCALE). Proof:
`exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le` at `b = 1`,
`exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le` at `b = b_{k₀}`, and
`printed_le_calibrated_localDeterminantConstant_of_le`. -/
theorem exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_forall_level
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ,
      32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      (∀ (N' : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
        3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ (sc : ℝ) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
        8 * (sc : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
        (sc : ℝ) * (-Real.log e) ^ 2 ≤ ((L * N' : ℕ) : ℝ) →
        ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) ∈ gaugeDomain (L ^ 0) (L * N') sc
          ((L * sc : ℕ) : ℝ) θ (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) →
        (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ 0)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖symmetrizedTerm (fun B ↦ localDeterminantZero
            (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
              (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (L : ℝ)⁻¹ sc (expLinkC e
                B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours
                  k)
              X)) (𝒜 + 𝒞) -
          symmetrizedTerm (fun B ↦ localDeterminantZero
            (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ ![6, 6 * √2, 6 * √2, 6] ρ
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
              (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := s)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
            (levelZeroPolymerKernel γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (L : ℝ)⁻¹ sc (expLinkC e
                B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours
                  k)
              X)) 𝒞‖ ≤
          8 * (16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1)) * (sc : ℝ) ^ 3 *
            e ^ (1 / 4 : ℝ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X))) ∧
      (∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian →
        Γ * Γ = 1 →
        ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
        Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
        4 * (L * L ^ k₀) < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
        8 * ((sc / L ^ k₀ : ℕ) : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
        ((sc / L ^ k₀ : ℕ) : ℝ) * (-Real.log e) ^ 2 ≤ ((L * N' : ℕ) : ℝ) →
        ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) ∈ gaugeDomain (L ^ k₀) (L * N') (sc / L ^ k₀)
          ((L * (sc / L ^ k₀) : ℕ) : ℝ) θ (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
          (e ^ (-3 / 4 + 3 * ε)) →
        (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ k₀)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖symmetrizedTerm (fun B ↦ localDeterminantC γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀
            * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] :
                Fin 4 → ℝ) i) sc Γ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀
            torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (fun k ↦ cubeNeighbours k) X B) (𝒜 + 𝒞) -
          symmetrizedTerm (fun B ↦ localDeterminantC γ ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀
              * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] :
                Fin 4 → ℝ) i) sc Γ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀
            torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (fun k ↦ cubeNeighbours k) X B) 𝒞‖ ≤
          8 * (16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1)) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            e ^ (1 / 4 : ℝ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X))) := by
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hLi : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hLi1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1'.le
  have hb₀ : (0 : ℝ) < 1 - (L : ℝ)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hL1']
  obtain ⟨C₁, hC₁, M₁, H₁⟩ := exists_chargeCeiling_norm_symmetrizedTerm_levelZero_add_sub_le γ ρ
    hs hγ hγγ hρ hρ1 L hL hL5 hLi hLi1 hε
  obtain ⟨C₂, hC₂, M₂, H₂⟩ := exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le γ
      ![6, 6 * √2, 6 * √2, 6] ρ hs hγ hγγ sum_smul_bondDirection_standard hρ standardWeights_pos
    L hL hL5 hb₀ (sub_le_self _ hLi.le) hLi hε
  have hPa : ∀ κw : ℝ, (0 ≤ 2 ^ 6 * Real.exp (27 * κw) * C₁ ∧
      2 ^ 6 * Real.exp (27 * κw) * C₁ ≤ 32 * (2 * max C₁ C₂) * Real.exp (27 * κw)) ∧
      (0 ≤ 2 ^ 6 * Real.exp (27 * κw) * C₂ ∧
      2 ^ 6 * Real.exp (27 * κw) * C₂ ≤ 32 * (2 * max C₁ C₂) * Real.exp (27 * κw)) := fun κw ↦
    ⟨⟨by positivity, by
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.exp_pos (27 * κw)).le]⟩,
      ⟨by positivity, by
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.exp_pos (27 * κw)).le]⟩⟩
  refine ⟨2 * max C₁ C₂, by positivity, max M₁ M₂, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₁, hē₁, H₁⟩ := H₁ κ hκ
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂ κ hκ
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun CF CPph γw hCF ↦ ⟨fun N' _ Γ hΓ hΓΓ hanti m
    hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he he₀ hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞 X hX ↦ ?_,
    fun N' k₀ _ hk₀ Γ' hΓ' hΓΓ' m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e he he₀ hv heε hgain hℓ
      θ 𝒜 𝒞 h𝒜 h𝒞 X hX ↦ ?_⟩⟩
  · have key := printed_le_calibrated_localDeterminantConstant_of_le (M := (sc : ℝ))
      (CPph := CPph) (γw := γw) (hPa (κ + 2)).1.1 ((hPa (κ + 2)).1.2.trans hCF) zero_le_one le_rfl
    have hP : (0 : ℝ) ≤ (sc : ℝ) ^ 3 := by positivity
    have hE : (0 : ℝ) ≤ e ^ (1 / 4 : ℝ) := Real.rpow_nonneg he.le _
    have hQ := (Real.exp_pos (-(κ * AbelianGauge.Polymer.size K X))).le
    exact (H₁ N' Γ hΓ hΓΓ hanti m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
      (mul_exp_le_of_max_mul_exp_le_left hM) e he (he₀.trans (min_le_left _ _))
      hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞 X hX).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left key (by norm_num)) hP) hE) hQ)
  · have hbk := sub_le_blockPenaltyCoeff hL1' hk₀
    have hbk1 := blockPenaltyCoeff_le_one hL1' hk₀
    have key := printed_le_calibrated_localDeterminantConstant_of_le
      (M := ((sc / L ^ k₀ : ℕ) : ℝ)) (CPph := CPph) (γw := γw) (hPa (κ + 2)).2.1
      ((hPa (κ + 2)).2.2.trans hCF) (hb₀.le.trans hbk) hbk1
    have hP : (0 : ℝ) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 := by positivity
    have hE : (0 : ℝ) ≤ e ^ (1 / 4 : ℝ) := Real.rpow_nonneg he.le _
    have hQ := (Real.exp_pos (-(κ * AbelianGauge.Polymer.size K X))).le
    exact (H₂ (blockPenaltyCoeff L k₀) hbk hbk1 N' k₀ Γ' hΓ' hΓΓ' m hm0 hm1 sc K hNK hdvd hodd
      hN3 hsc (mul_exp_le_of_max_mul_exp_le_right hM) e he
      (he₀.trans (min_le_right _ _)) hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞 X hX).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left key (by norm_num)) hP) hE) hQ)

end AllLevels

section LevelZeroBlocks

variable {L N' : ℕ} [NeZero L] [NeZero N'] {ι : Type*}

/-- **The carrier's cornered level-zero `L`-blocks in coordinates**: `⌊x_ν / L⌋` in `ℤ/N'`.
These are not the source's centred blocks (QED3.tex 31a47c5 l.6884–6889); the source partition is
reached only after transport (CentredCharacterParity). -/
theorem torusCoarse_levelZero_apply (x : ι → ZMod (L ^ 0 * (L * N'))) (ν : ι) :
    torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) ν = (((x ν).val / L : ℕ) : ZMod N') := by
  have hlt : (x ν).val < L * N' := by
    have := (x ν).val_lt
    have h1 : L ^ 0 * (L * N') = L * N' := by rw [pow_zero, one_mul]
    omega
  simp only [torusCoarse, pow_zero, Nat.div_one]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- **The sites of a level-zero block with prescribed layers**: a block `e` of the carrier's
cornered `L`-blocks (the source partition only after transport, CentredCharacterParity) is in
bijection with the layer vectors `r : ι → Fin L` (`x_ν = L e_ν + r_ν`), so the
sites of `e` whose layer vector satisfies `Q` are counted by `Q`. -/
theorem card_filter_torusCoarse_levelZero [Fintype ι] [DecidableEq ι] (e : ι → ZMod N')
    (Q : (ι → Fin L) → Prop) [DecidablePred Q] :
    #{x : ι → ZMod (L ^ 0 * (L * N')) | torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) = e ∧
      Q fun ν ↦ ⟨(x ν).val % L, Nat.mod_lt _ (NeZero.pos L)⟩} = #{r | Q r} := by
  have hL : 0 < L := NeZero.pos L
  have hlt (r : ι → Fin L) (ν : ι) : L * (e ν).val + r ν < L ^ 0 * (L * N') := by
    have h1 := (e ν).val_lt
    have h2 := (r ν).2
    rw [pow_zero, one_mul]
    calc L * (e ν).val + r ν < L * (e ν).val + L := by omega
      _ = L * ((e ν).val + 1) := by ring
      _ ≤ L * N' := Nat.mul_le_mul_left _ h1
  have hval (r : ι → Fin L) (ν : ι) :
      (((L * (e ν).val + r ν : ℕ) : ZMod (L ^ 0 * (L * N')))).val = L * (e ν).val + r ν := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt r ν)]
  have hdiv (r : ι → Fin L) (ν : ι) : (L * (e ν).val + r ν) / L = (e ν).val ∧
      (L * (e ν).val + r ν) % L = r ν :=
    (Nat.div_mod_unique hL).2 ⟨by ring, (r ν).2⟩
  refine Finset.card_bij' (fun x _ ν ↦ ⟨(x ν).val % L, Nat.mod_lt _ hL⟩)
    (fun r _ ν ↦ ((L * (e ν).val + r ν : ℕ) : ZMod (L ^ 0 * (L * N')))) (fun x hx ↦ ?_)
    (fun r hr ↦ ?_) (fun x hx ↦ ?_) (fun r hr ↦ ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.2⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun ν ↦ ?_, ?_⟩
    · rw [torusCoarse_levelZero_apply, hval, (hdiv r ν).1, ZMod.natCast_zmod_val]
    · convert (Finset.mem_filter.1 hr).2 using 2 with ν
      exact Fin.ext (by dsimp only; rw [hval, (hdiv r ν).2])
  · have he := (Finset.mem_filter.1 hx).2.1
    funext ν
    have heν := congrFun he ν
    rw [torusCoarse_levelZero_apply] at heν
    have hq : (e ν).val = (x ν).val / L := by
      rw [← heν, ZMod.val_natCast, Nat.mod_eq_of_lt]
      have := (x ν).val_lt
      have h1 : L ^ 0 * (L * N') = L * N' := by rw [pow_zero, one_mul]
      exact Nat.div_lt_of_lt_mul (by omega)
    dsimp only
    rw [hq, Nat.div_add_mod, ZMod.natCast_zmod_val]
  · funext ν
    exact Fin.ext (by dsimp only; rw [hval, (hdiv r ν).2])

/-- **A level-zero block has `L^n` sites in each layer along `μ₀`**. -/
theorem card_filter_torusCoarse_levelZero_mod {n : ℕ} (e : Fin (n + 1) → ZMod N')
    (μ₀ : Fin (n + 1)) {t : ℕ} (ht : t < L) :
    #{x : Fin (n + 1) → ZMod (L ^ 0 * (L * N')) |
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) = e ∧ (x μ₀).val % L = t} = L ^ n := by
  have h := card_filter_torusCoarse_levelZero e (fun r : Fin (n + 1) → Fin L ↦ r μ₀ = ⟨t, ht⟩)
  have h2 := Fintype.card_filter_piFinset_const (Finset.univ : Finset (Fin L)) μ₀ ⟨t, ht⟩
  rw [Fintype.piFinset_univ, ite_eq_left (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel] at h2
  rw [← h2, ← h]
  congr 1

/-- **A level-zero block has `L^(n+1) |SignedPerm|` chamber sites**. -/
theorem card_filter_torusCoarse_levelZero_fst {n : ℕ} (e : Fin (n + 1) → ZMod N') :
    #{v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) |
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1) = e} =
        L ^ (n + 1) * Fintype.card (SignedPerm (Fin (n + 1))) := by
  rw [card_filter_fst_eq_mul (C := SignedPerm (Fin (n + 1)))
    fun x : Fin (n + 1) → ZMod (L ^ 0 * (L * N')) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) = e]
  have h := card_filter_torusCoarse_levelZero e (fun _ : Fin (n + 1) → Fin L ↦ True)
  simp only [and_true, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] at h
  rw [h]

end LevelZeroBlocks

end AffineSignedPerm
