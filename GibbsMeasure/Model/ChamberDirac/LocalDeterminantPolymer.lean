/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalDeterminant
public import GibbsMeasure.Model.ChamberDirac.BlockedPolymer
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.PolymerMeasurable

/-!
# The local determinant of the blocked chamber operator

FBM1 Proposition 6.1 at the positive levels for the polymer propagators of
`Model/ChamberDirac/BlockedPolymer` with FBM1's penalty coefficients: the abstract local terms
of `Model/ChamberDirac/LocalDeterminant` instantiated with the walk expansion of the blocked
chamber operator.

## Main results

* `blockedParametrixPiece`, `blockedParametrixDefect`, `blockedPolymerKernel`: FBM1's local
  pieces `h_k F_k⁻¹ h_k`, defects `⁅h_k, F⁆ F_k⁻¹ h_k` and polymer propagators `S(Z)`, the family
  of `exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le` named.
* `exists_blockedPolymerKernel_spec`: Proposition 4.1 together with the invertibility of the
  blocked operator and the absolute convergence of the walk series (common constants).
* `continuous_blockPenaltyCoeffs`, `measurable_blockedParametrixPiece`,
  `measurable_blockedParametrixDefect`: the penalty coefficients, hence the local pieces, depend
  continuously (measurably) on the resolvent parameter `y`; with
  `Matrix.measurable_polymerKernel` the propagators are measurable in `y`.
* `blockedRowSupport`, `mem_blockedRowSupport`: the rows of `S(Z)` lie under the cutoffs of the
  corners of `Z` (locality, `exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero`).
* `exists_det_coarse_eq_mul_exp_sum_localDeterminant_blockedPolymerKernel`: for a coarse block
  algebra reproducing the fine means (`𝒬♯ 𝒬 = Π₁`, `𝒬♯ P_L 𝒬 = Π_L`, e.g. `blockAverage`,
  `blockLift` and the `L`-block mean of the unit lattice by `blockLift_mul_blockAverage`,
  `blockLift_mul_blockLift`, `blockAverage_mul_blockAverage`), FBM1's
  `δZ = det (b + b_L P_L) · exp (∑_Z Ẽ(Z))` and
  `|Ẽ(Z)| ≤ 2π ℓ₁⁻¹ b² q · #rows(Z) · 2^(n+3) r^{K_c} C ℓ₁ r^{-#Z} / b`, uniformly in the torus.
  The decay is in the number `#Z` of cubes, which bounds FBM1's `d_M(Z) + 1`; `#rows(Z)` is
  FBM1's `M³ |X|_M` times the components.

FBM1 uses the unprimed (right) propagators `S_{k,y}(X)` in the determinant integral, as here.

## Not covered

Complex connections are not in `Model/ChamberDirac` (the link fields and phases are
`U(1)`-valued); see `Model/ChamberDirac/LocalDeterminant` for what this leaves of Propositions 6.1
and 6.2.

## References

* FBM1: *Chamber fermion locality and local integration*, §§4.1, 6.1, Propositions 4.1 and 6.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix MeasureTheory Complex
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-! ### The parametrix pieces and the polymer propagators -/

section Defs

variable {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B B₁ : Type*}
  [DecidableEq B] [DecidableEq B₁] (β : (Fin (n + 1) → ZMod N) → B)
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
  (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (Γ : Matrix s s ℂ)
  (φ₁' φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)

/-- **The local piece** `h_k F_k⁻¹ h_k` of the parametrix of the blocked chamber operator at the
corner `k` (FBM1 §4.1): the cutoff, the inverse of the localized operator, the cutoff. -/
def blockedParametrixPiece (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
    (fun v ↦ β₁ v.1) M (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) * cutoffMatrix sc k

/-- **The defect** `⁅h_k, F⁆ F_k⁻¹ h_k` of the parametrix at the corner `k` (FBM1 §4.1). -/
def blockedParametrixDefect (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  ⁅cutoffMatrix (s := s) (N := N) sc k, blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ)
      (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
    Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1) M
      (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) * cutoffMatrix sc k

/-- **FBM1's polymer propagator** `S(Z)` (polymer-propagator) of the blocked chamber operator:
the walks of the parametrix whose support `X'_{ω₀} ∪ walkSupport X' ω` is `Z`
(`Matrix.polymerKernel`; the family of
`exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le`). -/
def blockedPolymerKernel [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
      X' (ω.2 0) ∪ walkSupport X' ω.2) 1
    (blockedParametrixPiece γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c)
    (blockedParametrixDefect γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c) Z

end Defs

/-! ### Invertibility and summability -/

/-- **FBM1 Proposition 4.1 with invertibility and absolute convergence**: in the setting of
`exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le` (with the same constants), the
blocked operator `F` is invertible, the walk series of every polymer propagator converges
absolutely, `N(S(Z)) ≤ 2^(n+3) r^{K_c} C ℓ₁ r^{-#Z}` and `∑_Z S(Z) = F⁻¹`. -/
theorem exists_blockedPolymerKernel_spec (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * (L * ℓ₁)) ≤ sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
      (∀ Z : Finset κ', Summable fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        if X' (ω.2 0) ∪ walkSupport X' ω.2 = Z then
          (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
            (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
            walkProd
              (blockedParametrixPiece γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL c)
              (blockedParametrixDefect γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL c)
              ω.2 else 0) ∧
      (∀ Z : Finset κ', (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedPolymerKernel γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL c X'
            Z) : ℝ) ≤
          2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) ∧
      ∑ Z : Finset κ',
          blockedPolymerKernel γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL c X' Z =
        Ring.inverse (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s) (B := B) (B₁ := B₁)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu
    hφ₁ hφL hsmall ↦ ?_⟩
  obtain ⟨-, -, hAS, hP, hT⟩ := hcore N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hsc0 : (0 : ℝ) < sc := by
    have : 1 ≤ (n + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (by omega) (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁)))
    exact_mod_cast (by omega : 0 < sc)
  have hℓ₁0 : (0 : ℝ) ≤ ℓ₁ := Nat.cast_nonneg _
  have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
  set q : ℝ := 2 ^ (n + 1) * (CC / sc * (2 * (C * ℓ₁))) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hρq : r ^ Kc * q ≤ 1 / 2 := by
    rw [hqdef, div_mul_eq_mul_div, ← mul_div_assoc, mul_div_assoc', div_le_iff₀ hsc0]
    calc r ^ Kc * (2 ^ (n + 1) * (CC * (2 * (C * ℓ₁)))) =
          1 / 2 * (2 ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc) := by ring
      _ ≤ 1 / 2 * sc := mul_le_mul_of_nonneg_left hM' (by norm_num)
  have hq : q ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hq0 hrK) hρq
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul (by positivity) fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hP' := (Real.le_toNNReal_iff_coe_le (by positivity)).2 hP
  have hT' := (Real.le_toNNReal_iff_coe_le hq0).2 hT
  have hq1 : q.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0, NNReal.coe_one]
    linarith
  obtain ⟨hU, hsum, -⟩ := isUnit_and_hasSum_walkProd_of_weightedRowNorm hω0 hωm hAS hP' hT' hq1
  have hP1 := (show weightedRowNorm ω (∑ i, ((1 : Matrix _ _ ℂ) * (cutoffMatrix sc i *
      Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
        (m + ρ / 2 * ∑ i, w i) (nbhdCube sc i) u (g i) Γ φ₁' φ₁ φL c) *
          cutoffMatrix sc i)).map (‖·‖)) ≤ _ by simpa only [Matrix.one_mul] using hP')
  have hsupp : ∀ ω' : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)),
      #(X' (ω'.2 0) ∪ walkSupport X' ω'.2) ≤ Kc * (ω'.1 + 1) := fun ω' ↦ by
    refine (card_union_le _ _).trans ?_
    have := card_walkSupport_le hX' ω'.2
    have := hX' (ω'.2 0)
    nlinarith
  have hpq : r.toNNReal ^ Kc * q.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ hq0, NNReal.coe_one]
    linarith
  refine ⟨hU, fun Z ↦ summable_polymerKernel hω0 hωm _ 1 _ _ hP1 hT' hq1 Z, fun Z ↦ ?_, ?_⟩
  · have hN := weightedRowNorm_polymerKernel_le hω0 hωm hsupp 1 _ _ hP1 hT'
      (p := r.toNNReal) (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; exact hr)
      hpq Z
    refine (NNReal.coe_le_coe.2 hN).trans ?_
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub hpq.le, NNReal.coe_pow,
      NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hq0, NNReal.coe_one]
    have hrZ : 0 < r ^ #Z := by positivity
    rw [div_le_div_iff_of_pos_right hrZ]
    have hden : (1 : ℝ) / 2 ≤ 1 - r ^ Kc * q := by linarith
    calc r ^ Kc * (2 ^ (n + 1) * (2 * (C * ℓ₁)) / (1 - r ^ Kc * q))
        ≤ r ^ Kc * (2 ^ (n + 1) * (2 * (C * ℓ₁)) / (1 / 2)) := by gcongr
      _ = 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by ring
  · unfold blockedPolymerKernel blockedParametrixPiece blockedParametrixDefect
    rw [sum_polymerKernel hω0 hωm _ 1 _ _ hP1 hT' hq1]
    simpa only [Matrix.one_mul] using hsum.tsum_eq

/-! ### Continuity in the resolvent parameter -/

theorem continuous_penaltyLight {b : ℝ} (hb : 0 < b) : Continuous (penaltyLight b) := by
  unfold penaltyLight
  exact (continuous_const.mul (continuous_ofReal.mul continuous_const)).div
    (continuous_const.add (continuous_ofReal.mul continuous_const))
    fun t ↦ ofReal_add_mul_I_ne_zero hb t

theorem continuous_penaltySum {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    Continuous (penaltySum b c) := by
  unfold penaltySum
  refine (continuous_const.mul (continuous_const.add (continuous_ofReal.mul continuous_const))).div
    (continuous_const.add (continuous_ofReal.mul continuous_const)) fun t ↦ ?_
  have h := ofReal_add_mul_I_ne_zero (show 0 < b + c by linarith) t
  push_cast at h
  exact h

/-- FBM1's penalty coefficients are continuous in the resolvent parameter `y`. -/
theorem continuous_blockPenaltyCoeffs (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (x : Bool × Bool) : Continuous fun y ↦ blockPenaltyCoeffs a b c y x := by
  unfold blockPenaltyCoeffs
  refine continuous_const.mul ?_
  split_ifs <;> first
    | exact continuous_penaltySum hb hc
    | exact (continuous_penaltySum hb hc).comp continuous_neg
    | exact continuous_penaltyLight hb
    | exact (continuous_penaltyLight hb).comp continuous_neg

/-- The blocked chamber operator is continuous in its penalty coefficients. -/
theorem continuous_blockedChamberDirac_comp {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (S P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    {c : ℝ → Bool × Bool → ℂ} (hc : ∀ a, Continuous fun y ↦ c y a) :
    Continuous fun y ↦ blockedChamberDirac γ w ρ p M u S P₁ P_L (c y) := by
  unfold blockedChamberDirac
  exact continuous_const.add (continuous_finsetSum _ fun a _ ↦ (hc a).smul continuous_const)

section Measurable

variable {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B B₁ : Type*}
  [DecidableEq B] [DecidableEq B₁] (β : (Fin (n + 1) → ZMod N) → B)
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
  (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (Γ : Matrix s s ℂ)
  (φ₁' φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
  {c : ℝ → Bool × Bool → ℂ}

theorem measurable_blockedParametrixPiece (hc : ∀ a, Continuous fun y ↦ c y a)
    (k : Fin (n + 1) → ZMod K) :
    Measurable fun y ↦ blockedParametrixPiece γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL (c y) k := by
  unfold blockedParametrixPiece localBlockedChamberDirac
  exact (measurable_const.matrix_mul
    (continuous_blockedChamberDirac_comp γ w ρ p M _ _ _ _ hc).measurable.matrix_ringInverse
    ).matrix_mul measurable_const

theorem measurable_blockedParametrixDefect (hc : ∀ a, Continuous fun y ↦ c y a)
    (k : Fin (n + 1) → ZMod K) :
    Measurable fun y ↦ blockedParametrixDefect γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL (c y) k := by
  unfold blockedParametrixDefect localBlockedChamberDirac
  have hF := continuous_blockedChamberDirac_comp γ w ρ p M u ((1 : Matrix _ _ ℂ) ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) hc
  have hlie : Continuous fun y ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
      blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
        (blockMean (fun v ↦ β v.1) φL) (c y)⁆ := by
    simp only [Ring.lie_def]
    exact (continuous_const.mul hF).sub (hF.mul continuous_const)
  exact (hlie.measurable.matrix_mul
    (continuous_blockedChamberDirac_comp γ w ρ p M _ _ _ _ hc).measurable.matrix_ringInverse
    ).matrix_mul measurable_const

open scoped Classical in
/-- **The rows of a polymer propagator** (FBM1 Proposition 4.1, locality): the chamber indices
at which the cutoff `h_k` of some corner `k` with `X'_k ⊆ Z` does not vanish. -/
def blockedRowSupport [NeZero K] {κ' : Type*} (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') : Finset (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :=
  Finset.univ.filter fun a ↦ ∃ k, X' k ⊆ Z ∧ cosCubePartition sc k a.1.1 ≠ 0

/-- **The polymer propagators live on their rows** (FBM1 Proposition 4.1, locality): a nonzero
entry of `S(Z)` lies in a row of `blockedRowSupport sc X' Z`. -/
theorem mem_blockedRowSupport [NeZero K] {κ' : Type*} [DecidableEq κ']
    (c' : Bool × Bool → ℂ) (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    {i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : blockedPolymerKernel γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c' X' Z i j ≠ 0) :
    i ∈ blockedRowSupport (s := s) sc X' Z := by
  obtain ⟨k, hk, hc⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
    (sc := sc) (G := fun k ↦ Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
      (fun v ↦ β₁ v.1) M (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c'))
    (A := blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
      (blockMean (fun v ↦ β v.1) φL) c') X' Z h).1
  classical
  simp only [blockedRowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨k, hk, hc⟩

end Measurable

/-! ### The local determinant of the blocked chamber operator -/

/-- **FBM1 Proposition 6.1 on the blocked chamber operator**, `k ≥ 1`: in the setting of
`exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le` with FBM1's penalty coefficients
(`blockPenaltyCoeffs` at mesh `ℓ₁⁻¹`, `b = b_k`, `b_L`), for a coarse block algebra `𝒬`, `𝒬♯`,
`P_L` reproducing the fine means (`𝒬♯ 𝒬 = Π₁`, `𝒬♯ P_L 𝒬 = Π_L`) and intertwining `γ₅`:

* `δZ = det (b + b_L P_L - ℓ₁⁻¹ b² 𝒬 F_∞⁻¹ 𝒬♯) = det (b + b_L P_L) · exp (∑_Z Ẽ(Z))`, `Ẽ(Z)` the
  local determinant term of the polymer propagators `S_y(Z)`;
* `|Ẽ(Z)| ≤ 2π ℓ₁⁻¹ b² q · #rows(Z) · 2^(n+3) r^{K_c} C ℓ₁ r^{-#Z} / b`, `rows(Z)` the
  chamber indices under the cutoffs of the corners of `Z` (`blockedRowSupport`).

The fine operators `F_∞`, `F_y` are invertible, the propagators are measurable in `y` and add up
to `F_y⁻¹`; all constants are those of `exists_blockedPolymerKernel_spec`. -/
theorem exists_det_coarse_eq_mul_exp_sum_localDeterminant_blockedPolymerKernel (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b bL : ℝ} (hb : 0 < b) (hbL : 0 < bL) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] [Fintype B₁] :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * (L * ℓ₁)) ≤ sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
        (Q' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
        (Su P : Matrix (B₁ × s) (B₁ × s) ℂ),
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) * Q' = Q' * Su →
      Su.IsHermitian → Su * Su = 1 → P.IsHermitian → P * P = P → Su * P = P * Su →
      Q' * Q = blockMean (fun v ↦ β₁ v.1) φ₁' → Q' * P * Q = blockMean (fun v ↦ β v.1) φL →
      ∀ q : ℝ, 0 ≤ q → (∀ x i j, ‖(Q' * penaltyPiece Su 1 P x * Q) i j‖ ≤ q) →
      ((b : ℂ) • 1 + (bL : ℂ) • P - Q * (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u
          (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q) (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ)))⁻¹ *
            ((((ℓ₁ : ℝ)⁻¹ * b ^ 2 : ℝ) : ℂ) • Q')).det =
          ((b : ℂ) • 1 + (bL : ℂ) • P).det * exp (∑ Z : Finset κ',
            localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2) Q Q'
              (fun y ↦ blockedPolymerKernel γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL
            (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y) X' Z)) ∧
        ∀ Z : Finset κ', ‖localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2) Q Q'
              (fun y ↦ blockedPolymerKernel γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL
            (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y) X' Z)‖ ≤
          2 * Real.pi * ((ℓ₁ : ℝ)⁻¹ * b ^ 2) * q * (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
            (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) / b := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ := exists_blockedPolymerKernel_spec γ w ρ hn hγ
    hγγ hw hρ hw0 L hb.le (κ := b * bL / (b + bL)) (by positivity) (s := s) (B := B) (B₁ := B₁)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ
    m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
    Q Q' Su P hS hSu hSuSu hP hPP hSP hQQ hQPQ q hq0 hq ↦ ?_⟩
  have hℓ : (0 : ℝ) ≤ (ℓ₁ : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hspec' := fun (c' : Bool × Bool → ℂ) h1 h2 h3 ↦ hspec N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ
    hΓ hΓΓ c' h1 h2 h3 m hm0 hm1 sc K hNK hK hsc κ' X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu hφ₁
    hφL hsmall
  have hbounds := blockPenaltyCoeffs_bounds hℓ hb hbL
  have hy := fun y : ℝ ↦ hspec' (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)
    (fun x ↦ by rw [div_eq_inv_mul]; exact (hbounds y).1 x) (hbounds y).2.1
    (fun σ ↦ by rw [div_eq_inv_mul]; exact (hbounds y).2.2 σ)
  have hinf := hspec' (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ))
    (fun _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.ofReal_re]
      rw [div_eq_inv_mul]; nlinarith [mul_nonneg hℓ hb.le])
    (fun _ ↦ by rw [Complex.ofReal_re]; positivity)
    (fun _ ↦ by
      rw [Complex.ofReal_re, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ hℓ
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hb hbL])
  have hab2 : (0 : ℝ) ≤ (ℓ₁ : ℝ)⁻¹ * b ^ 2 := by positivity
  set G : Finset κ' → ℝ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := fun Z y ↦
    blockedPolymerKernel γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL
      (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y) X' Z with hGdef
  have hcont : ∀ x, Continuous fun y ↦ blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y x :=
    continuous_blockPenaltyCoeffs _ hb hbL.le
  have hG : ∀ Z ∈ (Finset.univ : Finset (Finset κ')), Measurable (G Z) := fun Z _ ↦
    measurable_polymerKernel _ 1
      (measurable_blockedParametrixPiece γ w ρ p β β₁ _ sc u g Γ φ₁' φ₁ φL hcont)
      (measurable_blockedParametrixDefect γ w ρ p β β₁ _ sc u g Γ φ₁' φ₁ φL hcont) Z
      fun y ↦ (hy y).2.1 Z
  have hw1 : ∀ i j, 1 ≤ expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) i j := fun i j ↦
    one_le_expWeight (div_nonneg hϑ.le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  set T : Finset κ' → ℝ := fun Z ↦ #(blockedRowSupport (s := s) (N := N) sc X' Z) *
    (2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) with hTdef
  have hT : ∀ Z ∈ (Finset.univ : Finset (Finset κ')), ∀ y, 0 < y →
      ∑ i, ∑ j, ‖G Z y i j‖ ≤ T Z := fun Z _ y _ ↦
    (sum_sum_norm_le_card_mul_weightedRowNorm hw1 _
      fun i j h ↦ mem_blockedRowSupport γ w ρ p β β₁ _ sc u g Γ φ₁' φ₁ φL _ X' Z h).trans
      (mul_le_mul_of_nonneg_left ((hy y).2.2.1 Z) (Nat.cast_nonneg _))
  have hFinf : IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ) (Q' * Q)
      (Q' * P * Q) (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ))).det := by
    rw [hQQ, hQPQ]
    exact (isUnit_iff_isUnit_det _).1 hinf.1
  have hFy : ∀ y : ℝ, 0 ≤ y → IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u
      (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q) (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)).det := by
    intro y _
    rw [hQQ, hQPQ]
    exact (isUnit_iff_isUnit_det _).1 (hy y).1
  have hsum : ∀ y : ℝ, 0 < y → ∑ Z ∈ (Finset.univ : Finset (Finset κ')), G Z y =
      (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q)
        (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y))⁻¹ := by
    intro y _
    rw [hQQ, hQPQ, nonsing_inv_eq_ringInverse]
    exact (hy y).2.2.2
  refine ⟨?_, fun Z ↦ ?_⟩
  · have h := det_coarse_eq_mul_exp_sum_localDeterminant γ w ρ p (m + ρ / 2 * ∑ i, w i) u hb
      hbL.le (ℓ₁ : ℝ)⁻¹ hS hSu hSuSu hP hPP hSP hFinf hFy hq0 hq Finset.univ hsum hG T hT
    convert h using 3
  · exact norm_localDeterminant_le hSu hSuSu hP hPP hSP hb hbL.le hab2 hq0 hq (G Z)
      fun y hy0 ↦ hT Z (Finset.mem_univ Z) y hy0

end AffineSignedPerm
