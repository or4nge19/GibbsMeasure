/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedParametrix
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer

/-!
# Polymer propagators of the blocked chamber inverse

FBM1 Proposition 4.1 (`prop:weakened-polymer-propagators`), the polymer propagators: in the
setting of the walk expansion of `Model/ChamberDirac/BlockedParametrix`, with the support
`X_ω = X'_{ω₀} ∪ ⋯ ∪ X'_{ω_j}` of a walk (at most `K_c` cubes per corner), the **polymer
propagators** `S(Z) = ∑_{X_ω = Z} (h F_k⁻¹ h)_{ω₀} (⁅h, F⁆ F_k⁻¹ h)_{ω₁} ⋯`
(`Matrix.polymerKernel`) satisfy, for `r ≥ 1` with `2^(n+3) C_C C ℓ₁ r^{K_c} ≤ s`,

  `N(S(Z)) ≤ 2^(n+3) r^{K_c} C ℓ₁ r^{-#Z}`,  `∑_Z S(Z) = F⁻¹`

(`exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le`): FBM1
(polymer-propagator-bound) with `r = e^{κ'}`, `K_c = 27`, and (polymer-propagator-sum). The decay
is in the number `#Z` of cubes, which bounds FBM1's `d_M(Z) + 1`.

The locality of the polymer propagators (support and dependence on the data in `Z`) is not proved
here.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1, Proposition 4.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 4.1, the polymer propagators**: the walks of the blocked inverse grouped by
their support `X_ω = X'_{ω₀} ∪ walkSupport X' ω` give polymer propagators with
`N(S(Z)) ≤ 2^(n+3) r^{K_c} C ℓ₁ / r^{#Z}` that add up to `F⁻¹`. -/
theorem exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le (hn : 1 ≤ n)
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
      (∀ Z : Finset κ', (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
              X' (ω.2 0) ∪ walkSupport X' ω.2) 1
            (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
              (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁'
                φ₁ φL c) * cutoffMatrix sc k)
            (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
              blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
              Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
                (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
                cutoffMatrix sc k) Z) : ℝ) ≤
          2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) / r ^ #Z) ∧
      ∑ Z : Finset κ', polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
              X' (ω.2 0) ∪ walkSupport X' ω.2) 1
            (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
              (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁'
                φ₁ φL c) * cutoffMatrix sc k)
            (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
              blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
              Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
                (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
                cutoffMatrix sc k) Z =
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
  obtain ⟨-, hsum, -⟩ := isUnit_and_hasSum_walkProd_of_weightedRowNorm hω0 hωm hAS hP' hT' hq1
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
  refine ⟨fun Z ↦ ?_, ?_⟩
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
  · rw [sum_polymerKernel hω0 hωm _ 1 _ _ hP1 hT' hq1]
    simpa only [Matrix.one_mul] using hsum.tsum_eq

end AffineSignedPerm
