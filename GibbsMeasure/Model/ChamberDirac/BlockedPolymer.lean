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

  `N(S(Z)) ≤ 2^(n+3) r^{K_c} C ℓ₁ r^{-#Z}`,  `∑_Z S(Z) = F⁻¹`,  `N(S(s)) ≤ 2^(n+3) r^{K_c} C ℓ₁`

for the weakened family `S(s) = ∑_Z s^Z S(Z)` with `|s_□| ≤ r` (`Parametrix.weakenedSum`)
(`exists_weightedRowNorm_polymerKernel_blockedChamberDirac_le`): FBM1 (polymer-propagator-bound)
with `r = e^{κ'}`, `K_c = 27`, (polymer-propagator-sum), and (weakened-propagator-bound) with
`r = M^{α₀}`. The decay is in the number `#Z` of cubes, which bounds FBM1's `d_M(Z) + 1`.

**Locality.** For any local inverses and operator, a nonzero entry `S(Z)(a, b)` has `h_k(a) ≠ 0`
and `h_{k'}(b) ≠ 0` for corners with `X'_k, X'_{k'} ⊆ Z`
(`exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero`): with `X'_k ⊇` the cube of
`k`, `S(Z)` is supported on the sites of `Z`. With `8 (n + 1) L ℓ₁ ≤ s`, `S(Z)` reads the link
field and the phases only on the enlarged cubes `W_k`, `X'_k ⊆ Z`
(`polymerKernel_blockedChamberDirac_congr`): the local operators read their data only on `W_k`
(`localBlockedChamberDirac_congr`), and so do the defect commutators `⁅h_k, F⁆`
(`lie_cutoffMatrix_blockedChamberDirac_congr`).

The left and symmetrized families are in `Model/ChamberDirac/BlockedSymmetrized`; the Hölder
bound of the weakened family is in `Model/ChamberDirac/BlockedWalkHolder`.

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
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
              X' (ω.2 0) ∪ walkSupport X' ω.2) 1
            (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
              (fun v ↦ β v.1) (fun v ↦ β₁ v.1) (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁'
                φ₁ φL c) * cutoffMatrix sc k)
            (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
              blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
              Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1)
                (m + ρ / 2 * ∑ i, w i) (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
                cutoffMatrix sc k)) t) : ℝ) ≤
          2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by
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
  have hr' : 1 ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    exact hr
  refine ⟨fun Z ↦ ?_, ?_, fun t ht ↦ ?_⟩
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
  · have hN := weightedRowNorm_weakenedSum_polymerKernel_le hω0 hωm hsupp 1 _ _ hP1 hT' hr' hpq
      (s := t) fun a ↦ by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by linarith)]
        exact ht a
    refine (NNReal.coe_le_coe.2 hN).trans ?_
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hpq.le, NNReal.coe_pow, NNReal.coe_mul,
      NNReal.coe_pow, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ hq0, NNReal.coe_one, div_le_iff₀ (by linarith only [hρq])]
    calc r ^ Kc * (2 ^ (n + 1) * (2 * (C * ℓ₁))) =
          2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) * (1 / 2) := by ring
      _ ≤ 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) * (1 - r ^ Kc * q) :=
          mul_le_mul_of_nonneg_left (by linarith only [hρq]) (by positivity)

/-! ### Locality of the polymer propagators -/

section Locality

variable {N K : ℕ} [NeZero N] {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}

/-- **The localized operator reads the data only on its enlarged cube.** -/
theorem localBlockedChamberDirac_congr {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    (β : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → B)
    (β₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → B₁) (M : ℝ)
    (W : (Fin (n + 1) → ZMod N) → Prop) [DecidablePred W] (g : (Fin (n + 1) → ZMod N) → Circle)
    (Γ : Matrix s s ℂ) (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle}
    {φ₁' ψ₁ φL ψL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle}
    (hu : ∀ x μ, W x → u (linkEquiv (x, μ)) = u' (linkEquiv (x, μ)))
    (hφ₁ : ∀ v, W v.1 → φ₁' v = ψ₁ v) (hφL : ∀ v, W v.1 → φL v = ψL v) :
    localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c =
      localBlockedChamberDirac p γ w ρ β β₁ M W u' g Γ ψ₁ φ₁ ψL c := by
  have h1 : localLinkField p W u g = localLinkField p W u' g := funext fun b ↦ by
    unfold localLinkField
    split_ifs with hb
    · have h := hu _ (linkEquiv.symm b).2 hb
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h
    · rfl
  have h2 : ∀ (φ ψ φ₀ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      (∀ v, W v.1 → φ v = ψ v) → localPhase W φ φ₀ g = localPhase W ψ φ₀ g :=
    fun φ ψ φ₀ h ↦ funext fun v ↦ by
      unfold localPhase
      split_ifs with hv
      · exact h v hv
      · rfl
  rw [localBlockedChamberDirac, localBlockedChamberDirac, h1, h2 _ _ _ hφ₁, h2 _ _ _ hφL]

/-- **The defect commutator reads the data only on the enlarged cube**: with
`8 (n + 1) L ℓ₁ ≤ s` the rows of the blocked operator meeting the support of `h_k` read the link
field and the phases only on `W_k`, so data agreeing on `W_k` give the same `⁅h_k, F⁆`. -/
theorem lie_cutoffMatrix_blockedChamberDirac_congr
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁]
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') (M : ℝ)
    (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ) {sc : ℕ} (hsc : 8 * ((n + 1) * (L * ℓ₁)) ≤ sc)
    (k : Fin (n + 1) → ZMod K)
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle}
    {φ₁' ψ₁ φL ψL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle}
    (hu : ∀ x μ, nbhdCube sc k x → u (linkEquiv (x, μ)) = u' (linkEquiv (x, μ)))
    (hφ₁ : ∀ v, nbhdCube sc k v.1 → φ₁' v = ψ₁ v) (hφL : ∀ v, nbhdCube sc k v.1 → φL v = ψL v) :
    ⁅cutoffMatrix (s := s) (N := N) sc k, blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ =
      ⁅cutoffMatrix (s := s) (N := N) sc k, blockedChamberDirac γ w ρ p M u' (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) ψ₁) (blockMean (fun v ↦ β v.1) ψL) c⁆ := by
  set R : ℝ := ((n : ℝ) + 1) * ((L * ℓ₁ : ℕ) : ℝ) with hRdef
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hR1 : (1 : ℝ) ≤ R := by
    have : (1 : ℝ) ≤ (L * ℓ₁ : ℕ) := by exact_mod_cast hLℓ
    rw [hRdef]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsc' : 4 * (2 * R) ≤ sc := by
    have : ((8 * ((n + 1) * (L * ℓ₁)) : ℕ) : ℝ) ≤ sc := by exact_mod_cast hsc
    rw [hRdef]
    push_cast at this ⊢
    linarith
  have hsc0 : 0 < sc := by
    have : 0 < 8 * ((n + 1) * (L * ℓ₁)) := by positivity
    omega
  -- membership in the enlarged cube near the support of the cutoff
  have hW : ∀ {x y : Fin (n + 1) → ZMod N}, cosCubePartition sc k x ≠ 0 →
      torusDist x y ≤ 2 * R → nbhdCube sc k y := fun hx hxy ν ↦
    lt_circleDist_of_cosCubePartition_ne_zero hsc0 hx hsc' hxy ν
  ext a b
  unfold cutoffMatrix
  rw [lie_diagonal_apply, lie_diagonal_apply]
  by_cases hdab : cosCubePartition sc k a.1.1 = cosCubePartition sc k b.1.1
  · rw [hdab]
    ring
  set F := blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
    (blockMean (fun v ↦ β v.1) φL) c with hF
  set F' := blockedChamberDirac γ w ρ p M u' (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) ψ₁)
    (blockMean (fun v ↦ β v.1) ψL) c with hF'
  by_cases h0 : F a b = 0 ∧ F' a b = 0
  · rw [h0.1, h0.2]
  have hab : torusDist a.1.1 b.1.1 ≤ R := by
    rcases not_and_or.1 h0 with h | h
    · exact torusDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ M u hLℓ hβ hnest Γ φ₁' φL c h
    · exact torusDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ M u' hLℓ hβ hnest Γ ψ₁ ψL c h
  -- a site of the support of the cutoff within `R` of `a`
  obtain ⟨x, hx, hxa⟩ : ∃ x : Fin (n + 1) → ZMod N, cosCubePartition sc k x ≠ 0 ∧
      torusDist x a.1.1 ≤ R := by
    by_cases ha : cosCubePartition sc k a.1.1 = 0
    · exact ⟨b.1.1, fun hb ↦ hdab (ha.trans hb.symm), by rw [torusDist_comm]; exact hab⟩
    · exact ⟨a.1.1, ha, by rw [torusDist_self]; linarith⟩
  have hrow : F a b = F' a b := by
    refine blockedChamberDirac_row_congr p γ w ρ M Γ c a (fun i ↦ bondPhase_congr p a.1
      (fun μ ↦ ⟨hu _ μ (hW hx (by linarith)), hu _ μ (hW hx ?_)⟩) i)
      (fun σ e ↦ blockMean_row_congr (fun v ↦ β₁ v.1) (a.1, σ) (fun v hv ↦ hφ₁ v (hW hx ?_)) e)
      (fun σ e ↦ blockMean_row_congr (fun v ↦ β v.1) (a.1, σ) (fun v hv ↦ hφL v (hW hx ?_)) e) b
    · have h1 : torusDist a.1.1 (a.1.1 - p (Pi.single μ 1)) ≤ 1 := by
        have h := torusDist_add_single_le (a.1.1 - Pi.single μ 1) μ
        rw [sub_add_cancel] at h
        rw [hp, torusDist_comm]
        exact h
      linarith [torusDist_triangle x a.1.1 (a.1.1 - p (Pi.single μ 1))]
    · have hv' : β a.1.1 = β v.1 := hnest _ _ hv.symm
      have h1 : torusDist a.1.1 v.1 ≤ R := torusDist_le_of_block_eq (β := β) hp hβ hv'
      linarith [torusDist_triangle x a.1.1 v.1]
    · have hv' : β a.1.1 = β v.1 := hv.symm
      have h1 : torusDist a.1.1 v.1 ≤ R := torusDist_le_of_block_eq (β := β) hp hβ hv'
      linarith [torusDist_triangle x a.1.1 v.1]
  rw [hrow]

variable [NeZero K] {κ' : Type*} [DecidableEq κ'] {sc : ℕ}
  {G G' : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
  {A A' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}

omit [NeZero K] in
/-- **FBM1 Proposition 4.1, the support of the polymer propagators**: for any local inverses `G`
and operator `A`, a nonzero entry `S(Z)(a, b)` of the polymer kernel of the walks
`(h G h)_{ω₀} (⁅h, A⁆ G h)_{ω₁} ⋯` has `h_k(a) ≠ 0` and `h_{k'}(b) ≠ 0` for corners `k`, `k'` with
`X'_k, X'_{k'} ⊆ Z`. -/
theorem exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : polymerKernel (X := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2) 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, A⁆ * G k * cutoffMatrix sc k) Z a b ≠ 0) :
    (∃ k, X' k ⊆ Z ∧ cosCubePartition sc k a.1.1 ≠ 0) ∧
      ∃ k, X' k ⊆ Z ∧ cosCubePartition sc k b.1.1 ≠ 0 := by
  obtain ⟨ω, hω, hne⟩ := exists_apply_ne_zero_of_polymerKernel_apply_ne_zero h
  have hX : ∀ i, X' (ω.2 i) ⊆ Z := fun i ↦ hω ▸ subset_union_walkSupport X' ω.2 i
  rw [Matrix.one_mul, walkProd] at hne
  have hcol : ∀ (k : Fin (n + 1) → ZMod K)
      (Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
      (d : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s),
      (Y * cutoffMatrix (s := s) (N := N) sc k) d b ≠ 0 → cosCubePartition sc k b.1.1 ≠ 0 :=
    fun k Y d hd h0 ↦ hd (by rw [cutoffMatrix, mul_diagonal, h0, Complex.ofReal_zero, mul_zero])
  refine ⟨⟨ω.2 0, hX 0, fun h0 ↦ hne ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, cutoffMatrix, diagonal_mul, h0, Complex.ofReal_zero,
      zero_mul]
  · rcases exists_mem_cons_apply_ne_zero_of_mul_prod_apply_ne_zero hne with
      ⟨d, hd⟩ | ⟨M, hM, d, hd⟩
    · exact ⟨ω.2 0, hX 0, hcol _ _ d hd⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hM
      exact ⟨ω.2 j.succ, hX _, hcol _ _ d hd⟩

omit [NeZero K] in
/-- **FBM1 Proposition 4.1, the polymer propagators read only their data**: if the local inverses
and the defect commutators agree for the corners `k` with `X'_k ⊆ Z`, the polymer kernels of `Z`
agree. -/
theorem polymerKernel_cutoff_congr (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (h : ∀ k, X' k ⊆ Z → G k = G' k ∧
      ⁅cutoffMatrix (s := s) (N := N) sc k, A⁆ = ⁅cutoffMatrix (s := s) (N := N) sc k, A'⁆) :
    polymerKernel (X := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (Y := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2) 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, A⁆ * G k * cutoffMatrix sc k) Z =
      polymerKernel (X := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (Y := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2) 1 (fun k ↦ cutoffMatrix sc k * G' k * cutoffMatrix sc k)
        (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, A'⁆ * G' k * cutoffMatrix sc k) Z :=
  polymerKernel_congr (fun ω i ↦ subset_union_walkSupport X' ω.2 i) 1 fun k hk ↦
    ⟨by rw [(h k hk).1], by rw [(h k hk).1, (h k hk).2]⟩

omit [NeZero K] in
/-- **FBM1 Proposition 4.1, the locality of the polymer propagators of the blocked inverse**: with
`8 (n + 1) L ℓ₁ ≤ s`, the polymer propagator `S(Z)` of the walk expansion reads the link field and
the phases only on the enlarged cubes `W_k` of the corners `k` with `X'_k ⊆ Z`. -/
theorem polymerKernel_blockedChamberDirac_congr
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁]
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x') (M : ℝ)
    (Γ : Matrix s s ℂ) (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) (hsc : 8 * ((n + 1) * (L * ℓ₁)) ≤ sc)
    (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle)
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle}
    {φ₁' ψ₁ φL ψL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle} (Z : Finset κ')
    (hagree : ∀ k, X' k ⊆ Z →
      (∀ x μ, nbhdCube sc k x → u (linkEquiv (x, μ)) = u' (linkEquiv (x, μ))) ∧
      (∀ v, nbhdCube sc k v.1 → φ₁' v = ψ₁ v) ∧ (∀ v, nbhdCube sc k v.1 → φL v = ψL v)) :
    polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2)
        (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) _ ℂ)
      (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
        (fun v ↦ β v.1) (fun v ↦ β₁ v.1) M (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) *
          cutoffMatrix sc k)
      (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
        Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1) M
          (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c) * cutoffMatrix sc k) Z =
    polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2)
        (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) _ ℂ)
      (fun k ↦ cutoffMatrix sc k * Ring.inverse (localBlockedChamberDirac p γ w ρ
        (fun v ↦ β v.1) (fun v ↦ β₁ v.1) M (nbhdCube sc k) u' (g k) Γ ψ₁ φ₁ ψL c) *
          cutoffMatrix sc k)
      (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, blockedChamberDirac γ w ρ p M u' (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) ψ₁) (blockMean (fun v ↦ β v.1) ψL) c⁆ *
        Ring.inverse (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1) M
          (nbhdCube sc k) u' (g k) Γ ψ₁ φ₁ ψL c) * cutoffMatrix sc k) Z :=
  polymerKernel_cutoff_congr X' Z fun k hk ↦
    ⟨by rw [localBlockedChamberDirac_congr γ w ρ _ _ M _ (g k) Γ φ₁ c (hagree k hk).1
          (hagree k hk).2.1 (hagree k hk).2.2],
      lie_cutoffMatrix_blockedChamberDirac_congr γ w ρ hp hβ hnest M Γ c hsc k (hagree k hk).1
        (hagree k hk).2.1 (hagree k hk).2.2⟩

end Locality

end AffineSignedPerm
