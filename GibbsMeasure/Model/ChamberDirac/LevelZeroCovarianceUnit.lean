/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroCovarianceDomain

/-!
# The level-zero covariance at `s = 1` is invertible

QED3.tex (31a47c5) eq:level-zero-covariance (l.7730–7733: `F_0 = D_A + μ + b_L J P_L J^*`,
`Γ_0 = F_0⁻¹`, `δZ_0(A) = det F_0 ≠ 0`) with eq:local-level-zero-families (l.7764–7767, "At `s = 1`
these are the exact operators"): the symmetrized level-zero covariance at `s = 1` is the inverse
of `F_0(A)` **and is a unit**. `Γ_0(1, A) = F_0(A)⁻¹` alone does not give this (the matrix inverse
of a singular matrix is `0`); the invertibility of `F_0(A)` is the first conclusion of
`exists_levelZeroPolymerKernel_spec`, and the two constant tuples are intersected by their
maxima.

* `exists_levelZeroCovariance_one_eq_inv_and_isUnit`: at the hypotheses of
  `exists_levelZeroCovariance_one_eq_inv` (complex data within `δ` of local pure gauges).
* `exists_levelZeroCovariance_one_eq_inv_and_isUnit_of_gauge`: at FBM1's level-zero objects
  `z = e^{i q A}`, `e^{i q τ₁ A}` near a real `A₀` within `θ₀` of local pure gauges, at the
  hypotheses of `exists_levelZeroCovariance_one_eq_inv_of_gauge`.

This is the invertibility input (step 5 of the route of record NV0) of the nonvanishing of the
level-zero scaled correction: the ordinary-leg block of `W_0^#` at `s″ = 1` is `Γ_0(1, B)ᵀ`
(l.10986–10992, `Ψ^f = Ψ^c + Γ_0 W`).

## References

* QED3.tex (31a47c5), FBM1 §4.1–4.3 (l.7522–7614), eq:level-zero-covariance (l.7730–7733) and
  eq:local-level-zero-families (l.7757–7771).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac

namespace AffineSignedPerm

section CovarianceUnit

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **`Γ_0(1) = F_0(A)⁻¹` is a unit** (QED3.tex 31a47c5 eq:level-zero-covariance l.7730–7733,
`Γ_0 = F_0⁻¹`, `det F_0 ≠ 0`; eq:local-level-zero-families l.7764–7767 at `s = 1`, `k = 0`): at
the hypotheses of `exists_levelZeroCovariance_one_eq_inv`, with the larger of its constants and of
those of `exists_levelZeroPolymerKernel_spec`, the symmetrized level-zero covariance at `s = 1` is
`F_0(A)⁻¹` and is invertible (`F_0(A)` is a unit by the first conclusion of the spec at `y = 0`). -/
theorem exists_levelZeroCovariance_one_eq_inv_and_isUnit (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) {c : ℝ} (hc : 0 ≤ c) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      IsTorusBlocks ℓ β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → ℓ ∣ sc → Odd (sc / ℓ) → 3 * sc + ℓ ≤ N →
      4 * ℓ < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖u (linkEquiv (x, μ)) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
          ‖(u (linkEquiv (x, μ)))⁻¹ -
            ((gaugeLinkField p (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) →
      (∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
          ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ) →
      (∀ x, ‖bondPhaseC p u x (Fin.last (n + 1))‖ ≤ c) →
      (∀ x, ‖bondPhaseC p u⁻¹ x (Fin.last (n + 1))‖ ≤ c) →
      (∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) →
      CV * δ * G₀ ≤ 1 / 2 →
      levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' 1 =
        (levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) u Γ
          (blockMeanUnits (fun v ↦ β v.1) φL) bL 0)⁻¹ ∧
      IsUnit (levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' 1) := by
  obtain ⟨G₁, hG₁, _, _, CV₁, hCV₁, CC₁, hCC₁, H₁⟩ :=
    exists_levelZeroPolymerKernel_spec γ w ρ hn hγ hγγ hρ hw0 ℓ hbL hc
  obtain ⟨G₂, hG₂, CV₂, _, CC₂, _, H₂⟩ :=
    exists_levelZeroCovariance_one_eq_inv γ w ρ hn hγ hγγ hρ hw0 ℓ hbL hc
  refine ⟨max G₁ G₂, le_max_of_le_left hG₁, max CV₁ CV₂, le_max_of_le_left hCV₁, max CC₁ CC₂,
    le_max_of_le_left hCC₁, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβT m hm sc K _ hNK hdvd hodd hN3
    hsc κ' _ _ X' Kc hX' r hr hM u φL g δ hδ hu hφL hcu hcu' hcφ hsmall ↦ ?_⟩
  have h2r : 0 ≤ (2 : ℝ) ^ (n + 3) * r ^ Kc :=
    mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg (zero_le_one.trans hr) _)
  have hM₁ : (2 : ℝ) ^ (n + 3) * r ^ Kc * CC₁ * G₁ ≤ sc :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left CC₁ CC₂) h2r) (le_max_left G₁ G₂) hG₁
      (mul_nonneg h2r (le_max_of_le_left hCC₁))).trans hM
  have hM₂ : (2 : ℝ) ^ (n + 3) * r ^ Kc * CC₂ * G₂ ≤ sc :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right CC₁ CC₂) h2r) (le_max_right G₁ G₂) hG₂
      (mul_nonneg h2r (le_max_of_le_left hCC₁))).trans hM
  have hs₁ : CV₁ * δ * G₁ ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left CV₁ CV₂) hδ) (le_max_left G₁ G₂) hG₁
      (mul_nonneg (le_max_of_le_left hCV₁) hδ)).trans hsmall
  have hs₂ : CV₂ * δ * G₂ ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right CV₁ CV₂) hδ) (le_max_right G₁ G₂) hG₂
      (mul_nonneg (le_max_of_le_left hCV₁) hδ)).trans hsmall
  have hF := (H₁ Γ hΓ hΓΓ hanti N p hp β hβT m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM₁
    u φL g δ hδ hu hφL hcu hcφ hs₁ 0).1
  have hE := H₂ Γ hΓ hΓΓ hanti N p hp β hβT m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM₂
    u φL g δ hδ hu hφL hcu hcu' hcφ hs₂
  refine ⟨hE, ?_⟩
  rw [hE]
  exact Matrix.isUnit_nonsing_inv_iff.2 hF

/-- **`Γ_0(1, A) = F_0(A)⁻¹` is a unit near local pure gauges** (QED3.tex 31a47c5
eq:level-zero-covariance l.7730–7733 and eq:local-level-zero-families l.7764–7767 at `k = 0`; the
unit form of `exists_levelZeroCovariance_one_eq_inv_of_gauge`, same hypotheses): at FBM1's
level-zero objects — the link field `z = e^{i q A}` and the phases `e^{i q τ₁ A}` of `P_L` — for a
real connection `A₀` within `θ₀` of local pure gauges `dν_k` on the `L`-blocks meeting the enlarged
cubes, under `2 |q| (n + 1) L θ₁ ≤ 1`, `C_V |q| (n + 1) L (θ₀ + 2 θ₁) G₀ ≤ 1/2` and
`2^(n+3) C_C G₀ ≤ s_c`, every `A` with `‖A - A₀‖ ≤ θ₁` has `Γ_0(1, A) = F_0(A)⁻¹` and `Γ_0(1, A)`
is a unit. The reduction to `exists_levelZeroCovariance_one_eq_inv_and_isUnit` at `c = e` is that
of `exists_levelZeroCovariance_one_eq_inv_of_gauge`. -/
theorem exists_levelZeroCovariance_one_eq_inv_and_isUnit_of_gauge (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      IsTorusBlocks L β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L ∣ sc → Odd (sc / L) → 3 * sc + L ≤ N →
      4 * L < sc → (2 : ℝ) ^ (n + 3) * CC * G₀ ≤ sc →
      ∀ (q : ℝ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ), (∀ x, p (lift x) = x) →
      (∀ x x', β x = β x' → blockIndex L (lift x) = blockIndex L (lift x')) →
      (∀ z x, blockIndex L z = blockIndex L (lift x) → β (p z) = β x) →
      ∀ (A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ)
        (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      2 * |q| * ((n + 1) * L * θ₁) ≤ 1 →
      CV * (|q| * ((n + 1) * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ), (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
      levelZeroCovariance γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
          (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' 1 =
        (levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) (expLinkC q A) Γ
          (blockMeanUnits (fun v ↦ β v.1) (expPhaseC q (nestedPhaseMap p L 1 lift) A)) bL 0)⁻¹ ∧
      IsUnit (levelZeroCovariance γ w ρ p β L (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A)
          (expPhaseC q (nestedPhaseMap p L 1 lift) A) X' 1) := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ := exists_levelZeroCovariance_one_eq_inv_and_isUnit γ w ρ
    hn hγ hγγ hρ hw0 L hbL (Real.exp_pos 1).le
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβ m hm sc K _ hNK hdvd
    hodd hN3 hsc hM q lift hlift hβctr hβk A₀ ν θ₀ θ₁ hθ₀ hA₀ hqθ hsmall κ' _ _ X' A hA ↦ ?_⟩
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  have hβctr' : ∀ x x', β x = β x' →
      blockIndex (L ^ 1) (lift x) = blockIndex (L ^ 1) (lift x') := by
    simpa only [pow_one] using hβctr
  have hβk' : ∀ z x, blockIndex (L ^ 1) z = blockIndex (L ^ 1) (lift x) → β (p z) = β x := by
    simpa only [pow_one] using hβk
  have hqθ' : 2 * |q| * ((n + 1) * (L : ℝ) ^ 1 * θ₁) ≤ 1 := by rwa [pow_one]
  have hsmall' : CV * (|q| * ((n + 1) * (L : ℝ) ^ 1 * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 := by
    rwa [pow_one]
  have hq1 : |q| * θ₁ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (n + 1) * L := one_le_mul_of_one_le_of_one_le
      (by linarith [n.cast_nonneg (α := ℝ)]) (by exact_mod_cast hL.pos)
    have : |q| * θ₁ ≤ |q| * ((n + 1) * L * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ h1) (abs_nonneg q)
    linarith
  have hIm : ∀ l, ‖q * (A l).im‖ ≤ |q| * θ₁ := fun l ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
    have h := Complex.abs_im_le_norm (A l - A₀ l)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact h.trans (hA l)
  have hD := norm_sub_le_of_expLinkC_levelZeroData p hL 1 hlift hβctr' hβk' sc q A₀ ν hA₀ hA hqθ'
  exact H Γ hΓ hΓΓ hanti N p hp β hβ m hm sc K hNK hdvd hodd hN3 hsc κ' X' (Fintype.card κ')
    (fun _ ↦ card_le_univ _) 1 le_rfl (by rwa [one_pow, mul_one]) (expLinkC q A)
    (expPhaseC q (nestedPhaseMap p L 1 lift) A) (fun k y ↦ Circle.exp (q * ν k y)) _
    (by positivity) hD.1 hD.2.1 hD.2.2.1
    (fun x ↦ (norm_bondPhaseC_inv_expLinkC_le p q A (mul_nonneg (abs_nonneg q) hθ₁) hIm x _).trans
      (Real.exp_le_exp.2 hq1)) (fun v v' _ ↦ hD.2.2.2 v v') hsmall'

end CovarianceUnit

end AffineSignedPerm
