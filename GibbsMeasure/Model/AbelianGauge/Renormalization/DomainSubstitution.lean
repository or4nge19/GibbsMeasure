/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LocalSubstitution
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TotalConnectionBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ContourDomain

/-!
# The local substitution on the connection domain

NLM1 §3.4 (eq:rg-step-substitution-bound): for `B = 𝒜 + 𝒞` with `(𝒜, 𝒞) ∈ R̃_k × 𝔛_k`, the bounds
on the imaginary part and the curvature (eq:rg-total-imaginary-curvature-bounds) verify the
hypotheses of the reconstruction row bound, so `sub_{Y,B}` costs no norm.

* `domainCharge_le` (eq:rg-total-imaginary-curvature-bounds at the thresholds of `R̃_k`, `𝔛_k`):
  `𝔦 = e (e^{-3/4+ε} + e^{-1+2ε}) = e^{1/4+ε} + e^{2ε} ≤ 1` and
  `q_d = e (4 e^{-3/4+2ε} + 2 e^{-1+3ε}) = 4 e^{1/4+2ε} + 2 e^{3ε} ≤ 1`, from `e^ε ≤ 1/4`
  (which implies the third charge condition of eq:rg-domain-charge-conditions).
* `weightedCoeffNorm_reconstructionSubstitution_le_of_mem_connectionDomain`: `sub_{Y,B}` at the
  cubical field of `𝒜 + 𝒞` costs no norm in the weights `(C_T e^{-1/4}; e^{-1/4}/2, e^{-1/4+ε}/2)`
  (`weightedCoeffNorm_reconstructionSubstitution_le` with `norm_mul_im_cubical_le`,
  `norm_mul_coboundary_le`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §2.3 (eq:rg-domain-charge-conditions,
  eq:rg-total-imaginary-curvature-bounds) and §3.4 (eq:rg-step-substitution-bound).
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian ExteriorAlgebra

namespace AbelianGauge.Extraction

variable {M : ℕ}

/-- **NLM1 eq:rg-total-imaginary-curvature-bounds at the domain thresholds**: for `0 < e ≤ 1`
and `e^ε ≤ 1/4`, `e (e^{-3/4+ε} + e^{-1+2ε}) ≤ 1` and
`e (4 e^{-3/4+2ε} + 2 e^{-1+3ε}) ≤ 1`. -/
theorem domainCharge_le {e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1) (he4 : e ^ ε ≤ 1 / 4) :
    e * (connectionThreshold e ε 1 + e ^ (-1 + 2 * ε)) ≤ 1 ∧
      e * (4 * connectionThreshold e ε 2 + 2 * e ^ (-1 + 3 * ε)) ≤ 1 := by
  have hq : e ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one he.le he1 (by norm_num)
  have ha0 : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he _).le
  have hrp : ∀ x : ℝ, e * e ^ x = e ^ (1 + x) := fun x ↦ by
    rw [Real.rpow_add he, Real.rpow_one]
  have hsq : e ^ (2 * ε) = (e ^ ε) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
    push_cast
    ring_nf
  have hcu : e ^ (3 * ε) = (e ^ ε) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
    push_cast
    ring_nf
  have h1 : e ^ (1 + (-3 / 4 + ((1 : ℕ) : ℝ) * ε)) = e ^ (1 / 4 : ℝ) * e ^ ε := by
    rw [← Real.rpow_add he]
    congr 1
    push_cast
    ring
  have h2 : e ^ (1 + (-3 / 4 + ((2 : ℕ) : ℝ) * ε)) = e ^ (1 / 4 : ℝ) * (e ^ ε) ^ 2 := by
    rw [← hsq, ← Real.rpow_add he]
    congr 1
    push_cast
    ring
  have h3 : e ^ (1 + (-1 + 2 * ε)) = (e ^ ε) ^ 2 := by
    rw [← hsq]
    congr 1
    ring
  have h4 : e ^ (1 + (-1 + 3 * ε)) = (e ^ ε) ^ 3 := by
    rw [← hcu]
    congr 1
    ring
  have hs : (e ^ ε) ^ 2 ≤ 1 / 16 := by nlinarith
  have hc : (e ^ ε) ^ 3 ≤ 1 / 64 := by nlinarith [mul_le_mul hs he4 ha0 (by norm_num)]
  unfold connectionThreshold
  refine ⟨?_, ?_⟩
  · rw [mul_add, hrp, hrp, h1, h3]
    nlinarith [mul_le_mul hq he4 ha0 zero_le_one]
  · rw [mul_add, mul_left_comm e 4, mul_left_comm e 2, hrp, hrp, h2, h4]
    nlinarith [mul_le_mul hq hs (sq_nonneg _) zero_le_one]

section Reconstruction

open EuclideanSpace AffineSignedPerm

variable {L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  {p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * N'))}
  {γ : Fin (2 + 1) → Matrix s s ℂ} {w : Fin (2 + 2) → ℝ} {ρ : ℝ}

/-- **NLM1 eq:rg-step-substitution-bound on `R̃_k + 𝔛_k`**: for `(𝒜, 𝒞) ∈ R̃_k × 𝔛_k` at scale
`L^k` (thresholds `e^{-3/4+iε}`, `e^{-1+2ε}`, `e^{-1+3ε}`, balls of radius `R ≥ 1`), the charge
`|q| = e` with `e^ε ≤ 1/4`, and the data of `weightedCoeffNorm_reconstructionSubstitution_le`,
`sub_{Y,B}` at the cubical field of `B = 𝒜 + 𝒞` costs no norm in the weights of the first
localization. -/
theorem weightedCoeffNorm_reconstructionSubstitution_le_of_mem_connectionDomain {sc : ℕ}
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))] (C C' : Matrix s s ℂ)
    (hC' : ∀ α, ∑ β, ‖C' α β‖ ≤ 1) (hC : ∀ α, ∑ β, ‖C α β‖ ≤ 1)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s ≤ 4)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ : |ρ| ≤ 1) {R θ e ε : ℝ} (hM : 0 < M) (hR : 1 ≤ R)
    (he : 0 < e)
    (he1 : e ≤ 1) (hε : 0 ≤ ε) (he4 : e ^ ε ≤ 1 / 4)
    {ζ : (LatticeLink (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) → ℂ) ×
      (LatticeLink (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) → ℂ)}
    (hζ : ζ ∈ connectionDomain (L ^ k) N' M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε))) {q : ℝ} (hq : |q| = e)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] {b μ h b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hh : |h| ≤ 1)
    (F : ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2 → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2))
        (legWeight (reconstructionRowConstant L b₀ * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2)
          (e ^ (-1 / 4 + ε) / 2))
        (reconstructionSubstitution p γ w ρ C C' Y b μ h q
          (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) F) ≤
      weightedCoeffNorm
        (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2))
        (legWeight (reconstructionRowConstant L b₀ * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2)
          (e ^ (-1 / 4 + ε) / 2)) F := by
  have hA : ∀ y μ, (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (CubicalCell.linkEquiv (y, μ)) = ζ.1 ⟨y, μ⟩ + ζ.2 ⟨y, μ⟩ := fun y μ ↦ by
    have hl : CubicalCell.linkEquiv (y, μ) =
        LatticeLink.equivCubicalCell (⟨y, μ⟩ : LatticeLink (Fin (2 + 1) → ZMod (L ^ k * N'))
          (Fin (2 + 1))) :=
      (LatticeLink.equivCubicalCell_apply (⟨y, μ⟩ : LatticeLink _ (Fin (2 + 1)))).symm
    simp only [hl, Equiv.symm_apply_apply, Pi.add_apply]
  obtain ⟨h𝔦e, hqde⟩ := domainCharge_le he he1 he4
  have h𝔦 : |q| * (connectionThreshold e ε 1 + e ^ (-1 + 2 * ε)) ≤ 1 := by rw [hq]; exact h𝔦e
  have hqd : |q| * (4 * connectionThreshold e ε 2 + 2 * e ^ (-1 + 3 * ε)) ≤ 1 := by
    rw [hq]; exact hqde
  have hn : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (L ^ k)
  have hIm : ∀ l, ‖q * ((fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) l).im‖ ≤
      |q| * (connectionThreshold e ε 1 + e ^ (-1 + 2 * ε)) / (L : ℝ) ^ k := fun l ↦ by
    simpa only [Nat.cast_pow] using norm_mul_im_cubical_le hζ q
      (A := fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) hA l
  have hd : ∀ P : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1
          (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) P‖ ≤
        |q| * (4 * connectionThreshold e ε 2 + 2 * e ^ (-1 + 3 * ε)) / (L : ℝ) ^ (2 * k) :=
    fun P ↦ by
      have h := norm_mul_coboundary_le hM hR hζ q
        (A := fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) hA P
      rwa [Nat.cast_pow, ← pow_mul', ← funext hp] at h
  have h𝔦0 : 0 ≤ |q| * (connectionThreshold e ε 1 + e ^ (-1 + 2 * ε)) := by
    have h := (norm_nonneg _).trans (norm_mul_im_le_of_mem_connectionDomain hζ q ⟨0, 0⟩)
    rwa [le_div_iff₀ hn, zero_mul] at h
  have hqd0 : 0 ≤ |q| * (4 * connectionThreshold e ε 2 + 2 * e ^ (-1 + 3 * ε)) := by
    have h := (norm_nonneg _).trans (norm_mul_curl_le_of_mem_connectionDomain hM hR hζ q 0 0 0)
    rwa [le_div_iff₀ (by positivity), zero_mul] at h
  exact weightedCoeffNorm_reconstructionSubstitution_le C C' hC' hC hp hL hL1 hN' hw hγ hγγ hs hw3
    hρ h𝔦0 h𝔦 hqd0 hqd hIm hd Y hb₀ hb hμ0 hμ1 hh he he1 hε F

end Reconstruction

end AbelianGauge.Extraction
