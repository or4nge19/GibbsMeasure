/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellLogDisc
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistBridge

/-!
# The one-cell free logarithm at a real twisted base

QED3.tex 31a47c5 eq:interacting-free-coarse-log (l.18168–18172) at a real twist `θ`:
`g_D^θ(t) = tr log(1 + D_*(c_θ)⁻¹ [D_*(c_θ + t ĉ_c) - D_*(c_θ)])`, the term of the one-cell error
`w_c(t) = g_D^θ(t) - g_D^0(t) + …` (l.18397–18400). On the fine torus `(ℤ/T)³` the base is the twist
of holonomy `θ_μ` around each cycle, `θ/(q T)` on every link (l.14732–14734), plus the seam
`A_χ(α_s)` of the boundary character (l.6428–6431). It is the seam of the shifted real character
`α_s + θ/q` plus a gradient, the coarse operator is conjugated by the gauge (l.10788–10792), so the
trace-log series at the twisted base is the series at the seam of the shifted character, and the
disc statement at the seam applies with its own constants.

* `Matrix.trace_pow_conj_inv_mul_sub`: a similarity preserves the trace powers of the insertion.
* `AbelianGauge.gradient_dirPotential`: the gradient of the potential `∑_μ b_μ x_μ / T`.
* `AbelianGauge.chamberSeamField_add_eq_twist_add_sub_gradient`: the seam of `α_s + θ/q` is the
  twist plus the seam of `α_s` minus a gradient.
* `AbelianGauge.exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_twist`: `ℓ₀` at the twisted base
  is analytic on the printed disc.

## References

* QED3.tex 31a47c5: l.6428–6431, l.10788–10792, l.14732–14734, l.17923, l.18168–18200,
  l.18353–18400.
-/

@[expose] public section

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A similarity preserves the trace powers of the insertion** (the matrix step of the gauge
covariance of `g_D`, QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18169–18172): for
`U U' = 1`, `tr(((U E₀ U')⁻¹ (U E₁ U' - U E₀ U'))^i) = tr((E₀⁻¹ (E₁ - E₀))^i)` for every `i`. -/
theorem trace_pow_conj_inv_mul_sub {U U' : Matrix n n ℂ} (hU : U * U' = 1)
    (E₀ E₁ : Matrix n n ℂ) (i : ℕ) :
    (((U * E₀ * U')⁻¹ * (U * E₁ * U' - U * E₀ * U')) ^ i).trace =
      ((E₀⁻¹ * (E₁ - E₀)) ^ i).trace := by
  have hU' : U' * U = 1 := by
    rw [← inv_eq_right_inv hU]
    exact nonsing_inv_mul (A := U) (isUnit_det_of_right_inverse hU)
  have hinv : (U * E₀ * U')⁻¹ = U * E₀⁻¹ * U' := by
    rw [mul_inv_rev, mul_inv_rev, inv_eq_left_inv hU, inv_eq_right_inv hU]
    simp only [Matrix.mul_assoc]
  have hX : (U * E₀ * U')⁻¹ * (U * E₁ * U' - U * E₀ * U') = U * (E₀⁻¹ * (E₁ - E₀)) * U' := by
    rw [hinv, ← Matrix.sub_mul, ← Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hU', Matrix.one_mul]
  have hpow : ∀ (Z : Matrix n n ℂ) (j : ℕ), (U * Z * U') ^ j = U * Z ^ j * U' := by
    intro Z j
    induction j with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU]
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U' U, hU', Matrix.one_mul]
  rw [hX, hpow, trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]

end Matrix

namespace AbelianGauge

section Gauge

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction

/-- **The gradient of a linear potential on the torus** (the gauge that moves a twist into the seam,
QED3.tex 31a47c5 l.6428–6431): on `(ℤ/T)³` the potential `ω(x) = ∑_μ b_μ x_μ.val / T` has the
gradient `b_ν / T` on every link of direction `ν` except the links `-1 → 0`, where it is
`b_ν / T - b_ν`. -/
theorem gradient_dirPotential {T : ℕ} [NeZero T] (b : Fin 3 → ℝ) (x : Fin 3 → ZMod T)
    (ν : Fin 3) :
    gradient (Pi.single · 1) (fun y : Fin 3 → ZMod T ↦ ∑ μ, b μ * ((y μ).val : ℝ) / T) ⟨x, ν⟩ =
      b ν / T - if x ν = -1 then b ν else 0 := by
  rw [gradient_apply, LatticeLink.target]
  dsimp only
  have hs : ∑ μ, b μ * (((x + Pi.single ν 1 : Fin 3 → ZMod T) μ).val : ℝ) / T -
      ∑ μ, b μ * ((x μ).val : ℝ) / T = b ν * (((x ν + 1).val : ℝ) - (x ν).val) / T := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ν]
    · simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    · intro μ _ hμ
      simp [hμ]
    · simp
  rw [hs]
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne T)
  have hv := ZMod.val_add_one_add_ite (x ν)
  by_cases h : x ν = -1
  · rw [ite_eq_left h] at hv
    rw [ite_eq_left h]
    have hv' : ((x ν + 1).val : ℝ) - (x ν).val = 1 - T := by
      have : ((x ν + 1).val : ℝ) + T = (x ν).val + 1 := by exact_mod_cast hv
      linarith
    rw [hv', mul_sub, mul_one, sub_div, mul_div_assoc, div_self hT, mul_one]
  · rw [ite_eq_right h] at hv
    rw [ite_eq_right h]
    have hv' : ((x ν + 1).val : ℝ) - (x ν).val = 1 := by
      have : ((x ν + 1).val : ℝ) + 0 = (x ν).val + 1 := by exact_mod_cast hv
      linarith
    rw [hv', mul_one, sub_zero]

/-- **The seam of a shifted character is the twist plus the seam minus a gradient** (QED3.tex
31a47c5 l.6428–6431 with l.14732–14734): on `(ℤ/T)³`, for every charge `q`, twist `θ` and real
character `α_s`, `A_χ(α_s + θ/q) = θ/(q T) + A_χ(α_s) - ∇ω` with `ω(x) = ∑_μ (θ_μ/q) x_μ.val / T`
(`gradient_dirPotential`; the shifted character is `θ_ν/q` added in direction `ν`). -/
theorem chamberSeamField_add_eq_twist_add_sub_gradient {T : ℕ} [NeZero T] (q : ℝ)
    (θ : Fin 3 → ℝ) (αs : Set.powersetCard (Fin 3) 1 → ℝ) :
    chamberSeamField T
        (αs + fun I : Set.powersetCard (Fin 3) 1 ↦ ∑ μ ∈ (I : Finset (Fin 3)), θ μ / q) =
      ((fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l.dir / (q * T) : ℝ) : ℂ)) +
        chamberSeamField T αs) - fun l ↦ (gradient (Pi.single · 1)
          (fun y : Fin 3 → ZMod T ↦ ∑ μ, θ μ / q * ((y μ).val : ℝ) / T) l : ℂ) := by
  funext l
  obtain ⟨x, ν⟩ := l
  have hr : CubicalCochain.seam (n := fun _ ↦ T)
      (αs + fun I : Set.powersetCard (Fin 3) 1 ↦ ∑ μ ∈ (I : Finset (Fin 3)), θ μ / q)
        (LatticeLink.equivCubicalCell ⟨x, ν⟩) =
      θ ν / (q * T) +
        CubicalCochain.seam (n := fun _ ↦ T) αs (LatticeLink.equivCubicalCell ⟨x, ν⟩) -
        gradient (Pi.single · 1) (fun y : Fin 3 → ZMod T ↦ ∑ μ, θ μ / q * ((y μ).val : ℝ) / T)
          ⟨x, ν⟩ := by
    rw [map_add, Pi.add_apply, seam_equivCubicalCell_mk, seam_equivCubicalCell_mk,
      gradient_dirPotential (fun μ ↦ θ μ / q) x ν]
    simp only [Set.powersetCard.val_ofCard, Finset.sum_singleton]
    split_ifs <;> ring
  simp only [chamberSeamField, Pi.add_apply, Pi.sub_apply]
  rw [hr, Complex.ofReal_sub, Complex.ofReal_add]

end Gauge

section Twist

open Finset Set SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff Matrix.Norms.L2Operator
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **`ℓ₀` at a real twisted base is analytic on the printed disc** (QED3.tex 31a47c5
eq:interacting-free-coarse-log l.18168–18172 at a real twist `θ`, in the free logarithm of
prop:interacting-one-cell l.18195–18200). WEAKER than the print, said first: the frame of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam` (the reduction's frame, `|q| ≤ e_*`,
`𝒮` and `M₀` existential, l.18190 a hypothesis); the twist is REAL (the print also needs `g_D^θ`
on the complex strip `|Im θ_μ| ≤ τ_s`, l.18353–18368, not stated here); the bound `|g_D^θ| ≤ B_1`
and the twist suppression l.18392 are not stated. UNITS: the base on the fine torus `(ℤ/T)³`,
`T = L^k ℓ`, is `R = θ/(q T) + A_χ(α_s)`, the twist of holonomy `θ_μ` around each cycle (the print's
`c_θ`, l.14732–14734) plus the seam of the boundary character (l.6428–6431), with the coarse charge
`q`. ROUTE: `R` is the seam of the shifted real character `α_s + θ/q` plus a gradient
(`chamberSeamField_add_eq_twist_add_sub_gradient`); the gauge conjugates the coarse operator at
`R + t ĉ` and at the shifted seam plus `t ĉ` by one diagonal matrix
(`coarseOperatorC_chamber_sub_gradient`, l.10788–10792), so the trace-log series agree term by term
(`Matrix.trace_pow_conj_inv_mul_sub`), and the disc statement at the seam applies at the shifted
character. The constants `a'`, `ē₀`, `𝒮`, `M₀` and the radius are the seam statement's, the same for
every `θ`. GENERALISATION: every real `θ`, every charge `q` with `|q| ≤ e_*`. BINDER ORDER: that of
the seam statement, with `θ` and `R` (and its defining equation) after `|q| ≤ e_*`. -/
theorem exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_twist {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ mbar : ℝ, 0 < mbar → ∀ (ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 < ej j ∧ ej j ≤ ē₀ ∧ ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e es : ℝ, 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h → η * ((L ^ k : ℕ) : ℝ) ≤ h →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ,
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      1 ≤ k → M₀ ≤ ((L ^ m : ℕ) : ℝ) → 2 ≤ chamberFlowSide L m T K k →
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (q : ℝ) (αs : Set.powersetCard (Fin 3) 1 → ℝ), |q| ≤ es →
      ∀ (θ : Fin 3 → ℝ) (R : LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℂ),
      R = (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            (Fin 3) ↦ ((θ l.dir / (q * ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) :
              ℝ)) : ℝ) : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      AnalyticOnNhd ℂ (fun t : ℂ ↦ (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
            (depthMass L mbar K) (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ))) +
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q
              (R))
            (chamberSitePhase L k q
              (R)))⁻¹ *
            ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
                R))
              (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
                R))) -
              (coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                  (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q
                  (R))
                (chamberSitePhase L k q
                  (R))))) ^
              i).trace / i)
        (Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) := by
  obtain ⟨a', ha', ē₀, hē₀, 𝒮, h𝒮, M₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam hρ hρ1 L hL hL5 hε hε1 hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, 𝒮, h𝒮, M₀, fun m T K k hLM hoddM h4 hthr hlev mbar hm ej αχ hdata β z
    η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hadm h e es he hes0 hes1 hesh hah hej ĉ hĉ hk hM₀
    hK' μ μm hμm0 hμm hμ1 q αs hq θ R hR hcond ↦ ?_⟩
  have hmesh : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have hseam := chamberSeamField_add_eq_twist_add_sub_gradient
    (T := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) q θ αs
  rw [← hR] at hseam
  have hU : ∀ pot : (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) → ℝ,
      Matrix.diagonal (fun a : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) ×
          (Fin 2 ⊕ Fin 2) ↦
            (chamberUnitGaugePhase L k (L ^ m * chamberFlowSide L m T K k) q pot a.1 : ℂ)) *
        Matrix.diagonal (fun a : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) ×
          (Fin 2 ⊕ Fin 2) ↦ (((chamberUnitGaugePhase L k (L ^ m * chamberFlowSide L m T K k) q pot
            a.1)⁻¹ : ℂˣ) : ℂ)) = 1 := fun pot ↦ by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    simp
  have key : ∀ t : ℂ,
      ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q
              (R))
            (chamberSitePhase L k q
              (R)))⁻¹ *
            ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
                R))
              (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
                R))) -
              (coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                  (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q
                  (R))
                (chamberSitePhase L k q
                  (R))))) ^
              i).trace / i =
      ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q
              (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                (αs + fun I : Set.powersetCard (Fin 3) 1 ↦
                  ∑ ν ∈ (I : Finset (Fin 3)), θ ν / q)))
            (chamberSitePhase L k q
              (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                (αs + fun I : Set.powersetCard (Fin 3) 1 ↦
                  ∑ ν ∈ (I : Finset (Fin 3)), θ ν / q))))⁻¹ *
            ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                (αs + fun I : Set.powersetCard (Fin 3) 1 ↦
                  ∑ ν ∈ (I : Finset (Fin 3)), θ ν / q)))
              (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                (αs + fun I : Set.powersetCard (Fin 3) 1 ↦
                  ∑ ν ∈ (I : Finset (Fin 3)), θ ν / q)))) -
              (coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                  (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q
                  (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                (αs + fun I : Set.powersetCard (Fin 3) 1 ↦
                  ∑ ν ∈ (I : Finset (Fin 3)), θ ν / q)))
                (chamberSitePhase L k q
                  (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                (αs + fun I : Set.powersetCard (Fin 3) 1 ↦
                  ∑ ν ∈ (I : Finset (Fin 3)), θ ν / q)))))) ^
              i).trace / i := fun t ↦ by
    symm
    rw [hseam, ← add_sub_assoc, coarseOperatorC_chamber_sub_gradient L k
      (L ^ m * chamberFlowSide L m T K k) rfl ρ ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ q
      hmesh, coarseOperatorC_chamber_sub_gradient L k (L ^ m * chamberFlowSide L m T K k) rfl ρ
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ q hmesh]
    exact tsum_congr fun i ↦ by rw [Matrix.trace_pow_conj_inv_mul_sub (hU _)]
  simp only [key]
  exact H m T K k hLM hoddM h4 hthr hlev mbar hm ej αχ hdata β z η r B hη hη1 hr hB hβ hβz hB₁
    hB₂ p v c hp hadm h e es he hes0 hes1 hesh hah hej ĉ hĉ hk hM₀ hK' μ μm hμm0 hμm hμ1 q
    (αs + fun I : Set.powersetCard (Fin 3) 1 ↦ ∑ ν ∈ (I : Finset (Fin 3)), θ ν / q) hq hcond

end Twist

end AbelianGauge
