/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProduct
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLog
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogMul

/-!
# One step of the average of a product, relative to the second factor: CMP 98 (182)–(184)

T. Bałaban, CMP 98 (1985), §F, (178)–(184), PDF p. 46 (read as an image): for gauge
transformations `v′`, `v₁` the one-step average of the product, divided on the right by the
average of `v₁`, is (184) "`ṽ′(y) = v′(y) exp[i Σ_{x ∈ B(y)} L^{-d} (1/i) log v′^{-1}(y)
(R_{0,y}v′)(x) + O(L²(α′₃ + α′₄)α′₄)]`", the average of `v′` alone up to a small factor; the steps
are the identity (182) for the relative transport of a product and the logarithm of a product
(183). This is the step of CMP 98 Proposition 9, and so of Proposition 10 (PDF p. 50), at a gauge
`u₁` that is not `1`.

* `exists_norm_exp_add_sub_exp_mul_exp_le`: the bilinear defect of the exponential,
  `‖exp (a + b) − exp a exp b‖ ≤ C ‖a‖ ‖b‖` for `‖a‖, ‖b‖ ≤ ρ`.
* `exists_norm_gaugeTransformAverage_inv_mul_mul_inv_sub_one_le`: (184) in the comparison form
  `‖avg(v′)⁻¹ avg(v′ v₁) avg(v₁)⁻¹ − 1‖ ≤ C c₃ c₄`, `c₄`, `c₃` bounds of the logarithms of the
  relative transports of `v′`, `v₁` from the centre of the block.

**Weaker than the print, said first.** One step and one block (the tower of Proposition 10 at
`u₁ ≠ 1` is not composed here); the logarithms of the relative transports are bounded by
hypothesis and `log` is asked to invert `exp` on them; `v₁` at the centre has norm at most `1`
with its inverse (unitary in the print); the background is arbitrary, its regularity (52) is not
used. The bound is bilinear, `C c₃ c₄`: it vanishes at `v′ = 1` and at `v₁ = 1`; with `c₄ ≈ L α′₄`,
`c₃ ≈ L α′₃` it is the print's `O(L² α′₃ α′₄)`, which the print's `O(L²(α′₃ + α′₄)α′₄)` contains.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

variable (A) in
/-- **The bilinear defect of the exponential**: there are `ρ > 0` and `C ≥ 0`, depending on `A`
only, with `‖exp (a + b) − exp a exp b‖ ≤ C ‖a‖ ‖b‖` for `‖a‖, ‖b‖ ≤ ρ`. Proof: `exp a exp b =
exp (a + b + E)` with `E = log (exp a exp b) − a − b`, `‖E‖ ≤ C ‖a‖ ‖b‖`
(`NormedSpace.exists_norm_localLog_exp_mul_exp_sub_le`), and `exp` is locally Lipschitz
(`NormedSpace.norm_exp_sub_exp_le`). -/
theorem exists_norm_exp_add_sub_exp_mul_exp_le :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ a b : A, ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      ‖NormedSpace.exp (a + b) - NormedSpace.exp a * NormedSpace.exp b‖ ≤ C * ‖a‖ * ‖b‖ := by
  obtain ⟨ρ, hρ, C, hC, _ρ₁, -, -, h⟩ := NormedSpace.exists_norm_localLog_exp_mul_exp_sub_le A
  refine ⟨ρ, hρ, Real.exp (2 * ρ + C * ρ * ρ) * C, by positivity, fun a b ha hb ↦ ?_⟩
  obtain ⟨-, hexp, hE⟩ := h a b ha hb
  obtain ⟨E, hEdef⟩ : ∃ E : A,
      E = localLog ℂ A (NormedSpace.exp a * NormedSpace.exp b) - a - b := ⟨_, rfl⟩
  have e : a + b + E = localLog ℂ A (NormedSpace.exp a * NormedSpace.exp b) := by
    rw [hEdef]
    abel
  have h1 : NormedSpace.exp (a + b + E) = NormedSpace.exp a * NormedSpace.exp b :=
    (congrArg NormedSpace.exp e).trans hexp
  have hEn : ‖E‖ ≤ C * ‖a‖ * ‖b‖ := by
    rw [hEdef]
    exact hE
  have hab : C * ‖a‖ * ‖b‖ ≤ C * ρ * ρ :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha hC) hb (norm_nonneg _) (by positivity)
  have hCρ : 0 ≤ C * ρ * ρ := by positivity
  have h2 : ‖a + b‖ ≤ 2 * ρ := (norm_add_le _ _).trans (by linarith)
  have hmax : max ‖a + b + E‖ ‖a + b‖ ≤ 2 * ρ + C * ρ * ρ := by
    refine max_le ((norm_add_le _ _).trans ?_) ?_
    · linarith
    · linarith
  have hdiff : ‖a + b - (a + b + E)‖ = ‖E‖ := by
    rw [show a + b - (a + b + E) = -E by abel, norm_neg]
  calc ‖NormedSpace.exp (a + b) - NormedSpace.exp a * NormedSpace.exp b‖
      = ‖NormedSpace.exp (a + b) - NormedSpace.exp (a + b + E)‖ := by rw [h1]
    _ ≤ Real.exp (max ‖a + b + E‖ ‖a + b‖) * ‖a + b - (a + b + E)‖ :=
        NormedSpace.norm_exp_sub_exp_le _ _
    _ ≤ Real.exp (2 * ρ + C * ρ * ρ) * (C * ‖a‖ * ‖b‖) := by
        rw [hdiff]
        exact mul_le_mul (Real.exp_le_exp.2 hmax) hEn (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * ρ + C * ρ * ρ) * C * ‖a‖ * ‖b‖ := by ring

variable [Fintype ι] [LinearOrder ι]

variable (A) in
/-- WEAKER THAN THE PRINT, said first: one step and one block; the logarithms of the relative
transports of `v′` and `v₁` from the centre of the block, along the chosen contours, are bounded
by `c₄` and `c₃` and inverted by `exp` (hypotheses); `v₁` at the centre has norm at most `1`
with its inverse (in the print `v₁` is `G`-valued); the background `V` is arbitrary. **CMP 98
(182)–(184) in comparison form** (PDF p. 46): there are `ρ > 0` and `C ≥ 0`, depending on `A`
only, such that for every contour choice `F`, block side `L`, background `V`, gauge
transformations `v′`, `v₁`, block `z` and `0 ≤ c₃, c₄ ≤ ρ` with these hypotheses, the one-step
average (CMP 98 (78)) of the product `v′ v₁`, divided on the right by the average of `v₁`, is the
average of `v′` up to a factor within `C c₃ c₄` of `1`. The proof is (182) (the relative transport
of `v′ v₁` is `v₁(y)⁻¹ r′ v₁(y) r₁`), (183) (`NormedSpace.exists_norm_localLog_exp_mul_exp_sub_le`
at `v₁(y)⁻¹ log r′ v₁(y)` and `log r₁`), the linearity of the contour average, and
`exists_norm_exp_add_sub_exp_mul_exp_le`. BINDERS: `ρ`, `C` before `F`, `L`, `N`, the fields, the
block and `c₃`, `c₄`. -/
theorem exists_norm_gaugeTransformAverage_inv_mul_mul_inv_sub_one_le :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F →
    ∀ {L N : ℕ} [NeZero L] (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
      (v' v₁ : (ι → ZMod (L * N)) → Aˣ) (z : ι → ZMod N) {c₃ c₄ : ℝ},
      0 ≤ c₃ → 0 ≤ c₄ → c₃ ≤ ρ → c₄ ≤ ρ →
      ‖((v₁ (torusBlockCenter L N z) : Aˣ) : A)‖ ≤ 1 →
      ‖(((v₁ (torusBlockCenter L N z))⁻¹ : Aˣ) : A)‖ ≤ 1 →
      (∀ n ∈ blockOffsets (ι := ι) L, ∀ Γ ∈ F n,
        NormedSpace.exp (localLog ℂ A
            (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A)) =
          (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A) ∧
        ‖localLog ℂ A (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A)‖ ≤
          c₄) →
      (∀ n ∈ blockOffsets (ι := ι) L, ∀ Γ ∈ F n,
        NormedSpace.exp (localLog ℂ A
            (relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : A)) =
          (relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : A) ∧
        ‖localLog ℂ A (relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : A)‖ ≤
          c₃) →
      ‖(((gaugeTransformAverage F L N V v' z)⁻¹ *
          gaugeTransformAverage F L N V (fun x ↦ v' x * v₁ x) z *
          (gaugeTransformAverage F L N V v₁ z)⁻¹ : Aˣ) : A) - 1‖ ≤ C * c₃ * c₄ := by
  obtain ⟨ρB, hρB, CB, hCB, _ρ₁, -, -, HB⟩ :=
    NormedSpace.exists_norm_localLog_exp_mul_exp_sub_le A
  obtain ⟨ρE, hρE, CE, hCE, HE⟩ := exists_norm_exp_add_sub_exp_mul_exp_le A
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min ρB 1) (min (ρE / 2) (1 / (CB + 1))) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact lt_min (lt_min hρB one_pos) (lt_min (by positivity) (by positivity))
  have hρ1 : ρ ≤ ρB := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ ρE / 2 := by rw [hρdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ 1 / (CB + 1) := by
    rw [hρdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ0, Real.exp 3 * CB + Real.exp 2 * (2 * CE), by positivity, ?_⟩
  intro F hF L N _ V v' v₁ z c₃ c₄ hc₃ hc₄ hc₃ρ hc₄ρ hM hMi h' h₁
  have hCc : CB * c₃ ≤ 1 := by
    have h := hc₃ρ.trans hρ4
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hCc4 : CB * c₄ * c₃ ≤ c₄ := by nlinarith
  obtain ⟨M, hMdef⟩ : ∃ M : Aˣ, M = v₁ (torusBlockCenter L N z) := ⟨_, rfl⟩
  rw [← hMdef] at hM hMi
  obtain ⟨P, hPdef⟩ : ∃ P : A, P = gaugeTransformAverageLog F L N V v' z := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : A, Q = gaugeTransformAverageLog F L N V v₁ z := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : A,
      S = gaugeTransformAverageLog F L N V (fun x ↦ v' x * v₁ x) z := ⟨_, rfl⟩
  have hP : ‖P‖ ≤ c₄ := by
    rw [hPdef]
    exact norm_contourAverage_le hF fun n hn Γ hΓ ↦ (h' n hn Γ hΓ).2
  have hQ : ‖Q‖ ≤ c₃ := by
    rw [hQdef]
    exact norm_contourAverage_le hF fun n hn Γ hΓ ↦ (h₁ n hn Γ hΓ).2
  -- (182): the relative transport of the product
  have hrel : ∀ Γ, relTransport (Pi.single · 1) V (fun x ↦ v' x * v₁ x)
      (torusBlockCenter L N z) Γ =
      M⁻¹ * relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ * M *
        relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ := by
    intro Γ
    rw [hMdef]
    simp only [relTransport]
    group
  -- (183): the logarithm of the relative transport of the product
  have hstep : ∀ n ∈ blockOffsets (ι := ι) L, ∀ Γ ∈ F n,
      ‖localLog ℂ A (relTransport (Pi.single · 1) V (fun x ↦ v' x * v₁ x)
          (torusBlockCenter L N z) Γ : A) -
        ((M⁻¹ : Aˣ) : A) * localLog ℂ A
          (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A) * (M : A) -
        localLog ℂ A (relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : A)‖ ≤
        CB * c₄ * c₃ := by
    intro n hn Γ hΓ
    obtain ⟨he', hn'⟩ := h' n hn Γ hΓ
    obtain ⟨he₁, hn₁⟩ := h₁ n hn Γ hΓ
    have hα : ‖((M⁻¹ : Aˣ) : A) * localLog ℂ A
        (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A) * (M : A)‖ ≤ c₄ := by
      refine norm_mul₃_le.trans ?_
      calc ‖((M⁻¹ : Aˣ) : A)‖ * ‖localLog ℂ A
            (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A)‖ * ‖(M : A)‖
          ≤ 1 * c₄ * 1 := by gcongr
        _ = c₄ := by ring
    have hrelA : (relTransport (Pi.single · 1) V (fun x ↦ v' x * v₁ x)
        (torusBlockCenter L N z) Γ : A) =
        NormedSpace.exp (((M⁻¹ : Aˣ) : A) * localLog ℂ A
          (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A) * (M : A)) *
        NormedSpace.exp (localLog ℂ A
          (relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : A)) := by
      calc (relTransport (Pi.single · 1) V (fun x ↦ v' x * v₁ x)
            (torusBlockCenter L N z) Γ : A)
          = ((M⁻¹ : Aˣ) : A) *
              (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A) * (M : A) *
              (relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : A) := by
            rw [hrel Γ]
            simp only [Units.val_mul]
        _ = ((M⁻¹ : Aˣ) : A) * NormedSpace.exp (localLog ℂ A
              (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A)) * (M : A) *
            NormedSpace.exp (localLog ℂ A
              (relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : A)) := by
            rw [he', he₁]
        _ = NormedSpace.exp (((M⁻¹ : Aˣ) : A) * localLog ℂ A
              (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A) * (M : A)) *
            NormedSpace.exp (localLog ℂ A
              (relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : A)) := by
            let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
            rw [NormedSpace.exp_units_conj']
    have h3 : ‖localLog ℂ A (relTransport (Pi.single · 1) V (fun x ↦ v' x * v₁ x)
          (torusBlockCenter L N z) Γ : A) -
        ((M⁻¹ : Aˣ) : A) * localLog ℂ A
          (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A) * (M : A) -
        localLog ℂ A (relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : A)‖ ≤
        CB * ‖((M⁻¹ : Aˣ) : A) * localLog ℂ A
          (relTransport (Pi.single · 1) V v' (torusBlockCenter L N z) Γ : A) * (M : A)‖ *
          ‖localLog ℂ A (relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : A)‖ := by
      rw [hrelA]
      exact (HB _ _ (hα.trans (hc₄ρ.trans hρ1)) (hn₁.trans (hc₃ρ.trans hρ1))).2.2
    exact h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left hα hCB) hn₁ (norm_nonneg _)
      (by positivity))
  -- the contour average: `S = M⁻¹ P M + Q + Ē` with `‖Ē‖ ≤ CB c₄ c₃`
  obtain ⟨E, hEdef⟩ : ∃ E : A, E = S - ((M⁻¹ : Aˣ) : A) * P * (M : A) - Q := ⟨_, rfl⟩
  have hE : ‖E‖ ≤ CB * c₄ * c₃ := by
    rw [hEdef, hSdef, hPdef, hQdef]
    simp only [gaugeTransformAverageLog]
    rw [mul_contourAverage_mul, ← contourAverage_sub, ← contourAverage_sub]
    exact norm_contourAverage_le hF fun n hn Γ hΓ ↦ hstep n hn Γ hΓ
  obtain ⟨α₀, hα₀def⟩ : ∃ α₀ : A, α₀ = ((M⁻¹ : Aˣ) : A) * P * (M : A) + E := ⟨_, rfl⟩
  have hS : α₀ + Q = S := by
    rw [hα₀def, hEdef]
    abel
  have hMPM : ‖((M⁻¹ : Aˣ) : A) * P * (M : A)‖ ≤ c₄ := by
    refine norm_mul₃_le.trans ?_
    calc ‖((M⁻¹ : Aˣ) : A)‖ * ‖P‖ * ‖(M : A)‖ ≤ 1 * c₄ * 1 := by gcongr
      _ = c₄ := by ring
  have hα₀ : ‖α₀‖ ≤ 2 * c₄ := by
    rw [hα₀def]
    refine (norm_add_le _ _).trans ?_
    linarith
  obtain ⟨D, hDdef⟩ : ∃ D : A,
      D = NormedSpace.exp S - NormedSpace.exp α₀ * NormedSpace.exp Q := ⟨_, rfl⟩
  have hD : ‖D‖ ≤ CE * (2 * c₄) * c₃ := by
    rw [hDdef, ← hS]
    refine (HE α₀ Q (hα₀.trans (by linarith)) (hQ.trans (by linarith))).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hα₀ hCE) hQ (norm_nonneg _) (by positivity)
  obtain ⟨E', hE'def⟩ : ∃ E' : A, E' = (M : A) * E * ((M⁻¹ : Aˣ) : A) := ⟨_, rfl⟩
  have hE' : ‖E'‖ ≤ CB * c₄ * c₃ := by
    rw [hE'def]
    refine norm_mul₃_le.trans ?_
    calc ‖(M : A)‖ * ‖E‖ * ‖((M⁻¹ : Aˣ) : A)‖ ≤ 1 * (CB * c₄ * c₃) * 1 := by gcongr
      _ = CB * c₄ * c₃ := by ring
  have hconj : (M : A) * α₀ * ((M⁻¹ : Aˣ) : A) = P + E' := by
    rw [hα₀def, hE'def]
    simp only [mul_add, add_mul, ← mul_assoc, Units.mul_inv, one_mul,
      Units.mul_inv_cancel_right]
  have h2 : (M : A) * NormedSpace.exp α₀ * ((M⁻¹ : Aˣ) : A) = NormedSpace.exp (P + E') := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    exact (NormedSpace.exp_units_conj M α₀).symm.trans (congrArg NormedSpace.exp hconj)
  have hQQ : NormedSpace.exp Q * NormedSpace.exp (-Q) = 1 := by
    simpa using exp_neg_mul_exp_cstar (-Q)
  have h1 : NormedSpace.exp S * NormedSpace.exp (-Q) =
      NormedSpace.exp α₀ + D * NormedSpace.exp (-Q) := by
    rw [hDdef, sub_mul, mul_assoc (NormedSpace.exp α₀), hQQ, mul_one]
    abel
  have hdecomp : (M : A) * NormedSpace.exp S * NormedSpace.exp (-Q) * ((M⁻¹ : Aˣ) : A) =
      NormedSpace.exp (P + E') + (M : A) * D * NormedSpace.exp (-Q) * ((M⁻¹ : Aˣ) : A) := by
    calc (M : A) * NormedSpace.exp S * NormedSpace.exp (-Q) * ((M⁻¹ : Aˣ) : A)
        = (M : A) * (NormedSpace.exp S * NormedSpace.exp (-Q)) * ((M⁻¹ : Aˣ) : A) := by
          rw [mul_assoc (M : A) (NormedSpace.exp S)]
      _ = (M : A) * NormedSpace.exp α₀ * ((M⁻¹ : Aˣ) : A) +
          (M : A) * D * NormedSpace.exp (-Q) * ((M⁻¹ : Aˣ) : A) := by
          rw [h1]
          noncomm_ring
      _ = NormedSpace.exp (P + E') + (M : A) * D * NormedSpace.exp (-Q) * ((M⁻¹ : Aˣ) : A) := by
          rw [h2]
  -- the product of the averages
  have hX : (gaugeTransformAverage F L N V v' z)⁻¹ *
      gaugeTransformAverage F L N V (fun x ↦ v' x * v₁ x) z *
      (gaugeTransformAverage F L N V v₁ z)⁻¹ =
      (expUnit P)⁻¹ * (M * expUnit S * (expUnit Q)⁻¹ * M⁻¹) := by
    rw [hPdef, hQdef, hSdef, hMdef]
    simp only [gaugeTransformAverage]
    group
  have hXA : (((gaugeTransformAverage F L N V v' z)⁻¹ *
      gaugeTransformAverage F L N V (fun x ↦ v' x * v₁ x) z *
      (gaugeTransformAverage F L N V v₁ z)⁻¹ : Aˣ) : A) =
      NormedSpace.exp (-P) *
        ((M : A) * NormedSpace.exp S * NormedSpace.exp (-Q) * ((M⁻¹ : Aˣ) : A)) := by
    rw [hX]
    simp only [Units.val_mul, coe_expUnit, coe_expUnit_inv]
  -- the estimate
  have hexpP : ‖NormedSpace.exp (-P)‖ ≤ Real.exp c₄ := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have h := norm_exp_le_exp_norm norm_one_le_one (-P)
    rw [norm_neg] at h
    exact h.trans (Real.exp_le_exp.2 hP)
  have hexpQ : ‖NormedSpace.exp (-Q)‖ ≤ Real.exp c₃ := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have h := norm_exp_le_exp_norm norm_one_le_one (-Q)
    rw [norm_neg] at h
    exact h.trans (Real.exp_le_exp.2 hQ)
  have hN : ‖(M : A) * D * NormedSpace.exp (-Q) * ((M⁻¹ : Aˣ) : A)‖ ≤
      ‖(M : A)‖ * ‖D‖ * ‖NormedSpace.exp (-Q)‖ * ‖((M⁻¹ : Aˣ) : A)‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right norm_mul₃_le (norm_nonneg _))
  have h23 : 2 * ‖P‖ + ‖E'‖ ≤ 3 := by linarith
  have hc34 : c₄ + c₃ ≤ 2 := by linarith
  have hfirst : ‖NormedSpace.exp (-P) * NormedSpace.exp (P + E') - 1‖ ≤
      Real.exp 3 * (CB * c₄ * c₃) :=
    (norm_exp_neg_mul_exp_add_sub_one_le P E').trans
      (mul_le_mul (Real.exp_le_exp.2 h23) hE' (norm_nonneg _) (Real.exp_pos _).le)
  have hsecond : ‖NormedSpace.exp (-P) *
      ((M : A) * D * NormedSpace.exp (-Q) * ((M⁻¹ : Aˣ) : A))‖ ≤
      Real.exp 2 * (2 * CE * c₃ * c₄) := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖NormedSpace.exp (-P)‖ * ‖(M : A) * D * NormedSpace.exp (-Q) * ((M⁻¹ : Aˣ) : A)‖
        ≤ Real.exp c₄ * (1 * (CE * (2 * c₄) * c₃) * Real.exp c₃ * 1) := by
          refine mul_le_mul hexpP (hN.trans ?_) (norm_nonneg _) (Real.exp_pos _).le
          gcongr
      _ = (Real.exp c₄ * Real.exp c₃) * (2 * CE * c₃ * c₄) := by ring
      _ ≤ Real.exp 2 * (2 * CE * c₃ * c₄) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 hc34
  rw [hXA, hdecomp, mul_add, add_sub_right_comm]
  calc ‖NormedSpace.exp (-P) * NormedSpace.exp (P + E') - 1 +
        NormedSpace.exp (-P) * ((M : A) * D * NormedSpace.exp (-Q) * ((M⁻¹ : Aˣ) : A))‖
      ≤ Real.exp 3 * (CB * c₄ * c₃) + Real.exp 2 * (2 * CE * c₃ * c₄) :=
        (norm_add_le _ _).trans (add_le_add hfirst hsecond)
    _ = (Real.exp 3 * CB + Real.exp 2 * (2 * CE)) * c₃ * c₄ := by ring

end LatticeGauge
