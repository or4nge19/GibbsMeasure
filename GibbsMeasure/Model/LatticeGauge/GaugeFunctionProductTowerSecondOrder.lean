/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductTower

/-!
# CMP 98 Proposition 10 in the print's form: level bounds proportional to the gauge

T. Bałaban, CMP 98 (1985), §F, Proposition 9 ((199)–(200), p. 49 of the print), the induction
(203)–(206) (p. 49) and Proposition 10 (p. 50), read as images. The first average
`ũ′ = (R₀u′u₁)‾ ((R₀u₁)‾)⁻¹` of CMP 98 (178) has gauge gradient
`L α₄′ + C₄′ L² (α₀ α₄ + α₃′ α₄′ + α₄′²)` and values within `α₄ + C₅′ L α₄′` of `1`
(Proposition 9); on every level `j` of the tower the gradient is below
`α₄ L^j η + C₄ β (L^j η)²`, `β = α₀ α₄ + α₃ α₄ + α₄²`, and the values within
`α₄ + 2 C₅′ α₄ Σ L^l η` of `1` ((203)–(204)). Every second-order term carries the size `α₄`.

* `gaugeTowerStep_secondOrder_arith`: the arithmetic of the step.
* `gaugeTowerStep_mul_secondOrder_of_le`: the step at given constants.
* `exists_gaugeTowerStep_mul_secondOrder`: (199)–(200) at `u₁ ≠ 1`. The proof is that of
  `exists_gaugeTowerStep_mul` with its step at `v₁ = 1` taken at the gauge's own constants: the
  composite `gaugeTowerStep_le` at `(a₀, s₀, b₀) = (a, s, b)` is (199)–(200) at `v₁ = 1` term by
  term (`(1 + η a)^L - 1 ≤ L η a + 4^L (η a)²`; the holonomy defects, at most `R2 η² b` and of
  the print's order `α₀`, multiplied by the values `s` or by the gradient), and the comparison
  (182)–(184) (`exists_norm_gaugeTransformAverage_inv_mul_mul_inv_sub_one_le`) adds the term
  `α₃′ α₄′`.
* `exists_levelGaugeAverage_mul_inv_le_secondOrder`: (203)–(204) on every level, uniformly in
  the depth and the volume: the induction of `exists_levelGaugeAverage_mul_inv_le` with the
  increment `κ = C a (4 a + (2 + σ) B b + 2 α)` of the gradient proportional to `a`.

**Weaker than the print, said first.** The background is small through its plaquettes (`η² b`,
the print's `α₀`), not through (52); `u₁` is unitary-valued (in the print `G`-valued) and lies in
the print's `Λ_k(U, α)` (`IsGaugeAverageClass`); `≤` in place of `<`; the whole torus; the
constants are existential, as in the print.
-/

@[expose] public section

open Real

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- The arithmetic of the gauge gradient of `exists_gaugeTowerStep_mul_secondOrder`: the bound of
`gaugeTowerStep_le` at the constants `(a, s, b)` of the gauge itself, plus six times the factor
`2 δ` of the comparison, is `L η (a + C η (a² + (a + s) b + α a))`. -/
theorem gaugeTowerStep_secondOrder_arith {L : ℕ} {K C₁ R2 Kc η a s b α : ℝ}
    (hL : (1 : ℝ) ≤ L) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (hR2 : 0 ≤ R2) (hKc : 0 ≤ Kc) (hη : 0 ≤ η)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hb : 0 ≤ b) (hα : 0 ≤ α) :
    L * η * (a + ((4 ^ L + K * C₁ ^ 2) * a ^ 2 +
        K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b) / L * η) +
        6 * (2 * (Kc * (L * η) * α * η * a)) ≤
      L * η * (a + (4 ^ L + K * C₁ ^ 2 + K * R2 * (1 + π / 2) * (1 + C₁) + 12 * Kc) * η *
        (a ^ 2 + (a + s) * b + α * a)) := by
  have hX : 0 ≤ (4 ^ L + K * C₁ ^ 2) * a ^ 2 +
      K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b := by positivity
  have h1 : ((4 ^ L + K * C₁ ^ 2) * a ^ 2 +
      K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b) / L ≤
      (4 ^ L + K * C₁ ^ 2) * a ^ 2 + K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b :=
    div_le_self hX hL
  have hD : 0 ≤ (4 ^ L + K * C₁ ^ 2) * ((a + s) * b + α * a) +
      K * R2 * (1 + π / 2) * (1 + C₁) * (a ^ 2 + α * a) +
      K * R2 * b * ((1 + π / 2) * a + (1 + π / 2) * C₁ * s + C₁ * a) +
      12 * Kc * (a ^ 2 + (a + s) * b) := by positivity
  have h2 : (4 ^ L + K * C₁ ^ 2) * a ^ 2 + K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b +
      12 * Kc * α * a ≤ (4 ^ L + K * C₁ ^ 2 + K * R2 * (1 + π / 2) * (1 + C₁) + 12 * Kc) *
        (a ^ 2 + (a + s) * b + α * a) := by
    linear_combination hD
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have t1 : (L : ℝ) * η * (((4 ^ L + K * C₁ ^ 2) * a ^ 2 +
      K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b) / L * η) ≤
      L * η * (((4 ^ L + K * C₁ ^ 2) * a ^ 2 +
        K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b) * η) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hη) (mul_nonneg hL0 hη)
  have t2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hL0 hη) hη)
  linear_combination t1 + t2

/-- **The step of `exists_gaugeTowerStep_mul_secondOrder` at given constants**: the average of
`u′` with the bounds of `gaugeTowerStep_le` at the constants `(a, s, b)` of the gauge itself, and
the comparison (182)–(184) with the factor `D` within `C₃ c₃ c₄` of `1`, give the gradient
`L η (a + C η (a² + (a + s) b + α a))` and the values `s + C_s η a` of the quotient
`ũ′ = (R₀u′u₁)‾ ((R₀u₁)‾)⁻¹` (CMP 98 (197), (199)–(200), pp. 48–49 of the print, read as
images); the average of the unitary `u₁` is unitary. -/
theorem gaugeTowerStep_mul_secondOrder_of_le {L : ℕ} [NeZero L]
    {K C₁ Cv R2 C3 Kc a₂ b₂ α₂ ρu : ℝ}
    (hu : ∀ u : unitary A, ‖(u : A) - 1‖ < ρu →
      NormedSpace.localLog ℂ A u = Complex.I • (Unitary.argSelfAdjoint u : A))
    (hρu : 0 < ρu) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (hCv : 0 ≤ Cv) (hR2 : 0 ≤ R2)
    (hKc : Kc = C3 * Cv ^ 2 * C₁) (hKc0 : 0 ≤ Kc) (ha₂0 : 0 < a₂) (ha₂h : a₂ ≤ 1 / 2)
    (ha₂X : (4 ^ L + K * C₁ ^ 2) * a₂ ≤ 1 / 4) (ha₂s : 4 * Cv * C₁ * a₂ ≤ 1 / 2)
    (hb₂X : K * (R2 + (1 + C₁) * (π / 2 * R2)) * b₂ ≤ 1 / 4) (hα₂1 : α₂ ≤ 1)
    (hα₂u : α₂ ≤ ρu / 2) (hα₂K : Kc * α₂ ≤ 1 / 4)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} {N : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (v' v₁ : (ι → ZMod (L * N)) → Aˣ)
    {η a s b α : ℝ} (hη0 : 0 ≤ η) (hLη : L * η ≤ 1) (ha0 : 0 ≤ a) (ha : a ≤ a₂) (hs0 : 0 ≤ s)
    (hs : s ≤ a₂) (hb0 : 0 ≤ b) (hb : b ≤ b₂) (hα0 : 0 ≤ α) (hα : α ≤ α₂)
    (hg : GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ torusBlockAverageMap L N U)
      (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v')
      (L * η * (a + ((4 ^ L + K * C₁ ^ 2) * a ^ 2 +
        K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b) / L * η)))
    (hval : GaugeValueLE (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v')
      (s + 4 * Cv * C₁ * η * a))
    (hD : ∀ z : ι → ZMod N,
      ‖(((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v' z)⁻¹ *
        gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
        (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹ : Aˣ) : A) - 1‖ ≤
        C3 * (Cv * (α * (L * η))) * (Cv * (C₁ * (η * a))))
    (hv₁ : ∀ x, ((v₁ x : Aˣ) : A) ∈ unitary A)
    (htr₁ : ∀ z : ι → ZMod N, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v₁ (torusBlockCenter L N z) Γ :
        Aˣ) : A) - 1‖ ≤ α * (L * η)) :
    GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ torusBlockAverageMap L N U)
        (fun z ↦ gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
          (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹)
        (L * η * (a + (4 ^ L + K * C₁ ^ 2 + K * R2 * (1 + π / 2) * (1 + C₁) + 12 * Kc) * η *
          (a ^ 2 + (a + s) * b + α * a))) ∧
      GaugeValueLE (fun z ↦ gaugeTransformAverage F L N (Unitary.toUnits ∘ U)
          (fun x ↦ v' x * v₁ x) z * (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹)
        (s + (4 * Cv * C₁ + 4 * Kc) * η * a) ∧
      ∀ z, ((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z : Aˣ) : A) ∈ unitary A := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hη1 : η ≤ 1 := (le_mul_of_one_le_left hη0 hL1).trans hLη
  have ha₂1 : a₂ ≤ 1 := by linarith only [ha₂h]
  have ha1 : a ≤ 1 := ha.trans ha₂1
  have hs1 : s ≤ 1 := hs.trans ha₂1
  have hα1 : α ≤ 1 := hα.trans hα₂1
  have hα₂0 : 0 ≤ α₂ := hα0.trans hα
  have hηa : η * a ≤ a₂ := (mul_le_mul hη1 ha ha0 zero_le_one).trans_eq (one_mul a₂)
  have hαL : α * (L * η) ≤ α₂ := (mul_le_of_le_one_right hα0 hLη).trans hα
  -- the factor `D` of the comparison
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Kc * (L * η) * α * η * a := ⟨_, rfl⟩
  have hδe : C3 * (Cv * (α * (L * η))) * (Cv * (C₁ * (η * a))) = δ := by rw [hδ, hKc]; ring
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδα : δ ≤ Kc * α₂ * a₂ := by
    rw [hδ]
    calc Kc * (L * η) * α * η * a ≤ Kc * 1 * α₂ * 1 * a₂ := by gcongr
      _ = Kc * α₂ * a₂ := by ring
  have hδv : δ ≤ Kc * η * a := by
    rw [hδ]
    calc Kc * (L * η) * α * η * a ≤ Kc * 1 * 1 * η * a := by gcongr
      _ = Kc * η * a := by ring
  have hδ8 : δ ≤ 1 / 8 := by
    have h1 : Kc * α₂ * a₂ ≤ 1 / 4 * (1 / 2) := mul_le_mul hα₂K ha₂h ha₂0.le (by norm_num)
    linarith only [hδα, h1]
  have hDv : GaugeValueLE (fun z ↦ (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v' z)⁻¹ *
      gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
      (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹) (2 * δ) := by
    intro z
    have h := (hD z).trans_eq hδe
    have hh : δ ≤ 1 / 2 := by linarith only [hδ8]
    have hq : δ * δ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hh hδ0
    refine ⟨h.trans (by linarith only [hδ0]), (norm_units_inv_sub_one_le_of_le h hh).trans ?_⟩
    linear_combination 2 * hq
  -- the product with the factor `D`
  have hX0 : 0 ≤ (4 ^ L + K * C₁ ^ 2) * a ^ 2 +
      K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b := by positivity
  have hX : (4 ^ L + K * C₁ ^ 2) * a ^ 2 +
      K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b ≤ 1 / 2 := by
    have e1 : a ^ 2 ≤ a₂ := (pow_le_of_le_one ha0 ha1 two_ne_zero).trans ha
    have e2 : (4 ^ L + K * C₁ ^ 2) * a ^ 2 ≤ (4 ^ L + K * C₁ ^ 2) * a₂ :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have f1 : s * R2 ≤ R2 := mul_le_of_le_one_left hR2 hs1
    have f2 : s + C₁ * a ≤ 1 + C₁ := add_le_add hs1 (mul_le_of_le_one_right hC₁ ha1)
    have f3 : s * R2 + (s + C₁ * a) * (π / 2 * R2) ≤ R2 + (1 + C₁) * (π / 2 * R2) :=
      add_le_add f1 (mul_le_mul_of_nonneg_right f2 (by positivity))
    have e3 : K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b ≤
        K * (R2 + (1 + C₁) * (π / 2 * R2)) * b₂ :=
      mul_le_mul (mul_le_mul_of_nonneg_left f3 hK) hb hb0 (by positivity)
    linarith only [e2, e3, ha₂X, hb₂X]
  have hg1 : L * η * (a + ((4 ^ L + K * C₁ ^ 2) * a ^ 2 +
      K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b) / L * η) ≤ 1 := by
    have hXL : ((4 ^ L + K * C₁ ^ 2) * a ^ 2 +
        K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b) / L ≤ 1 / 2 :=
      (div_le_self hX0 hL1).trans hX
    have hXL0 : 0 ≤ ((4 ^ L + K * C₁ ^ 2) * a ^ 2 +
        K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b) / L := by positivity
    have h3 := mul_le_of_le_one_right hXL0 hη1
    have h2 : a + ((4 ^ L + K * C₁ ^ 2) * a ^ 2 +
        K * (s * R2 + (s + C₁ * a) * (π / 2 * R2)) * b) / L * η ≤ 1 := by
      linarith only [hXL, h3, ha, ha₂h]
    exact (mul_le_mul hLη h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hsw1 : s + 4 * Cv * C₁ * η * a ≤ 1 := by
    have h1 : 4 * Cv * C₁ * η * a ≤ 4 * Cv * C₁ * a₂ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hηa (by positivity)
    linarith only [h1, hs, ha₂h, ha₂s]
  have hd1 : 2 * δ ≤ 1 := by linarith only [hδ8]
  obtain ⟨hgrad', hvals'⟩ := gaugeGradientLE_mul_and_gaugeValueLE_mul
    (norm_toUnits_le_one (torusBlockAverageMap L N U)) hg hval hDv hg1 hsw1 hd1
  have hfun : (fun z ↦ gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
      (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹) =
      fun z ↦ gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v' z *
        ((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v' z)⁻¹ *
          gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
          (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹) :=
    funext fun z ↦ by group
  have hfin := gaugeTowerStep_secondOrder_arith (L := L) (K := K) (C₁ := C₁) (R2 := R2)
    (Kc := Kc) hL1 hK hC₁ hR2 hKc0 hη0 ha0 hs0 hb0 hα0
  rw [← hδ] at hfin
  have hfinv : s + 4 * Cv * C₁ * η * a + 2 * (2 * δ) ≤ s + (4 * Cv * C₁ + 4 * Kc) * η * a := by
    linear_combination 4 * hδv
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · rw [hfun]
    exact fun c ↦ ⟨(hgrad' c).1.trans hfin, (hgrad' c).2.trans hfin⟩
  · rw [hfun]
    exact hvals'.mono hfinv
  · refine coe_gaugeTransformAverage_mem_unitary (F := F) (V := Unitary.toUnits ∘ U) hu
      (fun l ↦ (U l).prop) hv₁ z fun n hn Γ hΓ ↦ ?_
    have h := htr₁ z n hn Γ hΓ
    linarith only [h, hαL, hα₂u, hρu]

variable (A) in
/-- WEAKER THAN THE PRINT, said first: the background is small through its plaquettes (`η² b`),
not through (52); `u₁` is unitary-valued (in the print `G`-valued); `≤` in place of `<`.

**CMP 98 Proposition 9 at `u₁ ≠ 1` in the print's form** ((197), (199)–(200), pp. 48–49 of the
print, read as images): there are `a₂, b₂, α₂ > 0` and `C, C_s ≥ 0`, depending on `d`, `L` and
the algebra only, such that for every choice of contours, every volume with
`2 (2 (d + 1) L + 1) ≤ L N` and every spacing with `L η ≤ 1`: if the plaquettes of the unitary
field `U` are within `η² b` of `1` (`b ≤ b₂`), the gauge gradient of `u′` is at most `η a` and
its values within `s` of `1` (`a, s ≤ a₂`; CMP 98 (176)–(177)), and `u₁` is unitary with
relative transports from the block centres within `α L η` of `1` (`α ≤ α₂`), then
`ũ′ = (R₀u′u₁)‾ ((R₀u₁)‾)⁻¹` has gauge gradient at most
`L η (a + C η (a² + (a + s) b + α a))` at the averaged field — the leading term `L α₄′` and the
second-order terms `L² α₄′²`, `L² α₀ α₄`, `L² α₀ α₄′`, `L² α₃′ α₄′`, each carrying `a` or `s` —
its values are within `s + C_s η a` of `1` ((200)), and the average of `u₁` is unitary.
BINDERS: `a₂, b₂, α₂, C, C_s` before the contours, the volume, the fields, `η`, `a`, `s`, `b`,
`α`. -/
theorem exists_gaugeTowerStep_mul_secondOrder (L : ℕ) [NeZero L] :
    ∃ a₂ > 0, ∃ b₂ > 0, ∃ α₂ > 0, ∃ C ≥ 0, ∃ Cs ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
        (v' v₁ : (ι → ZMod (L * N)) → Aˣ) (η a s b α : ℝ),
        2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N → 0 ≤ η → L * η ≤ 1 → 0 ≤ a → a ≤ a₂ →
        0 ≤ s → s ≤ a₂ → 0 ≤ b → b ≤ b₂ → 0 ≤ α → α ≤ α₂ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) v' (η * a) → GaugeValueLE v' s →
        (∀ x, ((v₁ x : Aˣ) : A) ∈ unitary A) →
        (∀ z : ι → ZMod N, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v₁ (torusBlockCenter L N z) Γ :
            Aˣ) : A) - 1‖ ≤ α * (L * η)) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ torusBlockAverageMap L N U)
          (fun z ↦ gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
            (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹)
          (L * η * (a + C * η * (a ^ 2 + (a + s) * b + α * a))) ∧
        GaugeValueLE (fun z ↦ gaugeTransformAverage F L N (Unitary.toUnits ∘ U)
            (fun x ↦ v' x * v₁ x) z * (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹)
          (s + Cs * η * a) ∧
        ∀ z, ((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z : Aˣ) : A) ∈ unitary A := by
  obtain ⟨ρg, hρg, K, hK, hgrad⟩ := exists_norm_gaugeTransformAverage_gradient_sub_one_le ι A
  obtain ⟨ρl, hρl, -, hlog⟩ := NormedSpace.exists_ball_localLog A
  obtain ⟨ρ3, hρ3, C3, hC3, H3⟩ :=
    exists_norm_gaugeTransformAverage_inv_mul_mul_inv_sub_one_le (ι := ι) A
  obtain ⟨ρu, hρu, -, hu⟩ := exists_ball_localLog_unitary A
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ,
      C₁ = ((Fintype.card ι * L + L : ℕ) : ℝ) + 4 ^ (Fintype.card ι * L + L) := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨Cv, hCv⟩ : ∃ Cv : ℝ, Cv = 2 / ρl := ⟨_, rfl⟩
  have hCv0 : 0 < Cv := by rw [hCv]; positivity
  obtain ⟨R2, hR2⟩ : ∃ R2 : ℝ, R2 = ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hR20 : 0 ≤ R2 := by rw [hR2]; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = C3 * Cv ^ 2 * C₁ := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  -- the threshold `a₂` of the gradient and of the values
  obtain ⟨Ma, hMa⟩ : ∃ Ma : ℝ, Ma = 1 / (1 / 2) + 1 / ρg + C₁ / ρg + C₁ / (ρl / 2) +
      Cv * C₁ / 1 + Cv * C₁ / ρ3 + (4 ^ L + K * C₁ ^ 2) / (1 / 4) + 4 * Cv * C₁ / (1 / 2) :=
    ⟨_, rfl⟩
  have t₁ : 0 < 1 / (1 / 2 : ℝ) := by norm_num
  have t₂ : 0 ≤ 1 / ρg := by positivity
  have t₃ : 0 ≤ C₁ / ρg := by positivity
  have t₄ : 0 ≤ C₁ / (ρl / 2) := by positivity
  have t₅ : 0 ≤ Cv * C₁ / 1 := by positivity
  have t₆ : 0 ≤ Cv * C₁ / ρ3 := by positivity
  have t₇ : 0 ≤ (4 ^ L + K * C₁ ^ 2) / (1 / 4 : ℝ) := by positivity
  have t₈ : 0 ≤ 4 * Cv * C₁ / (1 / 2 : ℝ) := by positivity
  have hMa0 : 0 < Ma := by rw [hMa]; linarith only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈]
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = Ma⁻¹ := ⟨_, rfl⟩
  have ha₂0 : 0 < a₂ := by rw [ha₂]; exact inv_pos.2 hMa0
  have hMa_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Ma) : c * a₂ ≤ t := by
    rw [ha₂]; exact mul_inv_le_of_div_le ht hMa0 hc
  have ha₂h : 1 * a₂ ≤ 1 / 2 := hMa_le (by norm_num) (by
    rw [hMa]; linarith only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈])
  have ha₂g : 1 * a₂ ≤ ρg := hMa_le hρg (by
    rw [hMa]; linarith only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈])
  have ha₂C : C₁ * a₂ ≤ ρg := hMa_le hρg (by
    rw [hMa]; linarith only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈])
  have ha₂l : C₁ * a₂ ≤ ρl / 2 := hMa_le (by positivity) (by
    rw [hMa]; linarith only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈])
  have ha₂v : Cv * C₁ * a₂ ≤ 1 := hMa_le one_pos (by
    rw [hMa]; linarith only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈])
  have ha₂3 : Cv * C₁ * a₂ ≤ ρ3 := hMa_le hρ3 (by
    rw [hMa]; linarith only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈])
  have ha₂X : (4 ^ L + K * C₁ ^ 2) * a₂ ≤ 1 / 4 := hMa_le (by norm_num) (by
    rw [hMa]; linarith only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈])
  have ha₂s : 4 * Cv * C₁ * a₂ ≤ 1 / 2 := hMa_le (by norm_num) (by
    rw [hMa]; linarith only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈])
  rw [one_mul] at ha₂h ha₂g
  have ha₂1 : a₂ ≤ 1 := by linarith only [ha₂h]
  -- the threshold `b₂` of the plaquettes
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, Mb = 1 + R2 / ρg + π / 2 * R2 / ρg +
      K * (R2 + (1 + C₁) * (π / 2 * R2)) / (1 / 4) := ⟨_, rfl⟩
  have r₁ : 0 ≤ R2 / ρg := by positivity
  have r₂ : 0 ≤ π / 2 * R2 / ρg := by positivity
  have r₃ : 0 ≤ K * (R2 + (1 + C₁) * (π / 2 * R2)) / (1 / 4 : ℝ) := by positivity
  have hMb0 : 0 < Mb := by rw [hMb]; linarith only [r₁, r₂, r₃]
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : ℝ, b₂ = Mb⁻¹ := ⟨_, rfl⟩
  have hb₂0 : 0 < b₂ := by rw [hb₂]; exact inv_pos.2 hMb0
  have hMb_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Mb) : c * b₂ ≤ t := by
    rw [hb₂]; exact mul_inv_le_of_div_le ht hMb0 hc
  have hb₂H : R2 * b₂ ≤ ρg := hMb_le hρg (by rw [hMb]; linarith only [r₁, r₂, r₃])
  have hb₂E : π / 2 * R2 * b₂ ≤ ρg := hMb_le hρg (by rw [hMb]; linarith only [r₁, r₂, r₃])
  have hb₂X : K * (R2 + (1 + C₁) * (π / 2 * R2)) * b₂ ≤ 1 / 4 :=
    hMb_le (by norm_num) (by rw [hMb]; linarith only [r₁, r₂, r₃])
  -- the threshold `α₂` of the class
  obtain ⟨Mα, hMα⟩ : ∃ Mα : ℝ, Mα = 1 / 1 + 1 / (ρl / 2) + 1 / (ρu / 2) + Cv / ρ3 +
      Kc / (1 / 4) := ⟨_, rfl⟩
  have q₁ : 0 < 1 / (1 : ℝ) := by norm_num
  have q₂ : 0 ≤ 1 / (ρl / 2) := by positivity
  have q₃ : 0 ≤ 1 / (ρu / 2) := by positivity
  have q₄ : 0 ≤ Cv / ρ3 := by positivity
  have q₅ : 0 ≤ Kc / (1 / 4 : ℝ) := by positivity
  have hMα0 : 0 < Mα := by rw [hMα]; linarith only [q₁, q₂, q₃, q₄, q₅]
  obtain ⟨α₂, hα₂⟩ : ∃ α₂ : ℝ, α₂ = Mα⁻¹ := ⟨_, rfl⟩
  have hα₂0 : 0 < α₂ := by rw [hα₂]; exact inv_pos.2 hMα0
  have hMα_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Mα) : c * α₂ ≤ t := by
    rw [hα₂]; exact mul_inv_le_of_div_le ht hMα0 hc
  have hα₂1 : 1 * α₂ ≤ 1 := hMα_le one_pos (by rw [hMα]; linarith only [q₁, q₂, q₃, q₄, q₅])
  have hα₂l : 1 * α₂ ≤ ρl / 2 := hMα_le (by positivity) (by
    rw [hMα]; linarith only [q₁, q₂, q₃, q₄, q₅])
  have hα₂u : 1 * α₂ ≤ ρu / 2 := hMα_le (by positivity) (by
    rw [hMα]; linarith only [q₁, q₂, q₃, q₄, q₅])
  have hα₂3 : Cv * α₂ ≤ ρ3 := hMα_le hρ3 (by rw [hMα]; linarith only [q₁, q₂, q₃, q₄, q₅])
  have hα₂K : Kc * α₂ ≤ 1 / 4 := hMα_le (by norm_num) (by
    rw [hMα]; linarith only [q₁, q₂, q₃, q₄, q₅])
  rw [one_mul] at hα₂1 hα₂l hα₂u
  refine ⟨a₂, ha₂0, b₂, hb₂0, α₂, hα₂0,
    4 ^ L + K * C₁ ^ 2 + K * R2 * (1 + π / 2) * (1 + C₁) + 12 * Kc, by positivity,
    4 * Cv * C₁ + 4 * Kc, by positivity, ?_⟩
  intro F hF N _ U v' v₁ η a s b α hN hη0 hLη ha0 ha hs0 hs hb0 hb hα0 hα hp hW hv hv₁ htr₁
  have hη1 : η ≤ 1 := (le_mul_of_one_le_left hη0 hL1).trans hLη
  have ha1 : a ≤ 1 := ha.trans ha₂1
  -- the average of `u′`: (199)–(200) at `v₁ = 1` at the constants `(a, s, b)` of the gauge
  obtain ⟨hg, hval⟩ := gaugeTowerStep_le hgrad (fun x hx ↦ (hlog x hx).2) hK hρl hC₁ hCv hR2
    (hs.trans ha₂g) (hs.trans ha₂h) ha1 ((mul_le_mul_of_nonneg_left ha hC₁0.le).trans ha₂C)
    ((mul_le_mul_of_nonneg_left ha hC₁0.le).trans ha₂l)
    ((mul_le_mul_of_nonneg_left ha (mul_nonneg hCv0.le hC₁0.le)).trans ha₂v)
    ((mul_le_mul_of_nonneg_left hb hR20).trans hb₂H)
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans hb₂E)
    hF U v' hN hη0 hη1 ha0 le_rfl hs0 le_rfl hb0 le_rfl hp hW hv
  -- the relative transports of `u′` and of `u₁`
  obtain ⟨hrel', -⟩ := gaugeTowerStep_drift_le (fun x hx ↦ (hlog x hx).2) hρl hC₁ hCv ha₂1 ha₂l
    ha₂v hF (Unitary.toUnits ∘ U) (norm_toUnits_le_one U) v' hη0 hη1 ha0 ha hW
  have hηa : η * a ≤ a₂ := (mul_le_mul hη1 ha ha0 zero_le_one).trans_eq (one_mul a₂)
  have hC₁a : C₁ * (η * a) ≤ C₁ * a₂ := mul_le_mul_of_nonneg_left hηa hC₁0.le
  have hαL : α * (L * η) ≤ α₂ := (mul_le_of_le_one_right hα0 hLη).trans hα
  have hc₄0 : 0 ≤ Cv * (C₁ * (η * a)) := by positivity
  have hc₃0 : 0 ≤ Cv * (α * (L * η)) := by positivity
  have hc₄ρ : Cv * (C₁ * (η * a)) ≤ ρ3 :=
    (mul_le_mul_of_nonneg_left hC₁a hCv0.le).trans (by rw [← mul_assoc]; exact ha₂3)
  have hc₃ρ : Cv * (α * (L * η)) ≤ ρ3 := (mul_le_mul_of_nonneg_left hαL hCv0.le).trans hα₂3
  have hv₁i (x : ι → ZMod (L * N)) : (((v₁ x)⁻¹ : Aˣ) : A) ∈ unitary A := by
    rw [Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem (hv₁ x))]
    exact Unitary.star_mem (hv₁ x)
  -- the comparison (182)–(184): `ũ′ = (R₀u′)‾ D`, `‖D - 1‖ ≤ C c₃ c₄`
  have hD (z : ι → ZMod N) :
      ‖(((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v' z)⁻¹ *
        gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
        (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹ : Aˣ) : A) - 1‖ ≤
        C3 * (Cv * (α * (L * η))) * (Cv * (C₁ * (η * a))) := by
    refine H3 hF (Unitary.toUnits ∘ U) v' v₁ z hc₃0 hc₄0 hc₃ρ hc₄ρ
      (norm_coe_unitary_le_one ⟨_, hv₁ (torusBlockCenter L N z)⟩)
      (norm_coe_unitary_le_one ⟨_, hv₁i (torusBlockCenter L N z)⟩)
      (fun n hn Γ hΓ ↦ ?_) (fun n hn Γ hΓ ↦ ?_)
    · have h := hrel' z n hn Γ hΓ
      have hlt : ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v'
          (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ < ρl := by
        linarith only [h, hC₁a, ha₂l, hρl]
      obtain ⟨he, hn'⟩ := hlog _ hlt
      refine ⟨he, hn'.trans ?_⟩
      rw [← hCv]
      exact mul_le_mul_of_nonneg_left h hCv0.le
    · have h := htr₁ z n hn Γ hΓ
      have hlt : ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v₁
          (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ < ρl := by
        linarith only [h, hαL, hα₂l, hρl]
      obtain ⟨he, hn'⟩ := hlog _ hlt
      refine ⟨he, hn'.trans ?_⟩
      rw [← hCv]
      exact mul_le_mul_of_nonneg_left h hCv0.le
  exact gaugeTowerStep_mul_secondOrder_of_le (F := F) hu hρu hK hC₁0.le hCv0.le hR20 hKc hKc0
    ha₂0 ha₂h ha₂X ha₂s hb₂X hα₂1 hα₂u hα₂K U v' v₁ hη0 hLη ha0 ha hs0 hs hb0 hb hα0 hα hg hval
    hD hv₁ htr₁

section Tower

variable {L : ℕ} [NeZero L]

variable (A) in
/-- WEAKER THAN THE PRINT, said first: the background is small through its plaquettes (`η² b`),
not through (52); `u₁` is unitary-valued (in the print `G`-valued); `≤` in place of `<`; the
whole torus.

**CMP 98 Proposition 10 in the print's form** ((203)–(204), p. 49 of the print, and p. 50, read
as images): for `L ≥ 2` there are `a₀, b₀, α₀ > 0` and `C₄, C₅ ≥ 0`, depending on `d`, `L` and
the algebra only, such that for every choice of contours, every volume with
`2 ((2 d + 3) L + 1) ≤ L N`, every depth `k` and every spacing `η` with `L^k η ≤ 1`: if the
plaquettes of the unitary field `U` are within `η² b` of `1` (`b ≤ b₀`), `u′` has gauge gradient
at most `η a` and values within `a` of `1` (`a ≤ a₀`; the print's `α₄` in (176)–(177)), and `u₁`
is unitary-valued in the class `Λ_k(U, α)` (`α ≤ α₀`; CMP 98 (166)–(167)), then on every level
`j`, with `m = k - j` steps above it and `S_m = towerSpacingSum L m η ≤ L^m η / (L - 1)`, the
quotient `ũ′ʲ` of the levels of `u′ u₁` and of `u₁` has gauge gradient at most
`L^m η (a + C₄ a (a + b + α) S_m)` at the averaged field of the level, the print's (203)
`α₄ L^j η + C₄ β (L^j η)²` with `β = a (a + b + α)`, and values within `a + C₅ a S_m` of `1`,
the print's (204). Every term is proportional to `a`. BINDERS: `a₀, b₀, α₀, C₄, C₅` before the
contours, the volume, the depth, the fields, `η`, `a`, `b`, `α`. -/
theorem exists_levelGaugeAverage_mul_inv_le_secondOrder (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∃ b₀ > 0, ∃ α₀ > 0, ∃ C₄ ≥ 0, ∃ C₅ ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (u' u₁ : (ι → ZMod (towerSize L N k)) → Aˣ) (η a b α : ℝ),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 ≤ η → (L : ℝ) ^ k * η ≤ 1 →
        0 ≤ a → a ≤ a₀ → 0 ≤ b → b ≤ b₀ → 0 ≤ α → α ≤ α₀ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) u' (η * a) → GaugeValueLE u' a →
        (∀ x, ((u₁ x : Aˣ) : A) ∈ unitary A) → IsGaugeAverageClass A F L N k U u₁ α η →
        ∀ j : Fin (k + 1),
          GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ levelField A L N k U j)
            (fun x ↦ levelGaugeAverage A F L N k U (fun y ↦ u' y * u₁ y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹)
            ((L : ℝ) ^ (k - (j : ℕ)) * η *
              (a + C₄ * a * (a + b + α) * towerSpacingSum L (k - (j : ℕ)) η)) ∧
          GaugeValueLE (fun x ↦ levelGaugeAverage A F L N k U (fun y ↦ u' y * u₁ y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹)
            (a + C₅ * a * towerSpacingSum L (k - (j : ℕ)) η) := by
  obtain ⟨a₂, ha₂, b₂, hb₂, α₂, hα₂, C, hC, Cs, hCs, hstep⟩ :=
    exists_gaugeTowerStep_mul_secondOrder (ι := ι) A L
  obtain ⟨b₁, hb₁, κb, hκb, hbg⟩ := exists_plaquetteTowerStep (ι := ι) A L
  have hC' : 0 ≤ C := hC
  have hCs' : 0 ≤ Cs := hCs
  have hκb' : 0 ≤ κb := hκb
  have ha₂' : 0 < a₂ := ha₂
  have hb₂' : 0 < b₂ := hb₂
  have hb₁' : 0 < b₁ := hb₁
  have hα₂' : 0 < α₂ := hα₂
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 + 2 * Cs := ⟨_, rfl⟩
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp κb := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; exact Real.exp_pos _
  have hm0 : 0 < min b₂ b₁ := lt_min hb₂' hb₁'
  -- the thresholds
  obtain ⟨Ma, hMa⟩ : ∃ Ma : ℝ, Ma = 2 * σ / a₂ + 4 * C / (1 / 3) + 1 := ⟨_, rfl⟩
  have t₁ : 0 ≤ 2 * σ / a₂ := by positivity
  have t₂ : 0 ≤ 4 * C / (1 / 3 : ℝ) := by positivity
  have hMa0 : 0 < Ma := by rw [hMa]; linarith
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = Ma⁻¹ := ⟨_, rfl⟩
  have ha₀0 : 0 < a₀ := by rw [ha₀]; exact inv_pos.2 hMa0
  have hMa_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Ma) : c * a₀ ≤ t := by
    rw [ha₀]; exact mul_inv_le_of_div_le ht hMa0 hc
  have ha₀σ : 2 * σ * a₀ ≤ a₂ := hMa_le ha₂' (by rw [hMa]; linarith)
  have ha₀C : 4 * C * a₀ ≤ 1 / 3 := hMa_le (by norm_num) (by rw [hMa]; linarith)
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, Mb = B / min b₂ b₁ + C * (2 + σ) * B / (1 / 3) + 1 := ⟨_, rfl⟩
  have t₃ : 0 ≤ B / min b₂ b₁ := by positivity
  have t₄ : 0 ≤ C * (2 + σ) * B / (1 / 3 : ℝ) := by positivity
  have hMb0 : 0 < Mb := by rw [hMb]; linarith
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = Mb⁻¹ := ⟨_, rfl⟩
  have hb₀0 : 0 < b₀ := by rw [hb₀]; exact inv_pos.2 hMb0
  have hMb_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Mb) : c * b₀ ≤ t := by
    rw [hb₀]; exact mul_inv_le_of_div_le ht hMb0 hc
  have hb₀B : B * b₀ ≤ min b₂ b₁ := hMb_le hm0 (by rw [hMb]; linarith)
  have hb₀C : C * (2 + σ) * B * b₀ ≤ 1 / 3 := hMb_le (by norm_num) (by rw [hMb]; linarith)
  obtain ⟨Mα, hMα⟩ : ∃ Mα : ℝ, Mα = 1 / α₂ + 2 * C / (1 / 3) + 1 := ⟨_, rfl⟩
  have t₅ : 0 ≤ 1 / α₂ := by positivity
  have t₆ : 0 ≤ 2 * C / (1 / 3 : ℝ) := by positivity
  have hMα0 : 0 < Mα := by rw [hMα]; linarith
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = Mα⁻¹ := ⟨_, rfl⟩
  have hα₀0 : 0 < α₀ := by rw [hα₀]; exact inv_pos.2 hMα0
  have hMα_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Mα) : c * α₀ ≤ t := by
    rw [hα₀]; exact mul_inv_le_of_div_le ht hMα0 hc
  have hα₀2 : 1 * α₀ ≤ α₂ := hMα_le hα₂' (by rw [hMα]; linarith)
  have hα₀C : 2 * C * α₀ ≤ 1 / 3 := hMα_le (by norm_num) (by rw [hMα]; linarith)
  rw [one_mul] at hα₀2
  refine ⟨a₀, ha₀0, b₀, hb₀0, α₀, hα₀0, C * (4 + (2 + σ) * B), by positivity, 2 * Cs,
    by positivity, ?_⟩
  intro F hF N _ k U u' u₁ η a b α hN hη0 hη1 ha0 ha hb0 hb hα0 hα hp hW hv hu₁ hcl
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hNs (N' : ℕ) (h : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N') :
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N' := by
    have : 2 * (Fintype.card ι + 1) * L ≤ (2 * Fintype.card ι + 3) * L :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  -- the outer smallness
  have h2σ : 2 * σ * a ≤ a₂ := (mul_le_mul_of_nonneg_left ha (by positivity)).trans ha₀σ
  have hσa' : 0 ≤ σ * a := mul_nonneg hσ0.le ha0
  have ha2 : 2 * a ≤ a₂ := by
    have : 2 * a * 1 ≤ 2 * a * σ := mul_le_mul_of_nonneg_left hσ1 (by positivity)
    linarith
  have hσa : σ * a ≤ a₂ := by linarith
  have hBb : B * b ≤ min b₂ b₁ := (mul_le_mul_of_nonneg_left hb hB0.le).trans hb₀B
  have hα2 : α ≤ α₂ := hα.trans hα₀2
  have hsmall : 4 * C * a + C * (2 + σ) * B * b + 2 * C * α ≤ 1 := by
    have h1 : 4 * C * a ≤ 4 * C * a₀ := mul_le_mul_of_nonneg_left ha (by positivity)
    have h2 : C * (2 + σ) * B * b ≤ C * (2 + σ) * B * b₀ :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h3 : 2 * C * α ≤ 2 * C * α₀ := mul_le_mul_of_nonneg_left hα (by positivity)
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = C * a * (4 * a + (2 + σ) * B * b + 2 * α) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκa : κ ≤ a := by
    have e : κ = a * (4 * C * a + C * (2 + σ) * B * b + 2 * C * α) := by rw [hκ]; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left hsmall ha0).trans_eq (mul_one a)
  -- the finest level: `ũ′ = u′`
  have hlast : ∀ (m : ℕ) (U' : LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A)
      (w' w₁ v : (ι → ZMod (towerSize L N m)) → Aˣ) (η' a' s' : ℝ),
      (∀ x, v x = w' x * w₁ x) →
      GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U') w' (η' * a') →
      GaugeValueLE w' s' →
      GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ levelField A L N m U' (Fin.last m))
          (fun x ↦ levelGaugeAverage A F L N m U' v (Fin.last m) x *
            (levelGaugeAverage A F L N m U' w₁ (Fin.last m) x)⁻¹)
          ((L : ℝ) ^ (m - ((Fin.last m : Fin (m + 1)) : ℕ)) * η' *
            (a' + κ * towerSpacingSum L (m - ((Fin.last m : Fin (m + 1)) : ℕ)) η')) ∧
        GaugeValueLE (fun x ↦ levelGaugeAverage A F L N m U' v (Fin.last m) x *
            (levelGaugeAverage A F L N m U' w₁ (Fin.last m) x)⁻¹)
          (s' + Cs * (2 * a) *
            towerSpacingSum L (m - ((Fin.last m : Fin (m + 1)) : ℕ)) η') := by
    intro m U' w' w₁ v η' a' s' hvw hW' hv'
    have e : (fun x ↦ levelGaugeAverage A F L N m U' v (Fin.last m) x *
        (levelGaugeAverage A F L N m U' w₁ (Fin.last m) x)⁻¹) = w' := by
      funext x
      rw [levelGaugeAverage_last, levelGaugeAverage_last, hvw, mul_inv_cancel_right]
    have e₁ : (L : ℝ) ^ (m - ((Fin.last m : Fin (m + 1)) : ℕ)) * η' *
        (a' + κ * towerSpacingSum L (m - ((Fin.last m : Fin (m + 1)) : ℕ)) η') = η' * a' := by
      rw [Fin.val_last, Nat.sub_self, pow_zero, towerSpacingSum_zero]
      ring
    have e₂ : s' + Cs * (2 * a) *
        towerSpacingSum L (m - ((Fin.last m : Fin (m + 1)) : ℕ)) η' = s' := by
      rw [Fin.val_last, Nat.sub_self, towerSpacingSum_zero]
      ring
    rw [e, e₁, e₂, levelField_last]
    exact ⟨hW', hv'⟩
  -- the induction on the depth, with the increments `κ η′` and `C_s (2 a) η′`
  have key : ∀ (m : ℕ) (U' : LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A)
      (w' w₁ v : (ι → ZMod (towerSize L N m)) → Aˣ) (η' a' s' b' : ℝ),
      (∀ x, v x = w' x * w₁ x) → 0 ≤ η' → (L : ℝ) ^ m * η' ≤ 1 → 0 ≤ a' → 0 ≤ s' → 0 ≤ b' →
      a' + κ * towerSpacingSum L m η' ≤ 2 * a →
      s' + Cs * (2 * a) * towerSpacingSum L m η' ≤ σ * a →
      b' * Real.exp (κb * towerSpacingSum L m η') ≤ B * b →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U' p : unitary A) : A) - 1‖ ≤ η' ^ 2 * b') →
      GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U') w' (η' * a') → GaugeValueLE w' s' →
      (∀ x, ((w₁ x : Aˣ) : A) ∈ unitary A) → IsGaugeAverageClass A F L N m U' w₁ α η' →
      ∀ j : Fin (m + 1),
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ levelField A L N m U' j)
          (fun x ↦ levelGaugeAverage A F L N m U' v j x *
            (levelGaugeAverage A F L N m U' w₁ j x)⁻¹)
          ((L : ℝ) ^ (m - (j : ℕ)) * η' * (a' + κ * towerSpacingSum L (m - (j : ℕ)) η')) ∧
        GaugeValueLE (fun x ↦ levelGaugeAverage A F L N m U' v j x *
            (levelGaugeAverage A F L N m U' w₁ j x)⁻¹)
          (s' + Cs * (2 * a) * towerSpacingSum L (m - (j : ℕ)) η') := by
    intro m
    induction m with
    | zero =>
      intro U' w' w₁ v η' a' s' b' hvw _ _ _ _ _ _ _ _ _ hW' hv' _ _ j
      refine Fin.lastCases ?_ (fun i ↦ i.elim0) j
      exact hlast 0 U' w' w₁ v η' a' s' hvw hW' hv'
    | succ m ih =>
      intro U' w' w₁ v η' a' s' b' hvw hη0' hη1' ha0' hs0' hb0' ha' hs' hb' hp' hW' hv' hw₁
        hcl' j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact hlast (m + 1) U' w' w₁ v η' a' s' hvw hW' hv'
      · obtain rfl : v = fun x ↦ w' x * w₁ x := funext hvw
        obtain ⟨-, hctr, hcl''⟩ := (isGaugeAverageClass_succ_iff m U' w₁ α η').1 hcl'
        have hS := towerSpacingSum_succ L m η'
        have hSk := towerSpacingSum_nonneg L (m + 1) hη0'
        have hLk : (L : ℝ) * η' ≤ 1 := by
          have h1 : (L : ℝ) ≤ (L : ℝ) ^ (m + 1) := by
            calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (L : ℝ) ^ (m + 1) := pow_le_pow_right₀ hL1 (by omega)
          exact (mul_le_mul_of_nonneg_right h1 hη0').trans hη1'
        have hη1'' : η' ≤ 1 := (le_mul_of_one_le_left hη0' hL1).trans hLk
        have haa : a' ≤ 2 * a := by
          have := mul_nonneg hκ0 hSk
          linarith
        have hss : s' ≤ σ * a := by
          have := mul_nonneg (mul_nonneg hCs' (mul_nonneg zero_le_two ha0)) hSk
          linarith
        have hbb : b' ≤ B * b :=
          (le_mul_of_one_le_right hb0' (Real.one_le_exp (mul_nonneg hκb' hSk))).trans hb'
        have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m :=
          hN.trans (Nat.mul_le_mul_left L (le_towerSize m))
        obtain ⟨hg, hvl, hu⟩ := hstep F hF (towerSize L N m) U' w' w₁ η' a' s' b' α (hNs _ hN')
          hη0' hLk ha0' (haa.trans ha2) hs0' (hss.trans hσa) hb0'
          (hbb.trans (hBb.trans (min_le_left _ _))) hα0 hα2 hp' hW' hv' hw₁ hctr
        have hpb := hbg (towerSize L N m) U' η' b' hN' hη0' hη1'' hb0'
          (hbb.trans (hBb.trans (min_le_right _ _))) hp'
        -- the increments of the step within `κ η′` and `C_s (2 a) η′`
        have q1 : a' ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ ha0' haa 2
        have q2 : (a' + s') * b' ≤ (2 * a + σ * a) * (B * b) :=
          mul_le_mul (add_le_add haa hss) hbb hb0' (by positivity)
        have q3 : α * a' ≤ α * (2 * a) := mul_le_mul_of_nonneg_left haa hα0
        have q : a' ^ 2 + (a' + s') * b' + α * a' ≤ a * (4 * a + (2 + σ) * B * b + 2 * α) := by
          linear_combination q1 + q2 + q3
        have hq : C * η' * (a' ^ 2 + (a' + s') * b' + α * a') ≤ κ * η' := by
          have := mul_le_mul_of_nonneg_left q (mul_nonneg hC' hη0')
          rw [hκ]
          linear_combination this
        have hinc : L * η' * (a' + C * η' * (a' ^ 2 + (a' + s') * b' + α * a')) ≤
            L * η' * (a' + κ * η') :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) (by positivity)
        have hincv : s' + Cs * η' * a' ≤ s' + Cs * (2 * a) * η' := by
          have := mul_le_mul_of_nonneg_left haa (mul_nonneg hCs' hη0')
          linear_combination this
        obtain ⟨hIHg, hIHv⟩ := ih (torusBlockAverageMap L (towerSize L N m) U')
          (fun z ↦ gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U')
              (fun x ↦ w' x * w₁ x) z *
            (gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U') w₁ z)⁻¹)
          (gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U') w₁)
          (gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U')
            (fun x ↦ w' x * w₁ x))
          (L * η') (a' + κ * η') (s' + Cs * (2 * a) * η') (b' * Real.exp (κb * η'))
          (fun x ↦ (inv_mul_cancel_right _ _).symm) (by positivity)
          (by rw [← mul_assoc, ← pow_succ]; exact hη1') (by positivity) (by positivity)
          (by positivity) (by rw [hS] at ha'; linarith) (by rw [hS] at hs'; linarith)
          (by
            rw [hS, mul_add, Real.exp_add] at hb'
            rw [mul_assoc]
            exact hb')
          hpb (fun c ↦ ⟨(hg c).1.trans hinc, (hg c).2.trans hinc⟩) (hvl.mono hincv) hu hcl'' i
        have hm : m + 1 - ((Fin.castSucc i : Fin (m + 1 + 1)) : ℕ) = m - (i : ℕ) + 1 := by
          rw [Fin.val_castSucc]
          have := i.isLt
          omega
        have e₁ : (L : ℝ) ^ (m + 1 - ((Fin.castSucc i : Fin (m + 1 + 1)) : ℕ)) * η' *
            (a' + κ * towerSpacingSum L (m + 1 - ((Fin.castSucc i : Fin (m + 1 + 1)) : ℕ)) η') =
            (L : ℝ) ^ (m - (i : ℕ)) * (L * η') *
              (a' + κ * η' + κ * towerSpacingSum L (m - (i : ℕ)) (L * η')) := by
          rw [hm, towerSpacingSum_succ, pow_succ]
          ring
        have e₂ : s' + Cs * (2 * a) * η' +
            Cs * (2 * a) * towerSpacingSum L (m - (i : ℕ)) (L * η') ≤
            s' + Cs * (2 * a) *
              towerSpacingSum L (m + 1 - ((Fin.castSucc i : Fin (m + 1 + 1)) : ℕ)) η' :=
          le_of_eq (by rw [hm, towerSpacingSum_succ]; ring)
        rw [levelGaugeAverage_succ_castSucc, levelGaugeAverage_succ_castSucc,
          levelField_succ_castSucc, e₁]
        exact ⟨hIHg, hIHv.mono e₂⟩
  -- the smallness along the tower at the print's scale
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hS1 : towerSpacingSum L k η ≤ 1 := by
    refine (towerSpacingSum_le hL k hη0).trans ?_
    rw [div_le_one (by linarith)]
    linarith
  intro j
  obtain ⟨hgj, hvj⟩ := key k U u' u₁ (fun y ↦ u' y * u₁ y) η a a b (fun _ ↦ rfl) hη0 hη1 ha0
    ha0 hb0
    (by
      have := mul_le_of_le_one_right hκ0 hS1
      linarith)
    (by
      have := mul_le_of_le_one_right (mul_nonneg hCs' (mul_nonneg zero_le_two ha0)) hS1
      have e : σ * a = a + Cs * (2 * a) := by rw [hσ]; ring
      rw [e]
      linarith)
    (by
      have h₁ : Real.exp (κb * towerSpacingSum L k η) ≤ Real.exp κb := by
        gcongr
        exact mul_le_of_le_one_right hκb' hS1
      calc b * Real.exp (κb * towerSpacingSum L k η) ≤ b * Real.exp κb :=
            mul_le_mul_of_nonneg_left h₁ hb0
        _ = B * b := by rw [hB, mul_comm])
    hp hW hv hu₁ hcl j
  have hS0 := towerSpacingSum_nonneg L (k - (j : ℕ)) hη0
  have hκC : κ ≤ C * (4 + (2 + σ) * B) * a * (a + b + α) := by
    have h0 : 0 ≤ C * a * ((2 + σ) * B * a + 4 * b + 2 * α + (2 + σ) * B * α) := by positivity
    rw [hκ]
    linear_combination h0
  have hle : (L : ℝ) ^ (k - (j : ℕ)) * η * (a + κ * towerSpacingSum L (k - (j : ℕ)) η) ≤
      (L : ℝ) ^ (k - (j : ℕ)) * η * (a + C * (4 + (2 + σ) * B) * a * (a + b + α) *
        towerSpacingSum L (k - (j : ℕ)) η) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hκC hS0))
      (by positivity)
  have hlev : a + Cs * (2 * a) * towerSpacingSum L (k - (j : ℕ)) η =
      a + 2 * Cs * a * towerSpacingSum L (k - (j : ℕ)) η := by ring
  exact ⟨fun c ↦ ⟨(hgj c).1.trans hle, (hgj c).2.trans hle⟩, hvj.mono hlev.le⟩

end Tower

end LatticeGauge
