/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductStep
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionTowerScaled

/-!
# The linear term of one step of the average of a product: CMP 98 (209)–(211)

T. Bałaban, CMP 98 (1985), §F, (207)–(214), p. 50 of the print (read as an image): for
`v′ = e^{iλ}` with `|λ| < α₄`, `|D λ| < α₄` (207), "From (184), (187), we have" (209) for the
first average `ṽ′ = (R₀v′u₁)‾ ((R₀u₁)‾)⁻¹` of CMP 98 (178), "By definition of A" (210), "hence"
(211):

  `(1/i) log ṽ′(y) = Σ_{x ∈ B(y)} L^{-d} (R_{0,y} λ)(x) + O(α₄ L α₄′ + L² α₃′ α₄′ + L² α₄′²)`.

* `gaugeTowerLog_one_apply`, `iterGaugeAverageLinear_one_apply`: the tower of depth one is the
  one-step average and its linear part is `q` (by definition).
* `exists_norm_localLog_gaugeTransformAverage_expGauge_sub_gaugeAverageLinear_le`: (211) at
  `u₁ = 1`, the carrier's (213)–(214) (`exists_gaugeTowerLog_remainder`) at depth one and centre
  `0`, written on the one-step average: `−i log (R₀e^{iλ})‾(z) − (q λ)(z)` is at most `C (L η) a²`.
* `exists_norm_localLog_gaugeTransformAverage_mul_inv_sub_gaugeAverageLinear_le`: (211) at a
  unitary gauge `u₁` that need not be `1`: `−i log ṽ′(y)` is the linear average of `λ`
  (`gaugeAverageLinear`, the `q` of CMP 98 (211)) up to `C (L η) a (a + α η)`.

The proof composes the carrier's remainder of the logarithm of the average at `u₁ = 1`
(`exists_gaugeTowerLog_remainder` at one step, with its linear part
`hasFDerivAt_gaugeTowerLog_zero`), the comparison (182)–(184)
(`exists_norm_gaugeTransformAverage_inv_mul_mul_inv_sub_one_le`), which writes
`ṽ′ = (R₀v′)‾ D` with `‖D − 1‖ ≤ C c₃ c₄`, the bounds of the relative transports of `e^{iλ}`
(`gaugeGradientLE_expGauge`, `gaugeTowerStep_drift_le`), and the Lipschitz bound of the logarithm
near `1` (`norm_localLog_sub_localLog_le`).

**Weaker than the print, said first.** One step: the composition (212)–(214) along the tower is
not here; the background is small through its plaquettes (`η² b`), not through (52); `u₁` is
unitary-valued (in the print `G`-valued) with its relative transports from the block centres within
`α L η` of `1` (the finest level of (167)); the constant `C` is existential. The error
`C (L η) a (a + α η)` is the print's order at `α′ = α η`: `α₄ L α₄′ = L η a²` contains
`L² α₄′² ≤ L η a²` (`L η ≤ 1`), and `L η² α a ≤ L² α₃′ α₄′`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L : ℕ} [NeZero L]

variable (A) in
/-- **The logarithm of the tower of depth one** (CMP 98 (208) at one step): `Q′_1(λ)(z)` is
`−i log` of the one-step average of `e^{iλ}`. -/
theorem gaugeTowerLog_one_apply (F : (ι → ℤ) → Finset (List (ι × Bool))) (N : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (ω : (ι → ZMod (L * N)) → A)
    (z : ι → ZMod N) :
    gaugeTowerLog A F L N 1 U ω z = -(I • localLog ℂ A ((gaugeTransformAverage F L N
      (Unitary.toUnits ∘ U) (expGaugeC ω) z : Aˣ) : A)) :=
  rfl

variable (A) in
/-- **The linear average of the tower of depth one** (CMP 98 (211)–(212) at one step): `Q′_1(U)`
is the linear average `q(U)` of one step. -/
theorem iterGaugeAverageLinear_one_apply (F : (ι → ℤ) → Finset (List (ι × Bool))) (N : ℕ)
    [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (ω : (ι → ZMod (L * N)) → A) :
    iterGaugeAverageLinear A F L N 1 U ω = gaugeAverageLinear F L N (Unitary.toUnits ∘ U) ω :=
  rfl

variable (A L) in
/-- WEAKER THAN THE PRINT, said first: `u₁ = 1`; the background is small through its plaquettes
(`η² b₀`), not through (52); `C₀` existential.

**CMP 98 (211) at `u₁ = 1`, one step** (p. 50 of the print, read as an image): for `L ≥ 2` there
are `r > 0`, `C₀ ≥ 0` and `b₀ > 0`, depending on `d`, `L` and the algebra only, such that for every
choice of contours, every volume with `2 ((2 d + 3) L + 1) ≤ L N` and every spacing `η > 0` with
`L η ≤ 1`: if the plaquettes of the unitary field `U` are within `η² b₀` of `1` and the generator
`λ` has `‖λ(x)‖ ≤ a` and `‖(D_U λ)(l)‖ ≤ a η` with `0 ≤ a ≤ r` (the print's (207)), then at every
coarse site `z`, `‖−i log (R₀e^{iλ})‾(z) − (q(U) λ)(z)‖ ≤ C₀ (L η) a²`, `q = gaugeAverageLinear`.
This is `exists_gaugeTowerLog_remainder` at depth one and centre `0` (where `Q′_1(0) = 0` and the
linear part is `q`, `hasFDerivAt_gaugeTowerLog_zero`), written on the one-step average.
BINDERS: `r`, `C₀`, `b₀` before the contours, the volume, the fields, `η`, `a`. -/
theorem exists_norm_localLog_gaugeTransformAverage_expGauge_sub_gaugeAverageLinear_le
    (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C₀ ≥ 0, ∃ b₀ > 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
        (ω : (ι → ZMod (L * N)) → A) (η a : ℝ),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 < η → L * η ≤ 1 → 0 ≤ a → a ≤ r →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b₀) →
        (∀ x, ‖ω x‖ ≤ a) → (∀ l, ‖covariantDiffC (Pi.single · 1) U ω l‖ ≤ a * η) →
        ∀ z, ‖-(I • localLog ℂ A ((gaugeTransformAverage F L N (Unitary.toUnits ∘ U)
            (expGaugeC ω) z : Aˣ) : A)) - gaugeAverageLinear F L N (Unitary.toUnits ∘ U) ω z‖ ≤
          C₀ * (L * η) * a ^ 2 := by
  obtain ⟨r, hr, C₀, hC₀, b₀, hb₀, HR⟩ := exists_gaugeTowerLog_remainder (ι := ι) A L hL
  refine ⟨r, hr, C₀, hC₀, b₀, hb₀, ?_⟩
  intro F hF N _ U ω η a hN hη hLη ha0 har hp hω hD z
  have hσ1 : (L : ℝ) ^ 1 * η ≤ 1 := by rw [pow_one]; exact hLη
  obtain ⟨-, -, h3⟩ := HR F hF N 1 U η hη hN hσ1 hp (ScaledSup.ofFun _ 0)
    (ScaledSup.ofFun _ ω)
    ((GaugeScaledNorm.norm_le_iff hr.le).2
      ⟨fun x ↦ by rw [ScaledSup.toFun_ofFun, Pi.zero_apply, norm_zero]; exact hr.le,
        fun l ↦ by
          rw [ScaledSup.toFun_ofFun, map_zero, Pi.zero_apply, norm_zero]
          exact mul_nonneg hr.le hη.le⟩)
    (le_trans ((GaugeScaledNorm.norm_le_iff ha0).2 ⟨fun x ↦ hω x, fun l ↦ hD l⟩) har)
  have hQ0 : gaugeTowerLog A F L N 1 U 0 = 0 := by
    have h1 : iterGaugeTransformAverage A F L N 1 U (expGaugeC 0) = 1 := by
      rw [expGauge_zero]
      exact iterGaugeTransformAverage_one 1 U
    funext z'
    simp only [gaugeTowerLog, h1, Pi.one_apply, Units.val_one, (localLog_spec ℂ A).2.1,
      smul_zero, neg_zero, Pi.zero_apply]
  have hfd : fderiv ℂ (gaugeTowerLog A F L N 1 U) 0 = iterGaugeAverageLinear A F L N 1 U :=
    (hasFDerivAt_gaugeTowerLog_zero (L := L) (N := N) hF 1 U).fderiv
  have h := h3 z
  simp only [ScaledSup.toFun_ofFun, zero_add, hQ0, sub_zero, hfd, Pi.sub_apply] at h
  refine h.trans ?_
  rw [pow_one]
  gcongr
  exact (GaugeScaledNorm.norm_le_iff ha0).2 ⟨fun x ↦ hω x, fun l ↦ hD l⟩

variable (A L) in
/-- WEAKER THAN THE PRINT, said first: one step (the composition (212)–(214) along the tower is
not here); the background is small through its plaquettes (`η² b`), not through (52); `u₁ = v₁`
is unitary-valued (in the print `G`-valued) with its relative transports from the block centres
within `α L η` of `1` (the finest level of (167)); `C` existential.

**CMP 98 (209)–(211) at `u₁ ≠ 1`** (p. 50 of the print, read as an image): for `L ≥ 2` there
are `a₁, b₁, α₁ > 0` and `C ≥ 0`, depending on `d`, `L` and the algebra only, such that for every
choice of contours, every volume with `2 ((2 d + 3) L + 1) ≤ L N` and every spacing `η > 0` with
`L η ≤ 1`: if the plaquettes of the unitary field `U` are within `η² b` of `1` (`b ≤ b₁`), the
generator `λ` has `‖λ(x)‖ ≤ a` and `‖(D_U λ)(l)‖ ≤ a η` (`a ≤ a₁`; the print's (207)), and `v₁`
is unitary with relative transports from the block centres within `α L η` of `1` (`α ≤ α₁`),
then at every coarse site `z` the first average `ṽ′ = (R₀ e^{iλ} v₁)‾ ((R₀v₁)‾)⁻¹` (CMP 98 (178))
has `‖−i log ṽ′(z) − (q(U) λ)(z)‖ ≤ C (L η) a (a + α η)`, `q = gaugeAverageLinear` the linear
average of (211). BINDERS: `a₁`, `b₁`, `α₁`, `C` before the contours, the volume, the fields, `η`,
`a`, `b`, `α`. -/
theorem exists_norm_localLog_gaugeTransformAverage_mul_inv_sub_gaugeAverageLinear_le
    (hL : 2 ≤ L) :
    ∃ a₁ > 0, ∃ b₁ > 0, ∃ α₁ > 0, ∃ C ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
        (v₁ : (ι → ZMod (L * N)) → Aˣ) (ω : (ι → ZMod (L * N)) → A) (η a b α : ℝ),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 < η → L * η ≤ 1 → 0 ≤ a →
        a ≤ a₁ → 0 ≤ b → b ≤ b₁ → 0 ≤ α → α ≤ α₁ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        (∀ x, ‖ω x‖ ≤ a) → (∀ l, ‖covariantDiffC (Pi.single · 1) U ω l‖ ≤ a * η) →
        (∀ x, ((v₁ x : Aˣ) : A) ∈ unitary A) →
        (∀ z : ι → ZMod N, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v₁ (torusBlockCenter L N z) Γ :
            Aˣ) : A) - 1‖ ≤ α * (L * η)) →
        ∀ z, ‖-(I • localLog ℂ A ((gaugeTransformAverage F L N (Unitary.toUnits ∘ U)
              (fun x ↦ expGaugeC ω x * v₁ x) z *
            (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹ : Aˣ) : A)) -
            gaugeAverageLinear F L N (Unitary.toUnits ∘ U) ω z‖ ≤
          C * (L * η) * a * (a + α * η) := by
  obtain ⟨r, hr, C₀, hC₀, b₀, hb₀, HA⟩ :=
    exists_norm_localLog_gaugeTransformAverage_expGauge_sub_gaugeAverageLinear_le (ι := ι) A L hL
  obtain ⟨ρl, hρl, hlogan, hlog, -⟩ := exists_gaugeTowerStep_scaled (ι := ι) A L
  obtain ⟨ρ3, hρ3, C3, hC3, H3⟩ :=
    exists_norm_gaugeTransformAverage_inv_mul_mul_inv_sub_one_le (ι := ι) A
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ,
      C₁ = ((Fintype.card ι * L + L : ℕ) : ℝ) + 4 ^ (Fintype.card ι * L + L) := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨Cv, hCv⟩ : ∃ Cv : ℝ, Cv = 2 / ρl := ⟨_, rfl⟩
  have hCv0 : 0 < Cv := by rw [hCv]; positivity
  obtain ⟨E5, hE5⟩ : ∃ E5 : ℝ, E5 = Real.exp 5 := ⟨_, rfl⟩
  have hE50 : 0 < E5 := by rw [hE5]; exact Real.exp_pos 5
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C3 * Cv ^ 2 * C₁ * E5 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 + 6 * Cv * C₁ * E5 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  -- the threshold `a₁`
  obtain ⟨Ma, hMa⟩ : ∃ Ma : ℝ, Ma = 1 / r + 1 / 1 + E5 / 1 + C₁ * E5 / (ρl / 2) +
      Cv * C₁ * E5 / 1 + Cv * C₁ * E5 / ρ3 + σ / (ρl / 8) + σ / 1 + K / (ρl / 8) + K / 1 :=
    ⟨_, rfl⟩
  have t₁ : 0 < 1 / r := by positivity
  have t₂ : 0 ≤ (1 : ℝ) / 1 := by norm_num
  have t₃ : 0 ≤ E5 / 1 := by positivity
  have t₄ : 0 ≤ C₁ * E5 / (ρl / 2) := by positivity
  have t₅ : 0 ≤ Cv * C₁ * E5 / 1 := by positivity
  have t₆ : 0 ≤ Cv * C₁ * E5 / ρ3 := by positivity
  have t₇ : 0 ≤ σ / (ρl / 8) := by positivity
  have t₈ : 0 ≤ σ / 1 := by positivity
  have t₉ : 0 ≤ K / (ρl / 8) := by positivity
  have t₁₀ : 0 ≤ K / 1 := by positivity
  have hMa0 : 0 < Ma := by rw [hMa]; linarith
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = Ma⁻¹ := ⟨_, rfl⟩
  have ha₁0 : 0 < a₁ := by rw [ha₁]; exact inv_pos.2 hMa0
  have hMa_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Ma) : c * a₁ ≤ t := by
    rw [ha₁]; exact mul_inv_le_of_div_le ht hMa0 hc
  have h₁r : 1 * a₁ ≤ r := hMa_le hr (by rw [hMa]; linarith)
  have h₁1 : 1 * a₁ ≤ 1 := hMa_le one_pos (by rw [hMa]; linarith)
  have hE1 : E5 * a₁ ≤ 1 := hMa_le one_pos (by rw [hMa]; linarith)
  have hCE : C₁ * E5 * a₁ ≤ ρl / 2 := hMa_le (by positivity) (by rw [hMa]; linarith)
  have hCvE : Cv * C₁ * E5 * a₁ ≤ 1 := hMa_le one_pos (by rw [hMa]; linarith)
  have hCv3 : Cv * C₁ * E5 * a₁ ≤ ρ3 := hMa_le hρ3 (by rw [hMa]; linarith)
  have hσ8 : σ * a₁ ≤ ρl / 8 := hMa_le (by positivity) (by rw [hMa]; linarith)
  have hσ1 : σ * a₁ ≤ 1 := hMa_le one_pos (by rw [hMa]; linarith)
  have hK8 : K * a₁ ≤ ρl / 8 := hMa_le (by positivity) (by rw [hMa]; linarith)
  have hK1 : K * a₁ ≤ 1 := hMa_le one_pos (by rw [hMa]; linarith)
  rw [one_mul] at h₁r h₁1
  -- the threshold `α₁`
  obtain ⟨Mα, hMα⟩ : ∃ Mα : ℝ, Mα = 1 / 1 + 1 / (ρl / 2) + Cv / ρ3 := ⟨_, rfl⟩
  have w₁ : 0 ≤ (1 : ℝ) / 1 := by norm_num
  have w₂ : 0 < 1 / (ρl / 2) := by positivity
  have w₃ : 0 ≤ Cv / ρ3 := by positivity
  have hMα0 : 0 < Mα := by rw [hMα]; linarith
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ, α₁ = Mα⁻¹ := ⟨_, rfl⟩
  have hα₁0 : 0 < α₁ := by rw [hα₁]; exact inv_pos.2 hMα0
  have hMα_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Mα) : c * α₁ ≤ t := by
    rw [hα₁]; exact mul_inv_le_of_div_le ht hMα0 hc
  have hα1 : 1 * α₁ ≤ 1 := hMα_le one_pos (by rw [hMα]; linarith)
  have hαl : 1 * α₁ ≤ ρl / 2 := hMα_le (by positivity) (by rw [hMα]; linarith)
  have hαv : Cv * α₁ ≤ ρ3 := hMα_le hρ3 (by rw [hMα]; linarith)
  rw [one_mul] at hα1 hαl
  refine ⟨a₁, ha₁0, b₀, hb₀, α₁, hα₁0, C₀ + 8 * K / ρl, by positivity, ?_⟩
  intro F hF N _ U v₁ ω η a b α hN hη hLη ha0 ha hb0 hb hα0 hα hp hω hD hv₁ htr₁ z
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hη1 : η ≤ 1 := (le_mul_of_one_le_left hη.le hL1).trans hLη
  have ha1 : a ≤ 1 := ha.trans h₁1
  have hαone : α ≤ 1 := hα.trans hα1
  have hαLη : α * (L * η) ≤ α := mul_le_of_le_one_right hα0 hLη
  -- the gradient of `exp (i λ)` and the relative transports from the centres
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp (5 * a) * a := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hgE : g ≤ E5 * a := by
    rw [hg, hE5]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) ha0
  have hgrad := gaugeGradientLE_expGauge (Pi.single · 1) U hη1 hω hD
  rw [← hg] at hgrad
  obtain ⟨aD, haD⟩ : ∃ aD : ℝ, aD = E5 * a₁ := ⟨_, rfl⟩
  have haD1 : aD ≤ 1 := by rw [haD]; exact hE1
  have haDl : C₁ * aD ≤ ρl / 2 := by rw [haD, ← mul_assoc]; exact hCE
  have haDv : Cv * C₁ * aD ≤ 1 := by rw [haD, ← mul_assoc]; exact hCvE
  have hgD : g ≤ aD := hgE.trans (by rw [haD]; exact mul_le_mul_of_nonneg_left ha hE50.le)
  obtain ⟨hrel', hdrift⟩ := gaugeTowerStep_drift_le (fun x hx ↦ (hlog x hx).2) hρl hC₁ hCv
    haD1 haDl haDv hF (Unitary.toUnits ∘ U) (norm_toUnits_le_one U) (expGaugeC ω) hη.le hη1
    hg0 hgD hgrad
  -- the comparison (182)–(184)
  have hv₁i (x : ι → ZMod (L * N)) : (((v₁ x)⁻¹ : Aˣ) : A) ∈ unitary A := by
    rw [Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem (hv₁ x))]
    exact Unitary.star_mem (hv₁ x)
  have hηg : η * g ≤ g := mul_le_of_le_one_left hg0 hη1
  have hc₃0 : 0 ≤ Cv * (α * (L * η)) := by positivity
  have hc₄0 : 0 ≤ Cv * (C₁ * (η * g)) := by positivity
  have hc₃ρ : Cv * (α * (L * η)) ≤ ρ3 :=
    (mul_le_mul_of_nonneg_left (hαLη.trans hα) hCv0.le).trans hαv
  have hc₄ρ : Cv * (C₁ * (η * g)) ≤ ρ3 := by
    have h1 : C₁ * (η * g) ≤ C₁ * aD := mul_le_mul_of_nonneg_left (hηg.trans hgD) hC₁0.le
    calc Cv * (C₁ * (η * g)) ≤ Cv * (C₁ * aD) := mul_le_mul_of_nonneg_left h1 hCv0.le
      _ = Cv * C₁ * E5 * a₁ := by rw [haD]; ring
      _ ≤ ρ3 := hCv3
  have h184 := H3 hF (Unitary.toUnits ∘ U) (expGaugeC ω) v₁ z hc₃0 hc₄0 hc₃ρ hc₄ρ
    (norm_coe_unitary_le_one ⟨_, hv₁ (torusBlockCenter L N z)⟩)
    (norm_coe_unitary_le_one ⟨_, hv₁i (torusBlockCenter L N z)⟩)
    (fun n hn Γ hΓ ↦ by
      have h := hrel' z n hn Γ hΓ
      have hlt : ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) (expGaugeC ω)
          (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ < ρl := by
        have h2 : C₁ * (η * g) ≤ ρl / 2 :=
          (mul_le_mul_of_nonneg_left (hηg.trans hgD) hC₁0.le).trans haDl
        linarith
      obtain ⟨he, hn'⟩ := hlog _ hlt
      refine ⟨he, hn'.trans ?_⟩
      rw [← hCv]
      exact mul_le_mul_of_nonneg_left h hCv0.le)
    (fun n hn Γ hΓ ↦ by
      have h := htr₁ z n hn Γ hΓ
      have hlt : ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v₁
          (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ < ρl := by
        have h2 : α * (L * η) ≤ ρl / 2 := (hαLη.trans hα).trans hαl
        linarith
      obtain ⟨he, hn'⟩ := hlog _ hlt
      refine ⟨he, hn'.trans ?_⟩
      rw [← hCv]
      exact mul_le_mul_of_nonneg_left h hCv0.le)
  obtain ⟨P, hP⟩ : ∃ P : Aˣ,
      P = gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (expGaugeC ω) z := ⟨_, rfl⟩
  obtain ⟨Dz, hDz⟩ : ∃ Dz : Aˣ, Dz = P⁻¹ * gaugeTransformAverage F L N (Unitary.toUnits ∘ U)
      (fun x ↦ expGaugeC ω x * v₁ x) z *
      (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹ := ⟨_, rfl⟩
  rw [← hP, ← hDz] at h184
  have hDK : ‖((Dz : Aˣ) : A) - 1‖ ≤ K * α * (L * η) * η * a := by
    refine h184.trans ?_
    calc C3 * (Cv * (α * (L * η))) * (Cv * (C₁ * (η * g)))
        ≤ C3 * (Cv * (α * (L * η))) * (Cv * (C₁ * (η * (E5 * a)))) := by gcongr
      _ = K * α * (L * η) * η * a := by rw [hK]; ring
  have hDa : K * α * (L * η) * η * a ≤ K * a := by
    have h1 : α * (L * η) * η ≤ 1 :=
      (mul_le_mul hαLη hη1 hη.le hα0).trans (by rw [mul_one]; exact hαone)
    calc K * α * (L * η) * η * a = K * (α * (L * η) * η) * a := by ring
      _ ≤ K * 1 * a := by gcongr
      _ = K * a := by ring
  have hDc : ‖((Dz : Aˣ) : A) - 1‖ ≤ K * a := hDK.trans hDa
  -- the average of `exp (i λ)` near `1`
  have hv' : ‖((expGaugeC ω (torusBlockCenter L N z) : Aˣ) : A) - 1‖ ≤ 2 * a := by
    have h := ((gaugeValueLE_expGauge hω) (torusBlockCenter L N z)).1
    refine h.trans ?_
    have h2 := Real.abs_exp_sub_one_le (x := a) (by rw [abs_of_nonneg ha0]; exact ha1)
    rw [abs_of_nonneg ha0] at h2
    exact (le_abs_self _).trans h2
  have hdr := hdrift z
  rw [← hP] at hdr
  have hPy : ((P : Aˣ) : A) = ((expGaugeC ω (torusBlockCenter L N z) : Aˣ) : A) *
      (((expGaugeC ω (torusBlockCenter L N z))⁻¹ * P : Aˣ) : A) := by
    rw [← Units.val_mul, mul_inv_cancel_left]
  have hPc : ‖((P : Aˣ) : A) - 1‖ ≤ σ * a := by
    rw [hPy]
    refine (norm_mul_sub_one_le_of_le hv' hdr).trans ?_
    have hX : 2 * Cv * C₁ * η * g ≤ 2 * (Cv * C₁ * E5) * a := by
      have h1 : η * g ≤ E5 * a := hηg.trans hgE
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Cv * C₁)
      calc 2 * Cv * C₁ * η * g = 2 * Cv * C₁ * (η * g) := by ring
        _ ≤ 2 * Cv * C₁ * (E5 * a) := h2
        _ = 2 * (Cv * C₁ * E5) * a := by ring
    have hZ0 : 0 ≤ 2 * Cv * C₁ * η * g := by positivity
    rw [hσ]
    linarith [mul_le_of_le_one_left hZ0 ha1, hX]
  have hσa8 : σ * a ≤ ρl / 8 := (mul_le_mul_of_nonneg_left ha hσ0.le).trans hσ8
  have hσa1 : σ * a ≤ 1 := (mul_le_mul_of_nonneg_left ha hσ0.le).trans hσ1
  have hσa0 : 0 ≤ σ * a := by positivity
  have hKa8 : K * a ≤ ρl / 8 := (mul_le_mul_of_nonneg_left ha hK0).trans hK8
  have hKa1 : K * a ≤ 1 := (mul_le_mul_of_nonneg_left ha hK0).trans hK1
  have hPD : ‖((P : Aˣ) : A) * ((Dz : Aˣ) : A) - 1‖ ≤ ρl / 2 := by
    refine (norm_mul_sub_one_le_of_le hPc hDc).trans ?_
    have h1 : σ * a * (K * a) ≤ σ * a * 1 := mul_le_mul_of_nonneg_left hKa1 hσa0
    linarith
  have hP2 : ‖((P : Aˣ) : A) - 1‖ ≤ ρl / 2 := hPc.trans (hσa8.trans (by linarith))
  -- the logarithm is Lipschitz near `1`
  have hlogd := norm_localLog_sub_localLog_le hρl hlogan (fun x hx ↦ (hlog x hx).2) hPD hP2
  have hPn : ‖((P : Aˣ) : A)‖ ≤ 2 := by
    have h1n : ‖(1 : A)‖ ≤ 1 := norm_coe_unitary_le_one (1 : unitary A)
    calc ‖((P : Aˣ) : A)‖ = ‖(((P : Aˣ) : A) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖((P : Aˣ) : A) - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (hPc.trans hσa1) h1n
      _ = 2 := by norm_num
  have hlogPD : ‖localLog ℂ A (((P : Aˣ) : A) * ((Dz : Aˣ) : A)) -
      localLog ℂ A ((P : Aˣ) : A)‖ ≤ 8 * K / ρl * ((L * η) * a * (α * η)) := by
    refine hlogd.trans ?_
    have hm : ‖((P : Aˣ) : A) * ((Dz : Aˣ) : A) - ((P : Aˣ) : A)‖ ≤
        2 * (K * α * (L * η) * η * a) := by
      rw [← mul_sub_one]
      exact (norm_mul_le _ _).trans (mul_le_mul hPn hDK (norm_nonneg _) zero_le_two)
    calc 4 / ρl * ‖((P : Aˣ) : A) * ((Dz : Aˣ) : A) - ((P : Aˣ) : A)‖
        ≤ 4 / ρl * (2 * (K * α * (L * η) * η * a)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 8 * K / ρl * ((L * η) * a * (α * η)) := by ring
  -- the remainder of the logarithm of the average of `exp (i λ)` at `u₁ = 1`
  have hp' : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      η ^ 2 * b₀ := fun p ↦ (hp p).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg η))
  have hrem := HA F hF N U ω η a hN hη hLη ha0 (ha.trans h₁r) hp' hω hD z
  rw [← hP] at hrem
  -- the sum
  have hprod : gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ expGaugeC ω x * v₁ x) z *
      (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹ = P * Dz := by
    rw [hDz]
    group
  rw [hprod, Units.val_mul]
  have hsplit : -(I • localLog ℂ A (((P : Aˣ) : A) * ((Dz : Aˣ) : A))) -
      gaugeAverageLinear F L N (Unitary.toUnits ∘ U) ω z =
      -(I • (localLog ℂ A (((P : Aˣ) : A) * ((Dz : Aˣ) : A)) - localLog ℂ A ((P : Aˣ) : A))) +
        (-(I • localLog ℂ A ((P : Aˣ) : A)) -
          gaugeAverageLinear F L N (Unitary.toUnits ∘ U) ω z) := by
    rw [smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_I_smul]
  have h1 : 0 ≤ C₀ * (L * η) * a * (α * η) := by positivity
  have h2 : 0 ≤ 8 * K / ρl * (L * η) * a * a := by positivity
  calc ‖localLog ℂ A (((P : Aˣ) : A) * ((Dz : Aˣ) : A)) - localLog ℂ A ((P : Aˣ) : A)‖ +
        ‖-(I • localLog ℂ A ((P : Aˣ) : A)) -
          gaugeAverageLinear F L N (Unitary.toUnits ∘ U) ω z‖
      ≤ 8 * K / ρl * ((L * η) * a * (α * η)) + C₀ * ((L : ℝ) * η) * a ^ 2 :=
        add_le_add hlogPD hrem
    _ ≤ (C₀ + 8 * K / ρl) * (L * η) * a * (a + α * η) := by linear_combination h1 + h2

end LatticeGauge
