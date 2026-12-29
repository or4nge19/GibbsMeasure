/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductUnitary
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionTowerScaled
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductStep

/-!
# One step of the tower of CMP 98 Proposition 10 at a gauge `u₁` that is not the unit

T. Bałaban, CMP 98 (1985), §F, (178)–(179) (p. 45 of the print) and (199)–(202) (p. 49 of the
print), read as images: for `u′` regular in the sense (176)–(177) and `u₁` in the class (166)–(167),
the first average `ũ′ = (R₀u′u₁)‾ ((R₀u₁)‾)⁻¹` is again regular at the averaged field, with the
bounds (201)–(202) (`exists_gaugeTowerStep_mul`).

The proof composes, at one block: the carrier's step at `v₁ = 1` at a rescaled threshold
(`exists_gaugeTowerStep_scaled`), which bounds the average of `u′`; the comparison (182)–(184)
(`exists_norm_gaugeTransformAverage_inv_mul_mul_inv_sub_one_le`), which writes
`ũ′ = (R₀u′)‾ D` with `‖D − 1‖ ≤ C c₃ c₄`; the bounds of the logarithms of the relative transports
of `u′` (`gaugeTowerStep_drift_le`) and of `u₁` (the class); the unitarity of the average of `u₁`
(`coe_gaugeTransformAverage_mem_unitary`), which also bounds `u₁` at the centres; and the product
with a factor near `1` (`gaugeGradientLE_mul_and_gaugeValueLE_mul`). All the hypotheses of the
comparison are discharged inside.

**Weaker than the print, said first.** The second-order coefficient `κ` of the gradient is a
constant of the carrier's step where the print has `C₄′ L² (α₀ α₄ + α₃′ α₄′ + α₄²)` ((199),
(201)); the values grow by `κ_s η a` where the print has `C₅′ α₄ L η` ((202)); the background is
small through its plaquettes (`η² b`), not through (52); `u₁` is asked to be unitary-valued (in
the print `G`-valued).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

variable (A) in
/-- WEAKER THAN THE PRINT, said first: the second-order coefficient `κ` of the gradient is a
constant of the carrier's step where the print has `C₄′ L² (α₀ α₄ + α₃′ α₄′ + α₄²)` ((199),
(201), p. 49 of the print); the values grow by `κ_s η a` where the print has `C₅′ α₄ L η` ((202));
the background is small through its plaquettes, not through (52); `u₁` is unitary-valued.

**The first step of CMP 98 Proposition 10 at `u₁ ≠ 1`** ((178)–(179), (201)–(202)): there are
`a₂, s₂, b₂, α₀ > 0`, `0 ≤ κ ≤ a₂ / 2` and `κ_s ≥ 0` with `κ_s a₂ ≤ s₂ / 4`, depending on `d`, `L`
and the algebra only, such that for every choice of contours, every volume with
`2 (2 (d + 1) L + 1) ≤ L N` and every spacing with `L η ≤ 1`: if the plaquettes of the unitary
field `U` are within `η² b` of `1` (`b ≤ b₂`), the gauge gradient of `u′` is at most `η a`
(`a ≤ a₂`) and its values within `s ≤ s₂` of `1` (CMP 98 (176)–(177)), and `u₁` is unitary with
relative transports from the block centres within `α L η` of `1` (`α ≤ α₀`; the finest level of
(167)), then `ũ′ = (R₀u′u₁)‾ ((R₀u₁)‾)⁻¹` has gauge gradient at most `L η (a + κ η)` at the
averaged field, values within `s + κ_s η a` of `1`, and the average of `u₁` is unitary. BINDERS:
`a₂, s₂, b₂, α₀, κ, κ_s` before the contours, the volume, the fields, `η`, `a`, `s`, `b`, `α`. -/
theorem exists_gaugeTowerStep_mul (L : ℕ) [NeZero L] :
    ∃ a₂ > 0, ∃ s₂ > 0, ∃ b₂ > 0, ∃ α₀ > 0, ∃ κ ≥ 0, κ ≤ a₂ / 2 ∧ ∃ κs ≥ 0,
      κs * a₂ ≤ s₂ / 4 ∧
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
        (v' v₁ : (ι → ZMod (L * N)) → Aˣ) (η a s b α : ℝ),
        2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N → 0 ≤ η → L * η ≤ 1 → 0 ≤ a → a ≤ a₂ →
        0 ≤ s → s ≤ s₂ → 0 ≤ b → b ≤ b₂ → 0 ≤ α → α ≤ α₀ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) v' (η * a) → GaugeValueLE v' s →
        (∀ x, ((v₁ x : Aˣ) : A) ∈ unitary A) →
        (∀ z : ι → ZMod N, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v₁ (torusBlockCenter L N z) Γ :
            Aˣ) : A) - 1‖ ≤ α * (L * η)) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ torusBlockAverageMap L N U)
          (fun z ↦ gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
            (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹) (L * η * (a + κ * η)) ∧
        GaugeValueLE (fun z ↦ gaugeTransformAverage F L N (Unitary.toUnits ∘ U)
            (fun x ↦ v' x * v₁ x) z * (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹)
          (s + κs * η * a) ∧
        ∀ z, ((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z : Aˣ) : A) ∈ unitary A := by
  obtain ⟨ρl, hρl, -, hlog, a₀, ha₀, s₀, hs₀, -, b₀, hb₀, κ₀, hκ₀, hκ₀a, κs₀, hκs₀, -, _κd, -,
    hstep⟩ := exists_gaugeTowerStep_scaled (ι := ι) A L
  obtain ⟨ρ3, hρ3, C3, hC3, H3⟩ :=
    exists_norm_gaugeTransformAverage_inv_mul_mul_inv_sub_one_le (ι := ι) A
  obtain ⟨ρu, hρu, -, hu⟩ := exists_ball_localLog_unitary A
  have hρl' : 0 < ρl := hρl
  have ha₀' : 0 < a₀ := ha₀
  have hb₀' : 0 < b₀ := hb₀
  have hκ₀' : 0 ≤ κ₀ := hκ₀
  have hκs₀' : 0 ≤ κs₀ := hκs₀
  have hρ3' : 0 < ρ3 := hρ3
  have hC30 : 0 ≤ C3 := hC3
  have hρu' : 0 < ρu := hρu
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ,
      C₁ = ((Fintype.card ι * L + L : ℕ) : ℝ) + 4 ^ (Fintype.card ι * L + L) := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨Cv, hCv⟩ : ∃ Cv : ℝ, Cv = 2 / ρl := ⟨_, rfl⟩
  have hCv0 : 0 < Cv := by rw [hCv]; positivity
  obtain ⟨s₂, hs₂⟩ : ∃ s₂ : ℝ, s₂ = min s₀ (1 / 2) := ⟨_, rfl⟩
  have hs₂0 : 0 < s₂ := by rw [hs₂]; exact lt_min hs₀ (by norm_num)
  have hs₂s : s₂ ≤ s₀ := by rw [hs₂]; exact min_le_left _ _
  have hs₂h : s₂ ≤ 1 / 2 := by rw [hs₂]; exact min_le_right _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C3 * Cv ^ 2 * C₁ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- the threshold `a₂`
  obtain ⟨Ma, hMa⟩ : ∃ Ma : ℝ, Ma = 1 / (a₀ / 2) + 1 / (1 / 2) + C₁ / (ρl / 2) + Cv * C₁ / 1 +
      Cv * C₁ / ρ3 + κs₀ / (s₂ / 8) + κs₀ / (1 / 2) := ⟨_, rfl⟩
  have t₁ : 0 < 1 / (a₀ / 2) := by positivity
  have t₂ : 0 ≤ 1 / (1 / 2 : ℝ) := by positivity
  have t₃ : 0 ≤ C₁ / (ρl / 2) := by positivity
  have t₄ : 0 ≤ Cv * C₁ / 1 := by positivity
  have t₅ : 0 ≤ Cv * C₁ / ρ3 := by positivity
  have t₆ : 0 ≤ κs₀ / (s₂ / 8) := by positivity
  have t₇ : 0 ≤ κs₀ / (1 / 2) := by positivity
  have hMa0 : 0 < Ma := by rw [hMa]; linarith
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = Ma⁻¹ := ⟨_, rfl⟩
  have ha₂0 : 0 < a₂ := by rw [ha₂]; exact inv_pos.2 hMa0
  have hMa_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Ma) : c * a₂ ≤ t := by
    rw [ha₂]; exact mul_inv_le_of_div_le ht hMa0 hc
  have ha₂a : 1 * a₂ ≤ a₀ / 2 := hMa_le (by positivity) (by rw [hMa]; linarith)
  have ha₂h : 1 * a₂ ≤ 1 / 2 := hMa_le (by norm_num) (by rw [hMa]; linarith)
  have ha₂l : C₁ * a₂ ≤ ρl / 2 := hMa_le (by positivity) (by rw [hMa]; linarith)
  have ha₂v : Cv * C₁ * a₂ ≤ 1 := hMa_le one_pos (by rw [hMa]; linarith)
  have ha₂3 : Cv * C₁ * a₂ ≤ ρ3 := hMa_le hρ3' (by rw [hMa]; linarith)
  have ha₂s : κs₀ * a₂ ≤ s₂ / 8 := hMa_le (by positivity) (by rw [hMa]; linarith)
  have ha₂s' : κs₀ * a₂ ≤ 1 / 2 := hMa_le (by norm_num) (by rw [hMa]; linarith)
  rw [one_mul] at ha₂a ha₂h
  have ha₂1 : a₂ ≤ 1 := by linarith
  -- the rescaling factor `λ = a₂ / a₀`
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = a₂ * a₀⁻¹ := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlamdef]; exact mul_pos ha₂0 (inv_pos.2 ha₀')
  have hlama : lam * a₀ = a₂ := by rw [hlamdef, mul_assoc, inv_mul_cancel₀ ha₀'.ne', mul_one]
  have hlamh : lam ≤ 1 / 2 := by
    calc lam = a₂ * a₀⁻¹ := hlamdef
      _ ≤ a₀ / 2 * a₀⁻¹ := mul_le_mul_of_nonneg_right ha₂a (inv_nonneg.2 ha₀'.le)
      _ = 1 / 2 * (a₀ * a₀⁻¹) := by ring
      _ = 1 / 2 := by rw [mul_inv_cancel₀ ha₀'.ne', mul_one]
  have hκl : κ₀ * lam ^ 2 ≤ a₂ / 4 := by
    have h1 : κ₀ * lam ^ 2 ≤ a₀ / 2 * lam ^ 2 := mul_le_mul_of_nonneg_right hκ₀a (sq_nonneg _)
    have h2 : a₀ / 2 * lam ^ 2 = a₂ * lam / 2 := by rw [← hlama]; ring
    have h3 : a₂ * lam ≤ a₂ * (1 / 2) := mul_le_mul_of_nonneg_left hlamh ha₂0.le
    linarith
  -- the bound `α₀` of the class
  obtain ⟨Mα, hMα⟩ : ∃ Mα : ℝ, Mα = 1 / (ρl / 2) + 1 / (ρu / 2) + Cv / ρ3 + 48 * K / 1 +
      K / (s₂ / 32) := ⟨_, rfl⟩
  have q₁ : 0 < 1 / (ρl / 2) := by positivity
  have q₂ : 0 ≤ 1 / (ρu / 2) := by positivity
  have q₃ : 0 ≤ Cv / ρ3 := by positivity
  have q₄ : 0 ≤ 48 * K / 1 := by positivity
  have q₅ : 0 ≤ K / (s₂ / 32) := by positivity
  have hMα0 : 0 < Mα := by rw [hMα]; linarith
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = Mα⁻¹ := ⟨_, rfl⟩
  have hα₀0 : 0 < α₀ := by rw [hα₀]; exact inv_pos.2 hMα0
  have hMα_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Mα) : c * α₀ ≤ t := by
    rw [hα₀]; exact mul_inv_le_of_div_le ht hMα0 hc
  have hα₀l : 1 * α₀ ≤ ρl / 2 := hMα_le (by positivity) (by rw [hMα]; linarith)
  have hα₀u : 1 * α₀ ≤ ρu / 2 := hMα_le (by positivity) (by rw [hMα]; linarith)
  have hα₀3 : Cv * α₀ ≤ ρ3 := hMα_le hρ3' (by rw [hMα]; linarith)
  have hα₀K : 48 * K * α₀ ≤ 1 := hMα_le one_pos (by rw [hMα]; linarith)
  have hα₀s : K * α₀ ≤ s₂ / 32 := hMα_le (by positivity) (by rw [hMα]; linarith)
  rw [one_mul] at hα₀l hα₀u
  -- the new constants
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = κ₀ * lam ^ 2 + 12 * K * α₀ * a₂ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκa : κ ≤ a₂ / 2 := by
    have h := mul_le_mul_of_nonneg_right hα₀K ha₂0.le
    rw [hκ]
    linear_combination hκl + (1 / 4) * h
  obtain ⟨κs, hκs⟩ : ∃ κs : ℝ, κs = κs₀ + 4 * K * α₀ := ⟨_, rfl⟩
  have hκs0 : 0 ≤ κs := by rw [hκs]; positivity
  have hκss : κs * a₂ ≤ s₂ / 4 := by
    have t : K * α₀ * a₂ ≤ K * α₀ := mul_le_of_le_one_right (by positivity) ha₂1
    rw [hκs]
    linear_combination ha₂s + 4 * t + 4 * hα₀s
  refine ⟨a₂, ha₂0, s₂, hs₂0, lam ^ 2 * b₀, mul_pos (pow_pos hlam0 2) hb₀', α₀, hα₀0, κ, hκ0,
    hκa, κs, hκs0, hκss, ?_⟩
  intro F hF N _ U v' v₁ η a s b α hN hη0 hLη ha0 ha hs0 hs hb0 hb hα0 hα hp hW hv hv₁ htr₁
  have hη1 : η ≤ 1 := (le_mul_of_one_le_left hη0 hL1).trans hLη
  have ha1 : a ≤ 1 := ha.trans ha₂1
  have hηa : η * a ≤ a₂ := (mul_le_mul hη1 ha ha0 zero_le_one).trans_eq (one_mul a₂)
  -- the average of `u′`: the carrier's step at the threshold `a₂ = λ a₀`
  obtain ⟨hg, hval, -, -⟩ := hstep lam hlam0 (by linarith) F hF N U v' η a s b hN hη0 hη1 ha0
    (by rw [hlama]; exact ha) hs0 (hs.trans hs₂s) hb0 hb hp hW hv
  -- the relative transports of `u′` and of `u₁`
  obtain ⟨hrel', -⟩ := gaugeTowerStep_drift_le (fun x hx ↦ (hlog x hx).2) hρl' hC₁ hCv ha₂1 ha₂l
    ha₂v hF (Unitary.toUnits ∘ U) (norm_toUnits_le_one U) v' hη0 hη1 ha0 ha hW
  have hC₁a : C₁ * (η * a) ≤ C₁ * a₂ := mul_le_mul_of_nonneg_left hηa hC₁0.le
  have hαL : α * (L * η) ≤ α₀ := (mul_le_of_le_one_right hα0 hLη).trans hα
  have hc₄0 : 0 ≤ Cv * (C₁ * (η * a)) := by positivity
  have hc₃0 : 0 ≤ Cv * (α * (L * η)) := by positivity
  have hc₄ρ : Cv * (C₁ * (η * a)) ≤ ρ3 :=
    (mul_le_mul_of_nonneg_left hC₁a hCv0.le).trans (by rw [← mul_assoc]; exact ha₂3)
  have hc₃ρ : Cv * (α * (L * η)) ≤ ρ3 := (mul_le_mul_of_nonneg_left hαL hCv0.le).trans hα₀3
  have hv₁i (x : ι → ZMod (L * N)) : (((v₁ x)⁻¹ : Aˣ) : A) ∈ unitary A := by
    rw [Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem (hv₁ x))]
    exact Unitary.star_mem (hv₁ x)
  -- the comparison (184): `ũ′ = (R₀u′)‾ D`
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
          (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ < ρl := by linarith
      obtain ⟨he, hn'⟩ := hlog _ hlt
      refine ⟨he, hn'.trans ?_⟩
      rw [← hCv]
      exact mul_le_mul_of_nonneg_left h hCv0.le
    · have h := htr₁ z n hn Γ hΓ
      have hlt : ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v₁
          (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ < ρl := by linarith
      obtain ⟨he, hn'⟩ := hlog _ hlt
      refine ⟨he, hn'.trans ?_⟩
      rw [← hCv]
      exact mul_le_mul_of_nonneg_left h hCv0.le
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = K * (L * η) * α * η * a := ⟨_, rfl⟩
  have hδe : C3 * (Cv * (α * (L * η))) * (Cv * (C₁ * (η * a))) = δ := by rw [hδ, hK]; ring
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδg : δ ≤ K * (L * η) * α₀ * η * a₂ := by rw [hδ]; gcongr
  have hδv : δ ≤ K * α₀ * η * a := by
    rw [hδ]
    calc K * (L * η) * α * η * a ≤ K * 1 * α₀ * η * a := by gcongr
      _ = K * α₀ * η * a := by ring
  have hδ48 : δ ≤ 1 / 48 := by
    have h1 : K * α₀ * η * a ≤ K * α₀ * 1 * 1 := by gcongr
    linear_combination hδv + h1 + (1 / 48) * hα₀K
  have hDv : GaugeValueLE (fun z ↦ (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v' z)⁻¹ *
      gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
      (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹) (2 * δ) := by
    intro z
    have h := (hD z).trans_eq hδe
    have hh : δ ≤ 1 / 2 := by linarith
    have hq : δ * δ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hh hδ0
    refine ⟨h.trans (by linarith), (norm_units_inv_sub_one_le_of_le h hh).trans ?_⟩
    linear_combination 2 * hq
  -- the product with the factor `D`
  have hg1 : L * η * (a + κ₀ * lam ^ 2 * η) ≤ 1 := by
    have h1 : κ₀ * lam ^ 2 * η ≤ κ₀ * lam ^ 2 := mul_le_of_le_one_right (by positivity) hη1
    have h2 : a + κ₀ * lam ^ 2 * η ≤ 1 := by linarith
    exact (mul_le_mul hLη h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hsw1 : s + κs₀ * η * a ≤ 1 := by
    have h1 : κs₀ * η * a ≤ κs₀ * a₂ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hηa hκs₀'
    linarith
  have hd1 : 2 * δ ≤ 1 := by linarith
  obtain ⟨hgrad, hvals⟩ := gaugeGradientLE_mul_and_gaugeValueLE_mul
    (norm_toUnits_le_one (torusBlockAverageMap L N U)) hg hval hDv hg1 hsw1 hd1
  have hfun : (fun z ↦ gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
      (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹) =
      fun z ↦ gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v' z *
        ((gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v' z)⁻¹ *
          gaugeTransformAverage F L N (Unitary.toUnits ∘ U) (fun x ↦ v' x * v₁ x) z *
          (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v₁ z)⁻¹) :=
    funext fun z ↦ by group
  have hfin : (L : ℝ) * η * (a + κ₀ * lam ^ 2 * η) + 6 * (2 * δ) ≤ L * η * (a + κ * η) := by
    rw [hκ]
    linear_combination 12 * hδg
  have hfinv : s + κs₀ * η * a + 2 * (2 * δ) ≤ s + κs * η * a := by
    rw [hκs]
    linear_combination 4 * hδv
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · rw [hfun]
    exact fun c ↦ ⟨(hgrad c).1.trans hfin, (hgrad c).2.trans hfin⟩
  · rw [hfun]
    exact hvals.mono hfinv
  · refine coe_gaugeTransformAverage_mem_unitary (F := F) (V := Unitary.toUnits ∘ U) hu
      (fun l ↦ (U l).prop) hv₁ z fun n hn Γ hΓ ↦ ?_
    have h := htr₁ z n hn Γ hΓ
    linarith

end LatticeGauge
