/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductTowerStep

/-!
# CMP 98 Proposition 10 at a gauge `u₁` that is not the unit: the tower

T. Bałaban, CMP 98 (1985), §F, Proposition 10 (p. 50 of the print) with (178)–(179) (p. 45) and
the induction (203)–(206) (p. 49), read as images: for `U₀` with small plaquettes, `u′` regular
(176)–(177) and `u₁ ∈ Λ_k(U₀, α₃)` ((166)–(167)), the averages
`ũ′ʲ = (R₀u′u₁)‾ʲ ((R₀u₁)‾ʲ)⁻¹` of every level satisfy (203)–(204), uniformly in the depth and
the volume, at the print's scale `L^k η ≤ 1` (`exists_levelGaugeAverage_mul_inv_le`).

The levels are the carrier's `levelGaugeAverage` (CMP 98 (166)–(167)); `ũ′ʲ` is the quotient of
the levels of `u′ u₁` and of `u₁`, an expression, not a new definition. The recursion (179) is
used inside the induction: the levels of `u′ u₁` below the finest are the levels of its first
average (`levelGaugeAverage_succ_castSucc`), and that average is `ũ′¹` times the average of `u₁`.
Each step is `exists_gaugeTowerStep_mul` (the hypotheses of the comparison (184) discharged inside
it); the background is carried by `exists_plaquetteTowerStep` (CMP 98 Proposition 1); the class
of `u₁` by `isGaugeAverageClass_succ_iff`; the spacings are summed by `towerSpacingSum`.

**Weaker than the print, said first.** The second-order coefficient of (203) is a constant `κ` of
the carrier's step where the print has `C₄ β`, `β = α₀ α₄ + α₃ α₄ + α₄²`; the values (204) are
bounded by `s + κ_s a₀ S`, `S` the sum of the spacings traversed, where the print has
`α₄ + 2 C₅′ α₄ Σ L^l η`; the background is small through its plaquettes where the print asks
(52); `u₁` is unitary-valued; `≤` in place of `<`; the whole torus.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L : ℕ} [NeZero L]

variable (A) in
/-- WEAKER THAN THE PRINT, said first: the second-order coefficient of (203) is a constant `κ` of
the carrier's step where the print has `C₄ β` (p. 49 of the print); the values (204) are bounded
by `s + κ_s a₀ S`, `S = towerSpacingSum`, where the print has `α₄ + 2 C₅′ α₄ Σ L^l η`; the
background is small through its plaquettes (`η² b`) where the print asks (52); `u₁` is
unitary-valued; `≤` in place of `<`; the whole torus.

**CMP 98 Proposition 10 at `u₁ ≠ 1`** (p. 50 of the print; (178)–(179), (203)–(204)): for `L ≥ 2`
there are `a₀, s₀, b₀, α₀ > 0` and `κ, κ_s, κ_b ≥ 0`, depending on `d`, `L` and the algebra only,
such that for every choice of contours, every volume with `2 ((2 d + 3) L + 1) ≤ L N`, every
depth `k` and every spacing `η` with `L^k η ≤ 1` (the print's scale): if the plaquettes of the
unitary field `U` are within `η² b` of `1` (`b ≤ b₀ e^{-κ_b}`), the gauge gradient of `u′` is at
most `η a` (`a ≤ a₀ / 2`) and its values within `s ≤ s₀ / 2` of `1` (CMP 98 (176)–(177)), and
`u₁` is unitary-valued in the class `Λ_k(U, α)` (`IsGaugeAverageClass`, CMP 98 (166)–(167),
`α ≤ α₀`), then on every level `j`, with `m = k − j` steps above it and
`S_m = towerSpacingSum L m η`, the quotient `ũ′ʲ` of the levels of `u′ u₁` and of `u₁` has gauge
gradient at most `L^m η (a + κ S_m)` at the averaged field of the level (203) and values within
`s + κ_s a₀ S_m` of `1` (204). Since `S_m ≤ L^m η / (L − 1)`, the gradient is at most
`a L^m η + κ (L^m η)² / (L − 1)`, the form of (203). BINDERS: `a₀, s₀, b₀, α₀, κ, κ_s, κ_b`
before the contours, the volume, the depth, the fields, `η`, `a`, `s`, `b`, `α`. -/
theorem exists_levelGaugeAverage_mul_inv_le (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∃ s₀ > 0, ∃ b₀ > 0, ∃ α₀ > 0, ∃ κ ≥ 0, ∃ κs ≥ 0, ∃ κb ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (u' u₁ : (ι → ZMod (towerSize L N k)) → Aˣ) (η a s b α : ℝ),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 ≤ η → (L : ℝ) ^ k * η ≤ 1 →
        0 ≤ a → a ≤ a₀ / 2 → 0 ≤ s → s ≤ s₀ / 2 → 0 ≤ b → b ≤ b₀ * Real.exp (-κb) →
        0 ≤ α → α ≤ α₀ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) u' (η * a) → GaugeValueLE u' s →
        (∀ x, ((u₁ x : Aˣ) : A) ∈ unitary A) → IsGaugeAverageClass A F L N k U u₁ α η →
        ∀ j : Fin (k + 1),
          GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ levelField A L N k U j)
            (fun x ↦ levelGaugeAverage A F L N k U (fun y ↦ u' y * u₁ y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹)
            ((L : ℝ) ^ (k - (j : ℕ)) * η * (a + κ * towerSpacingSum L (k - (j : ℕ)) η)) ∧
          GaugeValueLE (fun x ↦ levelGaugeAverage A F L N k U (fun y ↦ u' y * u₁ y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹)
            (s + κs * a₀ * towerSpacingSum L (k - (j : ℕ)) η) := by
  obtain ⟨a₂, ha₂, s₂, hs₂, b₂, hb₂, α₀, hα₀, κ, hκ, hκa, κs, hκs, hκss, hstep⟩ :=
    exists_gaugeTowerStep_mul (ι := ι) A L
  obtain ⟨b₁, hb₁, κb, hκb, hbg⟩ := exists_plaquetteTowerStep (ι := ι) A L
  refine ⟨a₂, ha₂, s₂, hs₂, min b₂ b₁, lt_min hb₂ hb₁, α₀, hα₀, κ, hκ, κs, hκs, κb, hκb, ?_⟩
  intro F hF N _ k U u' u₁ η a s b α hN hη0 hη1 ha0 ha hs0 hs hb0 hb hα0 hα hp hW hv hu₁ hcl
  have hκ' : 0 ≤ κ := hκ
  have hκs' : 0 ≤ κs := hκs
  have hκb' : 0 ≤ κb := hκb
  have ha₂' : 0 < a₂ := ha₂
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hNs (N' : ℕ) (h : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N') :
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N' := by
    have : 2 * (Fintype.card ι + 1) * L ≤ (2 * Fintype.card ι + 3) * L :=
      Nat.mul_le_mul_right _ (by omega)
    omega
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
          (s' + κs * a₂ * towerSpacingSum L (m - ((Fin.last m : Fin (m + 1)) : ℕ)) η') := by
    intro m U' w' w₁ v η' a' s' hvw hW' hv'
    have e : (fun x ↦ levelGaugeAverage A F L N m U' v (Fin.last m) x *
        (levelGaugeAverage A F L N m U' w₁ (Fin.last m) x)⁻¹) = w' := by
      funext x
      rw [levelGaugeAverage_last, levelGaugeAverage_last, hvw, mul_inv_cancel_right]
    have e₁ : (L : ℝ) ^ (m - ((Fin.last m : Fin (m + 1)) : ℕ)) * η' *
        (a' + κ * towerSpacingSum L (m - ((Fin.last m : Fin (m + 1)) : ℕ)) η') = η' * a' := by
      rw [Fin.val_last, Nat.sub_self, pow_zero, towerSpacingSum_zero]
      ring
    have e₂ : s' + κs * a₂ * towerSpacingSum L (m - ((Fin.last m : Fin (m + 1)) : ℕ)) η' =
        s' := by
      rw [Fin.val_last, Nat.sub_self, towerSpacingSum_zero]
      ring
    rw [e, e₁, e₂, levelField_last]
    exact ⟨hW', hv'⟩
  -- the induction on the depth, with `v = w′ w₁` and the smallness along the tower
  have key : ∀ (m : ℕ) (U' : LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A)
      (w' w₁ v : (ι → ZMod (towerSize L N m)) → Aˣ) (η' a' s' b' : ℝ),
      (∀ x, v x = w' x * w₁ x) → 0 ≤ η' → (L : ℝ) ^ m * η' ≤ 1 → 0 ≤ a' → 0 ≤ s' → 0 ≤ b' →
      a' + κ * towerSpacingSum L m η' ≤ a₂ → s' + κs * a₂ * towerSpacingSum L m η' ≤ s₂ →
      b' * Real.exp (κb * towerSpacingSum L m η') ≤ min b₂ b₁ →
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
          (s' + κs * a₂ * towerSpacingSum L (m - (j : ℕ)) η') := by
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
        have haa : a' ≤ a₂ := by
          have := mul_nonneg hκ' hSk
          linarith
        have hss : s' ≤ s₂ := by
          have := mul_nonneg (mul_nonneg hκs' ha₂'.le) hSk
          linarith
        have hbb : b' ≤ min b₂ b₁ :=
          (le_mul_of_one_le_right hb0' (Real.one_le_exp (mul_nonneg hκb' hSk))).trans hb'
        have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m :=
          hN.trans (Nat.mul_le_mul_left L (le_towerSize m))
        obtain ⟨hg, hvl, hu⟩ := hstep F hF (towerSize L N m) U' w' w₁ η' a' s' b' α (hNs _ hN')
          hη0' hLk ha0' haa hs0' hss hb0' (hbb.trans (min_le_left _ _)) hα0 hα hp' hW' hv' hw₁
          hctr
        have hpb := hbg (towerSize L N m) U' η' b' hN' hη0' hη1'' hb0'
          (hbb.trans (min_le_right _ _)) hp'
        obtain ⟨hIHg, hIHv⟩ := ih (torusBlockAverageMap L (towerSize L N m) U')
          (fun z ↦ gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U')
              (fun x ↦ w' x * w₁ x) z *
            (gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U') w₁ z)⁻¹)
          (gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U') w₁)
          (gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U')
            (fun x ↦ w' x * w₁ x))
          (L * η') (a' + κ * η') (s' + κs * η' * a') (b' * Real.exp (κb * η'))
          (fun x ↦ (inv_mul_cancel_right _ _).symm) (by positivity)
          (by rw [← mul_assoc, ← pow_succ]; exact hη1') (by positivity) (by positivity)
          (by positivity) (by rw [hS] at ha'; linarith)
          (by
            rw [hS] at hs'
            have : κs * η' * a' ≤ κs * a₂ * η' := by
              have := mul_le_mul_of_nonneg_left haa (mul_nonneg hκs' hη0')
              linarith
            linarith)
          (by
            rw [hS, mul_add, Real.exp_add] at hb'
            rw [mul_assoc]
            exact hb')
          hpb hg hvl hu hcl'' i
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
        have e₂ : s' + κs * η' * a' + κs * a₂ * towerSpacingSum L (m - (i : ℕ)) (L * η') ≤
            s' + κs * a₂ *
              towerSpacingSum L (m + 1 - ((Fin.castSucc i : Fin (m + 1 + 1)) : ℕ)) η' := by
          rw [hm, towerSpacingSum_succ]
          have := mul_le_mul_of_nonneg_left haa (mul_nonneg hκs' hη0')
          nlinarith
        rw [levelGaugeAverage_succ_castSucc, levelGaugeAverage_succ_castSucc,
          levelField_succ_castSucc, e₁]
        exact ⟨hIHg, hIHv.mono e₂⟩
  -- the smallness along the tower at the print's scale
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hS1 : towerSpacingSum L k η ≤ 1 := by
    refine (towerSpacingSum_le hL k hη0).trans ?_
    rw [div_le_one (by linarith)]
    linarith
  refine key k U u' u₁ (fun y ↦ u' y * u₁ y) η a s b (fun _ ↦ rfl) hη0 hη1 ha0 hs0 hb0 ?_ ?_ ?_
    hp hW hv hu₁ hcl
  · have := mul_le_mul_of_nonneg_left hS1 hκ'
    linarith
  · have := mul_le_mul_of_nonneg_left hS1 (mul_nonneg hκs' ha₂'.le)
    linarith
  · have h₁ : Real.exp (κb * towerSpacingSum L k η) ≤ Real.exp κb := by
      gcongr
      exact mul_le_of_le_one_right hκb' hS1
    have h₂ : Real.exp (-κb) * Real.exp κb = 1 := by rw [← Real.exp_add]; simp
    have h₃ := mul_le_mul hb h₁ (Real.exp_pos _).le (by positivity)
    calc b * Real.exp (κb * towerSpacingSum L k η) ≤
        min b₂ b₁ * Real.exp (-κb) * Real.exp κb := h₃
      _ = min b₂ b₁ := by rw [mul_assoc, h₂, mul_one]

end LatticeGauge
