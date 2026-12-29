/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialGaugeAverageClass
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductTower

/-!
# CMP 98 Proposition 10 at the gauge of CMP 98 (106): the step of CMP 99a, p. 89

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99a (1985), §D, p. 89 of the print (read as an image): "The estimates (1.73),
(1.74) together with the condition `R₀u₁ʲ = 1` on `Λ_j` imply that `u₁` satisfies (166), (167)
[3] on `Bʲ(Λ_j) ⊂ T_{L^{−j}}` with `α₃ = 16dB₁(α₀ + α₁)`, thus for `α₀ + α₁` sufficiently small the
assumptions of Proposition 10 are satisfied", and "it is natural to assume the regularity
conditions (176), (177) on `Ω_j ⊂ T_{L^{−j}}`, with some constant `α₄` to be determined later".
Here (`exists_levelGaugeAverage_mul_chartGaugeLevel_inv_le`): for the gauge `P_K` of CMP 98 (106)
at the new averages of a field with CMP 99a (1.69), and every `u′` with (176)–(177), the averages
`ũ′ʲ = (R₀u′P_K)‾ʲ ((R₀P_K)‾ʲ)⁻¹` satisfy CMP 98 (203)–(204) on every level. It composes
`exists_isGaugeAverageClass_chartGaugeLevel_axialWord_of_curlBall` (the class) with
`exists_levelGaugeAverage_mul_inv_le` (Proposition 10 at `u₁ ≠ 1`); the unit background has
trivial plaquettes.

**Weaker than the print, said first.** As the two statements composed: the second-order
coefficient of (203) is a constant `κ` where the print has `C₄ β`; the values (204) are bounded by
`s′ + κ_s a₀ S`; the whole torus; `≤` for `<`; the field condition on all fine links and
plaquettes; the root average CMP 109 (0.4) iterated; the constants existential; the second factor
of CMP 99a (1.74) read as the average of `u₁`. The representation (213) and the bounds (214) of
CMP 98 are not here.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: the second-order coefficient of CMP 98 (203) is a constant `κ`
where the print has `C₄ β`; the values (204) are bounded by `s′ + κ_s a₀ S`; the whole torus;
`≤` for `<`; the field condition on all fine links and plaquettes; the root average CMP 109 (0.4)
iterated; the constants existential; the second factor of CMP 99a (1.74) read as the average of
`u₁`; (213)–(214) are not here.

**CMP 98 Proposition 10 at the gauge of (106)** (CMP 99a p. 89 of the print): for `L ≥ 2` there
are `r, a₀, s₀ > 0` and `κ, κ_s ≥ 0`, depending on `d`, `L` and `A` only, such that for every
volume with `2 ((2 d + 3) L + 1) ≤ L N` and `2 (R + 1) ≤ L N`, every duplicate-free ordering `o`
of all the directions, every depth `K` and spacing `η > 0` with `L^K η = 1`, every Hermitian field
`Y` with links at most `η s` and curls at most `η² s`, `0 < s ≤ r`, and every `u′` with gauge
gradient at most `η a` at the unit background and values within `s′` of `1` (CMP 98 (176)–(177),
`a ≤ a₀ / 2`, `s′ ≤ s₀ / 2`): with `u₁ = P_K` the gauge of CMP 98 (106) at the new averages of
`e^{iY}` over one axial word per offset, on every level `j` the quotient `ũ′ʲ` of the averages of
`u′ u₁` and of `u₁` has gauge gradient at most `L^m η (a + κ S_m)` (203) and values within
`s′ + κ_s a₀ S_m` of `1` (204), `m = K − j`, `S_m = towerSpacingSum L m η`. BINDERS: `r`, `a₀`,
`s₀`, `κ`, `κ_s` before `N`, `o`, `K`, `η`, `Y`, `s`, `u′`, `a`, `s′`. -/
theorem exists_levelGaugeAverage_mul_chartGaugeLevel_inv_le (hL : 2 ≤ L) :
    ∃ r > 0, ∃ a₀ > 0, ∃ s₀ > 0, ∃ κ ≥ 0, ∃ κs ≥ 0,
      ∀ (N : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) → ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η = 1 →
      ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (hY : fieldStar Y = Y) (s : ℝ),
        0 < s → s ≤ r → (∀ l, ‖Y l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * s) →
      ∀ (u' : (ι → ZMod (towerSize L N K)) → Aˣ) (a s' : ℝ), 0 ≤ a → a ≤ a₀ / 2 → 0 ≤ s' →
        s' ≤ s₀ / 2 →
        GaugeGradientLE (Pi.single · 1)
          (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)) u'
          (η * a) → GaugeValueLE u' s' →
        ∀ j : Fin (K + 1),
          GaugeGradientLE (Pi.single · 1)
            (Unitary.toUnits ∘ levelField A L N K
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j)
            (fun x ↦ levelGaugeAverage A (fun q ↦ {axialWord o q}) L N K 1
                (fun y ↦ u' y * chartGaugeLevel A L N o 1
                  (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K y) j x *
              (levelGaugeAverage A (fun q ↦ {axialWord o q}) L N K 1
                (chartGaugeLevel A L N o 1
                  (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K) j x)⁻¹)
            ((L : ℝ) ^ (K - (j : ℕ)) * η * (a + κ * towerSpacingSum L (K - (j : ℕ)) η)) ∧
          GaugeValueLE
            (fun x ↦ levelGaugeAverage A (fun q ↦ {axialWord o q}) L N K 1
                (fun y ↦ u' y * chartGaugeLevel A L N o 1
                  (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K y) j x *
              (levelGaugeAverage A (fun q ↦ {axialWord o q}) L N K 1
                (chartGaugeLevel A L N o 1
                  (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K) j x)⁻¹)
            (s' + κs * a₀ * towerSpacingSum L (K - (j : ℕ)) η) := by
  obtain ⟨a₀, ha₀, s₀, hs₀, b₀, hb₀, α₀, hα₀, κ, hκ, κs, hκs, κb, -, H10⟩ :=
    exists_levelGaugeAverage_mul_inv_le (ι := ι) A hL
  obtain ⟨r, hr, C, hC, Hcl⟩ :=
    exists_isGaugeAverageClass_chartGaugeLevel_axialWord_of_curlBall (ι := ι) A L hL
  have hC' : 0 ≤ C := hC
  have hα₀' : 0 < α₀ := hα₀
  have hb₀' : 0 < b₀ := hb₀
  refine ⟨min r (α₀ / (16 * (Fintype.card ι : ℝ) * C + 1)),
    lt_min hr (div_pos hα₀' (by positivity)), a₀, ha₀, s₀, hs₀, κ, hκ, κs, hκs, ?_⟩
  intro N _ hN hN' o ho ho' K η hη hLη Y hY s hs hsr hYl hYc u' a s' ha0 ha hs'0 hs' hW hv j
  obtain ⟨hu₁, hcl⟩ := Hcl N hN' o ho ho' K η hη hLη Y hY s hs (hsr.trans (min_le_left _ _)) hYl
    hYc
  have hsm : s * (16 * (Fintype.card ι : ℝ) * C + 1) ≤ α₀ :=
    (le_div_iff₀ (by positivity)).1 (hsr.trans (min_le_right _ _))
  have hα : 16 * (Fintype.card ι : ℝ) * C * s ≤ α₀ := by
    linear_combination hsm + hs.le
  exact H10 (fun q ↦ {axialWord o q}) (isContourChoice_axialWord ho ho') N K 1 u'
    (chartGaugeLevel A L N o 1 (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K)
    η a s' 0 (16 * (Fintype.card ι : ℝ) * C * s) hN hη.le hLη.le ha0 ha hs'0 hs' le_rfl
    (mul_pos hb₀' (Real.exp_pos _)).le (by positivity) hα
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) hW hv hu₁ hcl j

end LatticeGauge
