/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialGaugeLinearBound
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevelIdentification
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevelLinear
public import GibbsMeasure.Model.LatticeGauge.TowerStep

/-!
# CMP 99a (1.73)–(1.74) as the class `Λ_k(1, α₃)` of CMP 98 (166)–(167)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99a (1985), the proof of Theorem 4, PDF p. 89 (extract): "The estimates (1.73),
(1.74) together with the condition `(R₀u₁)‾ʲ = 1` on `Λ_j` imply that `u₁` satisfies (166), (167)
[3] … with `α₃ = 16dB₁(α₀ + α₁)`, thus … the assumptions of Proposition 10 are satisfied".
Here: the gauge `P_K` of CMP 98 (106) at the new averages of a field with CMP 99a (1.69) is
unitary-valued and lies in the carrier's class `IsGaugeAverageClass` at the unit background, with
`α = 16 d C s` (`exists_isGaugeAverageClass_chartGaugeLevel_axialWord_of_curlBall`): the input of
`exists_levelGaugeAverage_mul_inv_le` (CMP 98 Proposition 10 at `u₁ ≠ 1`).

The bounds are those of `exists_norm_chartGaugeLevel_axialWord_sub_one_le_of_curlBall` (stated on
`finestGaugeTransformAverage` at the unit backgrounds); the class is stated on `levelGaugeAverage`
at the averaged fields of the unit field, which are the unit fields (`levelFieldN_val`,
`levelFieldN_one`), and the two averages agree on every level
(`levelGaugeAverage_eq_finestGaugeTransformAverage`).

**Weaker than the print, said first.** At the print's scale `L^K η = 1` only (the transports
(1.74) are bounded by `2 d C s L⁻ʲ`, which is the class's `α L^{K−j} η` at that scale); the
values of the averages are bounded with their inverses by `16 d C s` where (1.73) gives `8 d C s`
for the averages themselves (the inverse costs the factor `2`; the print's averages are
`G`-valued); the radius `r` is decreased to `1 / (16 d C + 1)` for that; as
`exists_norm_chartGaugeLevel_axialWord_sub_one_le_of_curlBall`: the whole torus, `≤` for `<`, the
field condition on all fine links and plaquettes, the root average CMP 109 (0.4) iterated, `C`
existential, the second factor of (1.74) read as the average of `u₁`.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: at the print's scale `L^K η = 1` only; the averages are within
`16 d C s` of `1` with their inverses (the print's `α₃ = 16 dB₁(α₀ + α₁)`; (1.73) gives `8 d C s`
for the averages themselves); `r` is decreased to `1 / (16 d C + 1)`; the whole torus, `≤` for
`<`, the field condition on all fine links and plaquettes, the root average CMP 109 (0.4)
iterated, `C` existential, the second factor of (1.74) read as the average of `u₁` (as
`exists_norm_chartGaugeLevel_axialWord_sub_one_le_of_curlBall`).

**CMP 99a (1.73)–(1.74) give the class `Λ_K(1, α₃)` of CMP 98 (166)–(167)** (CMP 99a PDF p. 89):
for `L ≥ 2` there are `r > 0` and `C ≥ 0`, depending on `d`, `L` and `A` only, such that for every
volume with `2 (R + 1) ≤ L N`, every duplicate-free ordering `o` of all the directions, every
depth `K` and spacing `η > 0` with `L^K η = 1`, and every Hermitian field `Y` with links at most
`η s` and curls at most `η² s`, `0 < s ≤ r`, the gauge `P_K` of CMP 98 (106) at the unit
backgrounds and the unitary new averages of `e^{iY}` over one axial word per offset is
unitary-valued and lies in the class `IsGaugeAverageClass` at the unit background, the axial
words, `α = 16 d C s` and the spacing `η`. BINDERS: `r`, `C` before `N`, `o`, `K`, `η`, `Y`, `s`. -/
theorem exists_isGaugeAverageClass_chartGaugeLevel_axialWord_of_curlBall (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) → ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η = 1 →
    ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (hY : fieldStar Y = Y) (s : ℝ),
      0 < s → s ≤ r → (∀ l, ‖Y l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * s) →
      (∀ x, ((chartGaugeLevel A L N o 1
          (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K x : Aˣ) : A) ∈
        unitary A) ∧
      IsGaugeAverageClass A (fun q ↦ {axialWord o q}) L N K 1
        (chartGaugeLevel A L N o 1
          (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K)
        (16 * (Fintype.card ι : ℝ) * C * s) η := by
  obtain ⟨r, hr, C, hC, H⟩ :=
    exists_norm_chartGaugeLevel_axialWord_sub_one_le_of_curlBall (ι := ι) A L hL
  have hC' : 0 ≤ C := hC
  refine ⟨min r (1 / (16 * (Fintype.card ι : ℝ) * C + 1)), lt_min hr (by positivity), C, hC, ?_⟩
  intro N _ hN o ho ho' K η hη hLη Y hY s hs hsr hYl hYc
  obtain ⟨h72, h73, h74⟩ := H N hN o ho ho' K η hη hLη.le Y hY s hs
    (hsr.trans (min_le_left _ _)) hYl hYc
  have hsm : s * (16 * (Fintype.card ι : ℝ) * C + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hsr.trans (min_le_right _ _))
  have hhalf : 8 * (Fintype.card ι : ℝ) * C * s ≤ 1 / 2 := by
    linear_combination (1 / 2) * hsm + (1 / 2) * hs.le
  have h1 (j : Fin (K + 1)) :
      levelField A L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j = 1 := by
    rw [← levelFieldN_val, levelFieldN_one]
  have hlev (j : Fin (K + 1)) :
      levelGaugeAverage A (fun q ↦ {axialWord o q}) L N K 1
          (chartGaugeLevel A L N o 1
            (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K) j =
        finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun m ↦ Unitary.toUnits ∘
            (1 : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A) m) j
          (chartGaugeLevel A L N o 1
            (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K) :=
    levelGaugeAverage_eq_finestGaugeTransformAverage (k := K) 1
      (fun m ↦ Unitary.toUnits ∘
        (1 : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A) m)
      (fun i ↦ (congrArg (Unitary.toUnits ∘ ·) (h1 i)).symm) _ j
  refine ⟨fun x ↦ (h72 K le_rfl x).1, ⟨fun j x ↦ ?_, fun j z n hn Γ hΓ ↦ ?_⟩⟩
  · rw [hlev]
    have h := h73 j (Nat.le_of_lt_succ j.isLt) x
    have ha0 : 0 ≤ 8 * (Fintype.card ι : ℝ) * C * s := (norm_nonneg _).trans h
    have hq : 8 * (Fintype.card ι : ℝ) * C * s * (8 * (Fintype.card ι : ℝ) * C * s) ≤
        8 * (Fintype.card ι : ℝ) * C * s * (1 / 2) := mul_le_mul_of_nonneg_left hhalf ha0
    refine ⟨h.trans ?_, (norm_units_inv_sub_one_le_of_le h hhalf).trans ?_⟩
    · linear_combination ha0
    · linear_combination 2 * hq
  · rw [Finset.mem_singleton.1 hΓ, hlev, h1 j.succ]
    refine (h74 j j.isLt z n hn).trans ?_
    have hpow : (L : ℝ) ^ (K - (j : ℕ)) * η = ((L : ℝ)⁻¹) ^ (j : ℕ) := by
      have hK : (L : ℝ) ^ (K - (j : ℕ)) * (L : ℝ) ^ (j : ℕ) = (L : ℝ) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
      rw [inv_pow]
      refine eq_inv_of_mul_eq_one_left ?_
      calc (L : ℝ) ^ (K - (j : ℕ)) * η * (L : ℝ) ^ (j : ℕ) =
          (L : ℝ) ^ (K - (j : ℕ)) * (L : ℝ) ^ (j : ℕ) * η := by ring
        _ = 1 := by rw [hK, hLη]
    rw [hpow]
    have h0 : 0 ≤ (Fintype.card ι : ℝ) * C * s * ((L : ℝ)⁻¹) ^ (j : ℕ) := by positivity
    linear_combination 14 * h0

end LatticeGauge
