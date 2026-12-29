/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderCalibrated

/-!
# The terminal remainder is continuous in `(θ, A)`

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971), the sentence "The remainder is continuous
in `(θ, A)` on this set" (l.14971) and its proof (l.14996–14998), alongside
`exists_forall_density_eq_mul_one_add_of_stop`.
RESTRICTION, said first: the Wilson parameter `ρ = 1/2` (l.949–950; the RG sections have
`0 < ρ < 1`, l.10244). REDUCTION on M1, VAC (the vacuum identity with `Λ`) and M2 and on the
READING `ε_B ≤ c_δ`, as `exists_forall_density_eq_mul_one_add_of_stop`.

* `AbelianGauge.exists_continuousOn_eq_mul_one_add`: a remainder that exists at every point of a
  set is one function `Y / c - 1`, continuous where `Y` and `c` are and `c ≠ 0`.
* `AbelianGauge.exists_continuousOn_density_eq_mul_one_add_of_stop`: at an abstract density, with
  the continuity of the density and of the normaliser as premises.

## References

* QED3.tex 31a47c5: l.949–950, l.10244, l.14961–14998.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal ComplexOrder

namespace AbelianGauge

/-- **A remainder that exists at every point is one continuous function** (the step of QED3.tex
31a47c5 l.14996–14998, "division by the continuous positive twist determinant proves the
remainder's continuity"): on a set `S`, if `Y` and `c` are continuous on `S`, `c` has no zero on
`S`, and at every point of `S` some `r` has `Y = c (1 + r)` and `‖r‖ ≤ B`, then `r = Y / c - 1`
is continuous on `S` and has both properties. -/
theorem exists_continuousOn_eq_mul_one_add {X : Type*} [TopologicalSpace X] {S : Set X}
    {Y c : X → ℂ} {B : ℝ} (hY : ContinuousOn Y S) (hc : ContinuousOn c S)
    (hc0 : ∀ x ∈ S, c x ≠ 0) (h : ∀ x ∈ S, ∃ r : ℂ, Y x = c x * (1 + r) ∧ ‖r‖ ≤ B) :
    ∃ r : X → ℂ, ContinuousOn r S ∧ ∀ x ∈ S, Y x = c x * (1 + r x) ∧ ‖r x‖ ≤ B := by
  refine ⟨fun x ↦ Y x / c x - 1, (hY.div hc hc0).sub continuousOn_const, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hrB⟩ := h x hx
  have e : Y x / c x - 1 = r := by
    rw [hr, mul_div_cancel_left₀ _ (hc0 x hx), add_sub_cancel_left]
  simp only [e]
  exact ⟨hr, hrB⟩

/-- **prop:term-remainder at one stop with its continuity sentence, at an abstract density**
(QED3.tex 31a47c5 l.14961–14971, the sentence l.14971, its proof l.14996–14998). RESTRICTION, said
first: `ρ = 1/2` (l.949–950; the RG sections have `0 < ρ < 1`, l.10244) and ONE stop, with an
abstract density `Y`, normaliser `Λ` and `c`. REDUCTION, NOT the source statement. PREMISES, named
first: (CONT) `Y` is continuous in `(θ, A)` on the set `S` of mean-zero fields `A` with
`|curl A| ≤ c_k p` (the print: thm:term-density, l.14996); (NORM) `c` is continuous and has no
zero (the print: the continuous positive twist determinant, l.14997); then M1, VAC, M2 and the
READING `ε_B ≤ c_δ` of `exists_forall_density_eq_mul_one_add_of_stop`, with its hypotheses and
the points where it is weaker than the print, in its binder order (`α`; `∃ 𝒮 ≥ 1`, `∃ M₀`,
`∃ c_δ > 0`; then the photon constants, `L`, the stop and every datum). Conclusion: ONE function
`r`, continuous on `S`, with `Y(θ, A) = c(θ)(1 + r(θ, A))` and `‖r(θ, A)‖ ≤ ½ e^{1/4-9ε}` on `S`
(l.14965–14971). NOT STATED: the two tori (see
`exists_towerFineDensity_eq_mul_one_add_of_twoStops`). -/
theorem exists_continuousOn_density_eq_mul_one_add_of_stop {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (μk : ℝ) (L : ℕ) [NeZero L] {K s k : ℕ}, s ≤ K → k = K - s → ∀ (N : ℕ) [NeZero N] {T : ℕ}
        [NeZero T] (sc K' : ℕ) [NeZero K'] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
        (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) {vK q e : ℝ},
      q = Real.exp (-depthLogCharge L vK K) → e = Real.exp (-depthLogCharge L vK s) →
      ∀ (εv m : ℂ) (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
        (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ)
        (Λ : (Fin 3 → ℝ) → ℂ) (cR : (Fin 3 → ℝ) → ℝ) (ε cκ cfl p κ : ℝ)
        (h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d : Finset Cb → ℝ)
        (dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
        (wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      ContinuousOn (fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦ Y x.1 x.2)
        {x | x.2 ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p) ∧ dirMean x.2 = 0} →
      Continuous cR → (∀ θ, cR θ ≠ 0) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 →
        Y θ A = Λ θ * chamberTerminalDensity (1 / 2) μk L k N sc hT cube q α
          (fun _ ↦ Real.pi / q) εv m Pol 𝔓 𝓔 h𝓔
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR θ : ℝ) : ℂ)) →
      activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 →
        (chamberPhotonField L k N hT (A - gradient (Pi.single · 1) (basePointPotential A 0) +
          fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)), 0) ∈ dom) →
      ‖m‖ ≤ e ^ (3 / 4 - 8 * ε) →
      2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * (towerCurlScale L (Fin 3) k * p) ≤
        cδ →
      0 ≤ p → 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε) →
      1 < L → Odd L → 1 ≤ k → 0 < μk → μk ≤ 1 →
      sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) → 3 * sc + L ^ k ≤ L ^ k * N →
      4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 6 → 226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε) →
      e ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e ^ (-(1 / 4) + ε) ≤ h g) → (∀ Z ∈ Pol, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ) →
      (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3 →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ * e ^ (-(1 / 4) + ε)) →
      ∃ r : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
        ContinuousOn r {x | x.2 ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p) ∧
          dirMean x.2 = 0} ∧
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
          dirMean A = 0 → Y θ A = ((cR θ : ℝ) : ℂ) * (1 + r (θ, A)) ∧
            ‖r (θ, A)‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ := exists_forall_density_eq_mul_one_add_of_stop hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, ?_⟩
  intro CP γP hCP hγP hP CF γF hCF hγF μk L _ K s k hs hk N _ T _ sc K' _ _ _ Cb _ _ hT cube vK q e
    hq he εv m Pol 𝔓 𝓔 h𝓔 Y Λ cR ε cκ cfl p κ h d dom wt _ hY hc hc0 hM1 hvac hE hζ hm hεδ hp hs4
    hL1 hLo hk1 hμ hμ1 hNK hdvd hodd hN3 h4 hM he1 hε0 hε h226 hcκ0 hcfl hsc1 hsc2 hsc3 hh hne
    hcκ hCb hwt
  have Hp := H hCP hγP hP hCF hγF μk L hs hk N sc K' hT cube hq he εv m Pol 𝔓 𝓔 h𝓔 Y Λ cR ε cκ
    cfl p κ h d dom wt hM1 hvac hE hζ hm hεδ hp hs4 hL1 hLo hk1 hμ hμ1 hNK hdvd hodd hN3 h4 hM he1
    hε0 hε h226 hcκ0 hcfl hsc1 hsc2 hsc3 hh hne hcκ hCb hwt
  obtain ⟨r, hrc, hr⟩ := exists_continuousOn_eq_mul_one_add hY
    (c := fun x ↦ ((cR x.1 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (hc.comp continuous_fst)).continuousOn
    (fun x _ ↦ Complex.ofReal_ne_zero.2 (hc0 x.1)) (fun x hx ↦ Hp x.1 x.2 hx.1 hx.2)
  exact ⟨r, hrc, fun θ A hA hmean ↦ hr (θ, A) ⟨hA, hmean⟩⟩

end AbelianGauge
