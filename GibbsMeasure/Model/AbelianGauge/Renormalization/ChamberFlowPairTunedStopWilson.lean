/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairProducedStop

/-!
# prop:term-remainder at the stop of a torus's own tuned trajectory, at every Wilson parameter

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) at the stop of the trajectory of
thm:rgfl-terminal-zero-pair (l.13647–13667) on a torus, whose terminal mass and vacuum are `0`
(l.13650–13651), at every Wilson parameter of the RG sections (`0 < ρ < 1`, l.10244). The
statements are those of `ChamberFlowPairTunedStopConstants` with the Wilson parameter a binder;
each is PROVED as the instance of the statement at the stop of a produced (or controlled)
trajectory (`ChamberFlowPairProducedStop`) at the tuned pair, and the statement at `ρ = 1/2` is its
instance.

In `AbelianGauge`:

* `exists_constants_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits_wilson`.
* `exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop_wilson`.

## References

* QED3.tex 31a47c5: l.10244, l.13647–13667, l.14846–14852, l.14961–14971.
-/

@[expose] public section

universe u

section TunedStopWilson

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace Matrix

open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph
  ExteriorAlgebra.WeightedEven
/-- **REDUCTION on M1 and VAC: prop:term-remainder at the stop of the tuned trajectory, in the
print's units, with `𝒮`, `M₀`, `c_δ` bound after `ρ`, `α` and before `L`, at every Wilson parameter
`0 < ρ ≤ 1`** (QED3.tex 31a47c5 l.14961–14971, l.14846–14852). PREMISES, named first and all
standing: those of `exists_constants_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits`
(M1 at the terminal mass `0` along the tuned masses, VAC, the kernel clause and the remaining
numerical premises), whose weaker-than-print items stand. GENERALISATION: every `0 < ρ ≤ 1`; the
statement at `ρ = 1/2` is the instance (the example below). Proof: the remainder at a controlled
stop (`exists_constants_forall_density_eq_mul_one_add_of_controlledFlowStop_printedUnits`) at the
mass sequence `μ = m_j` (the tuned masses) and the terminal mass `m_s = 0`; the window `|m_i| ≤
e_i^{3/4-8ε}` for `i ≤ k_*` from eq:rgfl-tuned-bounds `|m_i| ≤ ⅛ w_i^m` (l.13653–13659) at the
produced pairs (`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`), whose masses are
the tuned ones. BINDER ORDER: `ρ`, then as that statement. -/
theorem exists_constants_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits_wilson
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L → 4 ^ 8 ≤ L → 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) →
    ∀ {κb : Type u} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∀ p p0 : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ {e : ℝ}, e = Real.exp (-depthLogCharge L vK (K - (j + 1))) →
      ∀ (μk : ℝ) (K' : ℕ) [NeZero K'] (εv : ℂ)
        (𝔓 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L *
              (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) → ℂ) → ℂ)
        (Y : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L *
            (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) → ℂ)
        (Λ : (Fin 3 → ℝ) → ℂ) (cR : (Fin 3 → ℝ) → ℝ) (cκ cfl : ℝ)
        (wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          P,
        dirMean A = 0 →
        Y θ A = Λ θ * chamberTerminalDensity ρ μk L (j + 1)
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1) e α
          (fun _ ↦ Real.pi / e) εv 0 (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) 𝔓
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (e * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
                0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * ((L *
          (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℂ) ^ 3) +
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)), 𝔓 X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
              (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j + 1)) μk
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j + 1)) μk
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR θ : ℝ) : ℂ)) →
      2 * e * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ e ^ (-ε) →
      0 < μk → μk ≤ 1 →
      (L ^ (j + 1) * L ^ m) * K' = L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m →
      Odd (L ^ (j + 1) * L ^ m / L ^ (j + 1)) →
      3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤ L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 ≤ e ^ (-ε) →
      e ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T K (j + 1)) Z) ≤ cκ) →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ * e ^ (-(1 / 4) + ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          P,
        dirMean A = 0 → ∃ r : ℂ, Y θ A = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
          ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε)) ∧
      ∀ (c q : ℝ) (Yc : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) → ℝ) → ℂ), 0 < c →
        (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ),
          Y θ A = Yc (c • (A + fun l ↦ θ l.dir / (q * c *
              ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))) →
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
            (c * P), dirMean A = 0 →
          ∃ r : ℂ, Yc (A + fun l ↦ θ l.dir / (q * ((L *
              (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
            ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, HP⟩ :=
    exists_constants_forall_density_eq_mul_one_add_of_controlledFlowStop_printedUnits hρ hρ1 hα0
      hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL8 hL2400 κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [HP L hL hL8 hL2400 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1 L hL hα0 hα1 bE hbE hLfl
      κd hκd1 hκd2 ε hε hεbar hα] with m Hm HC
  intro p p0
  obtain ⟨ē₁, hē₁, H₁⟩ := Hm p p0
  obtain ⟨ē₂, hē₂, H₂⟩ := HC p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun {CP γP} hCP hγP hP {CF γF} hCF hγF r T K vK mbar c
    hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hstop j hj P hP0 hPle {e} he μk K' _ εv 𝔓 Y Λ cR
    cκ cfl wt _ hM1 hvac ↦ ?_⟩
  obtain ⟨-, hprod, -, -, -, -, hbd, -⟩ := H₂ r T K vK mbar c _ rfl hcharge hvK hr hscale h31 hT hK
    hc hp0 hmbar (hstop.trans (min_le_right _ _))
  have h18 : ∀ x y : ℝ, x ≤ 1 / 8 * y → 0 ≤ y → x ≤ y := fun x y h hy ↦ by linarith
  have hm0 : ‖(0 : ℂ)‖ ≤ e ^ (3 / 4 - 8 * ε) := by
    rw [norm_zero, he]
    exact Real.rpow_nonneg (Real.exp_pos _).le _
  exact H₁ hCP hγP hP hCF hγF r T K vK mbar (by linarith) hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_left _ _))
    (tunedFlowMass (stopLevel L m r T K vK) L
      (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
      (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0))
    (fun i hi ↦ h18 _ _ ((le_of_eq (congrArg (fun x ↦ |Prod.fst x|) (hprod i hi)).symm).trans
      (hbd i hi).1) (Real.rpow_nonneg (Real.exp_pos _).le _))
    j hj P hP0 hPle he μk K' εv 0 𝔓 Y Λ cR cκ cfl wt hM1 hvac hm0

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @exists_constants_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits :=
  exists_constants_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits_wilson (ρ := 1 / 2)
    (by norm_num) (by norm_num)
/-- REDUCTION on the remaining numerical premises of
`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop` (named first, all
standing: the calibration premises, the cube relations of `K'`, the bounds on `M₀`, `𝒮`, `c_κ`,
`c_fl`, the polymer sum and the weight `wt`). WEAKER THAN THE PRINT, said first: every item of that
statement but the restriction `ρ = 1/2` (`Y_*` the carrier's tower fine density normalised at the
periodic free operator; the external families `𝔓_i` parameters; `p₀` before the threshold on `m`;
the lattice-unit and continuity clauses not stated).

**The first clause of prop:term-remainder at the stop of a torus's own tuned trajectory, at every
Wilson parameter `0 < ρ < 1`** (QED3.tex 31a47c5 l.14961–14971, the RG sections have `0 < ρ < 1`,
l.10244): the statement of
`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop` at `ρ`; the statement at
`ρ = 1/2` is the instance (the example below). Proof: the instance of
`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStop` at the tuned initial
pair `(m_0, v_0)`: its produced masses are in the window (eq:rgfl-tuned-bounds, l.13653–13659) and
its produced vacuum at the stop is `0` (l.13650–13651), so the vacuum factor `e^{-ε^v_{k_*} ℓ³}` is
`1` (`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`). BINDER ORDER: `ρ`, then as
that statement. -/
theorem exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop_wilson
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ (K' : ℕ) [NeZero K'] (cκ cfl : ℝ)
        (wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      (L ^ (j + 1) * L ^ m) * K' = L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m →
      Odd (L ^ (j + 1) * L ^ m / L ^ (j + 1)) →
      3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤ L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T K (j + 1)) Z) ≤ cκ) →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-(1 / 4) + ε)) →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      ∃ δ : ℂ,
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
            (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
            (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
            (Real.exp (-depthLogCharge L vK K))
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
            (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
            (chamberSeamField
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
            (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
              (A + fun l : LatticeLink (Fin 3 → ZMod
                  (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
                θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) =
          ((((chamberDiracC (n := 2) (ZMod.torusCast
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                depthMass L mbar K) 1).det.re /
            (chamberDiracC (n := 2) (ZMod.torusCast
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                depthMass L mbar K)
              (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
            ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
              (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) * (1 + δ) ∧
        ‖δ‖ ≤ 1 / 2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStop hρ hρ1 hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine ((H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).and
    (exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1.le L hL hα0 hα1 bE hbE
      hLfl κd hκd1 hκd2 ε hε hεbar hα)).mono fun m hm p ↦ ?_
  obtain ⟨ē₁, hē₁, H1⟩ := hm.1 p
  obtain ⟨ē₂, hē₂, H2⟩ := hm.2 p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8
    h4b he18 hpol hwt θ A hA hmean
  obtain ⟨hpair, -, -, -, hvt, -, hbd, -⟩ := H2 r T K vK mbar c _ rfl hc hvK hr hscale h31 hT hK
    hcX hp0 hmbar (hstop.trans (min_le_right _ _))
  have h18 : ∀ x y : ℝ, x ≤ 1 / 8 * y → 0 ≤ y → x ≤ y := fun x y h hy ↦ by linarith
  have hv0 : chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0
      (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
      (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2 (j + 1) = 0 := by
    rw [hpair, hj]
    exact hvt
  have hwin : ∀ i ≤ stopLevel L m r T K vK,
      |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0
        (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 i).1| ≤
        Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := by
    intro i hi
    rw [hpair]
    exact h18 _ _ (hbd i hi).1 (Real.rpow_nonneg (Real.exp_pos _).le _)
  obtain ⟨δ, hY, hδ⟩ := H1 hCP hγP hLan hCF hγF r T K vK mbar (by linarith) hr hscale h31 hT hK
    hmbar (hstop.trans (min_le_left _ _)) (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2 hwin 𝔓 h𝔓 j hj P hP0 hPle K' cκ cfl
    wt hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol hwt θ A hA hmean
  refine ⟨δ, ?_, hδ⟩
  rw [hY, hv0, zero_mul, neg_zero, Real.exp_zero, one_mul]

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop :=
  exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop_wilson (ρ := 1 / 2)
    (by norm_num) (by norm_num)

end AbelianGauge

end TunedStopWilson
