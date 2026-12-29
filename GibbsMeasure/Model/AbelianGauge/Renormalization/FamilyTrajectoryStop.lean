/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryContinuation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairProducedStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairAgreeInduction

/-!
# prop:term-remainder at the stop of a controlled trajectory at a sequence of photon fluctuation
families

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) is stated for a controlled real pair on
`R ∈ {R^*, LR^*}`; on the reference torus the trajectory is run with the projection of the top
system (l.13773–13792). This file states the remainder at the stop of the trajectory whose step at
each level reads a photon fluctuation family `Z` of `IsWeakenedFluctuationFamily`, with the
activity premise discharged by the continuation at the sequence
(`exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_le_of_rate`):

* `chamberFlowPairActivityOf_chamberFlowPairProducedOf`, `chamberFlowPairProducedOf_fst_one`,
  `chamberFlowPairVacuumOf_one`: the produced trajectory at the sequence (sources
  `chamberFlowPairActivity_chamberFlowPairProduced`, `chamberFlowPairProduced_fst_one`,
  `chamberFlowPairVacuum_one`);
* `exists_constants_forall_density_eq_mul_one_add_of_controlledFlowStopOf_printedUnits` (source
  `exists_constants_forall_density_eq_mul_one_add_of_controlledFlowStop_printedUnits`).

The remaining premise M1 (the density identity at the stop) is, at the produced masses, the tower
identity at the sequence (the twin of
`exists_chargeCeiling_chamberTerminalDensity_producedStop_twist_eq_mul_tower`), owed. NARROWER THAN
THE PRINT: the photon fluctuation family only. Nothing here is a claim about a mass gap.

## References

* QED3.tex 31a47c5: l.13518, l.13547–13550, l.13603–13610, l.14846–14852, l.14961–14971.
-/

@[expose] public section

noncomputable section

universe u

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace Matrix

open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph
  ExteriorAlgebra.WeightedEven

section Produced

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
  (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)

/-- **The trajectory at a sequence of photon fluctuation families, along its produced masses, is
the produced one** (QED3.tex 31a47c5 l.13536–13540; the twin of
`chamberFlowPairActivity_chamberFlowPairProduced`): the family `chamberFlowPairActivityOf Z` driven
by the produced masses `m_j` is the second coordinate of `chamberFlowPairProducedOf Z`, at every
level. -/
theorem chamberFlowPairActivityOf_chamberFlowPairProducedOf (min : ℝ) (j : ℕ) :
    chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z
        (fun i ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min i).1) j =
      (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min j).2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [chamberFlowPairActivityOf_succ, ih]
    rfl

/-- **The first produced mass at a sequence of photon fluctuation families** `m_1 = L m_in`
(QED3.tex 31a47c5 l.13524, l.13527–13528, `E_0 = 0`; the twin of
`chamberFlowPairProduced_fst_one`). -/
theorem chamberFlowPairProducedOf_fst_one (min : ℝ) :
    (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min 1).1 = (L : ℝ) * min := by
  rw [chamberFlowPairProducedOf_fst_succ]
  change (L : ℝ) * (min + (0 : ℂ).re) = (L : ℝ) * min
  rw [Complex.zero_re, add_zero]

/-- **The first produced vacuum at a sequence of photon fluctuation families**
`ε^v_1 = L³(ε_in^v + δε_0^0)` (QED3.tex 31a47c5 l.13524, l.13529–13531, `ε_v(E_0) = 0`; the twin
of `chamberFlowPairVacuum_one`). -/
theorem chamberFlowPairVacuumOf_one (min εin : ℝ) :
    chamberFlowPairVacuumOf ρ L m T K vK ε α κ mbar p0 Z min εin 1 =
      (L : ℝ) ^ 3 * (εin + sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
        (depthLogCharge L vK K ^ p0)) := by
  rw [chamberFlowPairVacuumOf_succ]
  change (L : ℝ) ^ 3 * (εin + (0 : ℂ).re + sliceBoxEnergy (Fin 3) L κb
      (L ^ m * chamberFlowSide L m T K 0) (depthLogCharge L vK (K - 0) ^ p0)) = _
  rw [Complex.zero_re, add_zero, Nat.sub_zero]

end Produced

/-- **REDUCTION on M1 and VAC: prop:term-remainder at the stop of a CONTROLLED trajectory at a
sequence of photon fluctuation families, in the print's units, with `𝒮`, `M₀`, `c_δ` bound after
`ρ` and `α` and before `L`, at every Wilson parameter `0 < ρ ≤ 1`** (the twin of
`exists_constants_forall_density_eq_mul_one_add_of_controlledFlowStop_printedUnits`,
ChamberFlowPairProducedStop.lean, with the pair activity `chamberFlowPairActivityOf Z μ` in the
place of the torus's own; QED3.tex 31a47c5 l.14961–14971, "for a controlled real pair on
`R ∈ {R^*, LR^*}`"; the stop conditions "uniform in the cutoff", l.14846–14852). The family `Z` is
bound after the charge ceiling, with the PREMISE that its member at each level `i < k_*` is a
weakened photon fluctuation family at the radii of the step when the level data are
non-degenerate; the ceiling does not depend on `Z`. PREMISES, named first and all standing, as the
source: M1, the density identity `Y(θ, A) = Λ(θ) y_*(A^g + c_θ; 0)` on `terminalSmall N P`, `y_*`
the stop density at the vacuum `ε^v`, the terminal mass `m_s` and the pair activity at `Z` along the
mass sequence `μ`; VAC, the vacuum normalisation; the kernel clause; the window of `m_s`; the
remaining numerical premises of
`exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits_wilson`. DISCHARGED: the
activity premise M2 along `μ` at `Z`, by the continuation at the sequence
(`exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_le_of_rate`), from the window
`|μ_i| ≤ e_i^{3/4-8ε}` for `i ≤ k_*`, the mass clause of "controlled" (l.13549–13550, `w_j^m =
e_j^{3/4-8ε}`, l.13518); the leg weight, the non-empty polymers and the cube count. WEAKER THAN THE
PRINT, besides the premises, as the source; NARROWER: the photon family only. GENERALISATION: the
mass sequence and the terminal mass are any in the window. -/
theorem exists_constants_forall_density_eq_mul_one_add_of_controlledFlowStopOf_printedUnits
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
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ (Z : ∀ j : ℕ,
          ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
              NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
            ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
              (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
            LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
              (Fin 3) → ℂ),
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
          m + 2 ≤ T + (K - (i + 1)) →
        IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ p0)
          (Real.exp (-depthLogCharge L vK (K - i))) ε α (Z i)) →
      ∀ μ : ℕ → ℝ, (∀ i ≤ stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ {e : ℝ}, e = Real.exp (-depthLogCharge L vK (K - (j + 1))) →
      ∀ (μk : ℝ) (K' : ℕ) [NeZero K'] (εv ms : ℂ)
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
          (fun _ ↦ Real.pi / e) εv ms (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) 𝔓
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ
            (j + 1)).1.1)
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
      ‖ms‖ ≤ e ^ (3 / 4 - 8 * ε) →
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
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H₂c⟩ :=
    exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits_wilson hρ hρ1 hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL8 hL2400 κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_le_of_rate hρ hρ1 L hL
    hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m Hm
  intro p p0
  obtain ⟨ē₁, hē₁, H₁⟩ := Hm p0
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂c L hL (le_trans (by norm_num) hL8) bE m p hε.le hεbar
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun {CP γP} hCP hγP hP {CF γF} hCF hγF
    r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ μ hμ j hj P hP0 hPle {e} he μk
    K' _ εv ms 𝔓 Y Λ cR cκ cfl wt _ hM1 hvac hm hεδ hs₄ hμk hμk1 hNK hdvd hodd hN3 h4 hM h226
    hcκ0 hcfl hs₁ hs₂ hs₃ hcκ hwt ↦ ?_⟩
  have hE := (H₁ r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
    Z hZ μ hμ
    j hj.le).1
  subst he
  have he0 : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have he1 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    unfold depthLogCharge
    have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h2 : 0 ≤ ((K - (j + 1) : ℕ) : ℝ) / 2 * Real.log L := mul_nonneg (by positivity) hlog
    linarith
  have hcmp : Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he0 he1 (by linarith)
  have hw : ∀ x : ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2),
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) ≤
        activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
          (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) x := by
    intro x
    rcases x with a | a
    · exact hcmp
    · exact le_rfl
  have h14 : (-(1 / 4) + ε : ℝ) = -1 / 4 + ε := by ring
  have hh : ∀ g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-(1 / 4) + ε) ≤
        activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
          (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1 := by
    intro g
    rw [h14]
    exact hw _
  have hne : ∀ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)), Z.Nonempty := by
    intro Z hZ
    obtain ⟨⟨x, hx⟩⟩ := (mem_connectedPolymers.1 hZ).nonempty
    exact ⟨x, Finset.mem_coe.1 hx⟩
  have hCb : (Fintype.card (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1))) : ℝ) ≤
      ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hle : L * chamberFlowSide L m T K (j + 1) ≤
        L * (L ^ m * chamberFlowSide L m T K (j + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _))
    exact_mod_cast Nat.pow_le_pow_left hle 3
  exact H₂ hCP hγP hP hCF hγF r T K vK (by linarith) hscale h31 hT hK
    (hstop.trans (min_le_right _ _)) j hj P hP0 hPle rfl rfl μk (L ^ (j + 1) * L ^ m) K'
    (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1) εv ms
    (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) 𝔓
    (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1)
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) Y Λ cR cκ cfl κd
    (fun g ↦ activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1)
    (size (L * chamberFlowSide L m T K (j + 1))) wt hM1 hvac hE hm hεδ hs₄ hμk hμk1 hNK hdvd
    hodd hN3 h4 hM h226 hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt

end AbelianGauge
