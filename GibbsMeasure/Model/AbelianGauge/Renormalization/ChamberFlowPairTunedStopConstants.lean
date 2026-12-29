/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopRemainder
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalBlockTwist

/-!
# prop:term-remainder at the stop with the constants before the blocking factor

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) under the stop conditions
eq:term-stop-conditions, which "are uniform in the cutoff" (l.14846–14852). The composed
statements at the stop bind `𝒮`, `M₀`, `c_δ` after the cube exponent `m`; their source
`exists_forall_density_eq_mul_one_add_printedUnits` binds them from `α` alone. This file states
the three composed levels with `∃ 𝒮 M₀ c_δ` after `α` and before `L`, and draws the positivity
of the zero-mark density (prop:interacting-factor, l.18136–18139).

In `AbelianGauge`:

* `exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits`.
* `exists_constants_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits`.
* `exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop`.
* `exists_constants_forall_re_towerFineDensity_pos_of_tunedFlowStop`.

## References

* QED3.tex 31a47c5: l.14846–14861, l.14961–14971, l.18088–18093, l.18136–18139.
-/

@[expose] public section

universe u

section FlowStopConstants

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **prop:term-remainder at the stop of the flow, in the print's units, with `𝒮`, `M₀`, `c_δ`
bound after `α` and before `L`** (QED3.tex 31a47c5 l.14961–14971; the stop conditions are
"uniform in the cutoff", l.14846–14852). REDUCTION, NOT the source statement, on the premises of
`exists_forall_density_eq_mul_one_add_of_flowStop_printedUnits`, named first and all standing
(M1, VAC, M2, the kernel clause `hP`, the reading `ε_B ≤ c_δ`, the numerical premises); its
weaker-than-print items stand. BINDER ORDER: `α`; `∃ 𝒮 ≥ 1, ∃ M₀, ∃ c_δ > 0`; `L`, the basis,
the cube exponent `m`, the exponent `p`, `ε`; `∃ ē`; then as that statement. The constants are
those of `exists_forall_density_eq_mul_one_add_printedUnits`, which binds them from `α` alone. -/
theorem exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L → 13 ≤ L → ∀ {κb : Type u} [Fintype κb],
      OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L) → ∀ (m : ℕ) (p : ℝ) {ε : ℝ},
      0 ≤ ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK : ℝ), 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ {N : ℕ} [NeZero N], N = L * (L ^ m * chamberFlowSide L m T K (j + 1)) →
      ∀ {e : ℝ}, e = Real.exp (-depthLogCharge L vK (K - (j + 1))) →
      ∀ (μk : ℝ) (sc K' : ℕ) [NeZero K'] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ (j + 1) * N) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*}
        [Fintype Cb] [DecidableEq Cb] (cube : ChamberSite (L ^ (j + 1) * N) → Cb) (εv ms : ℂ)
        (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * N)) (Fin 3) → ℂ) → ℂ)
        (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * N)) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * N)) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg (L ^ (j + 1) * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ)
        (Λ : (Fin 3 → ℝ) → ℂ) (cR : (Fin 3 → ℝ) → ℝ) (cκ cfl κ : ℝ)
        (h : ActivityLeg (L ^ (j + 1) * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d : Finset Cb → ℝ)
        (wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N P,
        dirMean A = 0 →
        Y θ A = Λ θ * chamberTerminalDensity (1 / 2) μk L (j + 1) N sc rfl cube e α
          (fun _ ↦ Real.pi / e) εv ms Pol 𝔓 𝓔 h𝓔
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (e * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j + 1)) μk
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j + 1)) μk
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR θ : ℝ) : ℂ)) →
      activityNorm h κ d (connectionDomain (ι := Fin 3) (L ^ (j + 1)) N (L ^ m)
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
          (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤
        ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      ‖ms‖ ≤ e ^ (3 / 4 - 8 * ε) →
      2 * e * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ e ^ (-ε) →
      0 < μk → μk ≤ 1 →
      sc * K' = L ^ (j + 1) * N → L ^ (j + 1) ∣ sc → Odd (sc / L ^ (j + 1)) →
      3 * sc + L ^ (j + 1) ≤ L ^ (j + 1) * N → 4 * L ^ (j + 1) < sc →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ sc →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε) →
      e ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e ^ (-(1 / 4) + ε) ≤ h g) → (∀ Z ∈ Pol, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ) →
      (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3 →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ * e ^ (-(1 / 4) + ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N P,
        dirMean A = 0 → ∃ r : ℂ, Y θ A = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
          ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε)) ∧
      ∀ (c q : ℝ) (Yc : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ), 0 < c →
        (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
          Y θ A = Yc (c • (A + fun l ↦ θ l.dir / (q * c * N)))) →
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (c * P), dirMean A = 0 →
          ∃ r : ℂ, Yc (A + fun l ↦ θ l.dir / (q * N)) = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
            ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ := exists_forall_density_eq_mul_one_add_printedUnits hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL13 κb _ bE m p ε hε0 hε ↦ ?_⟩
  obtain ⟨ē, hē, H206⟩ :=
    exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow hα0 hα1 L
      hL hL13 bE m p hε0 hε
  refine ⟨ē, hē, fun {CP γP} hCP hγP hP {CF γF} hCF hγF r T K vK hvK hscale
    h31 hTd hK hē' j hj P hP0 hPle {N} _ hN {e} he μk sc K' _ _ _ Cb _ _ cube εv ms Pol 𝔓 𝓔 h𝓔 Y
    Λ cR cκ cfl κ h d wt _ hM1 hvac hE hm hεδ hs₄ hμ hμ1 hNK hdvd hodd hN3 h4 hM h226 hcκ0 hcfl
    hs₁ hs₂ hs₃ hh hne hcκ hCb hwt ↦ ?_⟩
  subst hN he
  have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have he1 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    unfold depthLogCharge
    have h2 : 0 ≤ ((K - (j + 1) : ℕ) : ℝ) / 2 * Real.log L := mul_nonneg (by positivity) hlog
    linarith
  exact H hCP hγP hP hCF hγF μk L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) sc K'
    rfl cube (Real.exp (-depthLogCharge L vK (K - (j + 1)))) (Real.exp_pos _) εv ms Pol 𝔓 𝓔 h𝓔
    Y Λ cR ε cκ cfl P κ h d _ wt hM1 hvac hE
    (fun θ A hA hmean ↦ H206 r T K vK hvK hscale h31 hTd hK hē' j hj P hP0 hPle
      (fun A ↦ basePointPotential A 0) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) θ A hA
      hmean)
    hm hεδ hP0 hs₄ (by omega) hL (by omega) hμ hμ1 hNK hdvd hodd hN3 h4 hM he1 hε0
    (by linarith) h226 hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt

end AbelianGauge

end FlowStopConstants

section TunedFlowStopConstants

open Finset Matrix MeasureTheory ProbabilityTheory ExteriorAlgebra Filter Topology
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer SimpleGraph CubicalCell

/-- **REDUCTION on M1 and VAC: prop:term-remainder at the stop of the tuned trajectory, in the
print's units, with `𝒮`, `M₀`, `c_δ` bound after `α` and before `L`** (QED3.tex 31a47c5
l.14961–14971, l.14846–14852). PREMISES, named first and all standing: those of
`exists_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits` (M1, VAC, the kernel clause
and the remaining numerical premises), whose weaker-than-print items stand. BINDER ORDER: `α`
and the linear orders of the index types; `∃ 𝒮 ≥ 1, ∃ M₀, ∃ c_δ > 0`; `L` with its frame, the
basis, `κ_d`, `ε`; `∀ᶠ m`; `p`, `p₀`; `∃ ē`; then as that statement. Proof: the proof of that
statement with `exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits`. -/
theorem exists_constants_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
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
        Y θ A = Λ θ * chamberTerminalDensity (1 / 2) μk L (j + 1)
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1) e α
          (fun _ ↦ Real.pi / e) εv 0 (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) 𝔓
          (extendFamily _ (chamberFlowPairActivity (1 / 2) L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep (1 / 2) L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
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
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j + 1)) μk
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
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
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H₂c⟩ :=
    exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL8 hL2400 κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_flowStop_activityNorm_le_printedUnits (ρ := 1 / 2)
    (by norm_num) (by norm_num) L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα]
    with m Hm
  intro p p0
  obtain ⟨ē₁, hē₁, H₁⟩ := Hm p0
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂c L hL (le_trans (by norm_num) hL8) bE m p hε.le hεbar
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun {CP γP} hCP hγP hP {CF γF} hCF hγF
    r T K vK mbar c hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hstop j hj P hP0 hPle {e} he μk
    K' _ εv 𝔓 Y Λ cR cκ cfl wt _ hM1 hvac hεδ hs₄ hμ hμ1 hNK hdvd hodd hN3 h4 hM h226 hcκ0 hcfl
    hs₁ hs₂ hs₃ hcκ hwt ↦ ?_⟩
  obtain ⟨-, hE, -, hh, hne, hCb⟩ := H₁ r T K vK mbar c hcharge hvK hr hscale h31 hT hK hc hp0
    hmbar (hstop.trans (min_le_left _ _)) j hj he
  have hm0 : ‖(0 : ℂ)‖ ≤ e ^ (3 / 4 - 8 * ε) := by
    rw [norm_zero, he]
    exact Real.rpow_nonneg (Real.exp_pos _).le _
  exact H₂ hCP hγP hP hCF hγF r T K vK (by linarith) hscale h31 hT hK
    (hstop.trans (min_le_right _ _)) j hj P hP0 hPle rfl he μk (L ^ (j + 1) * L ^ m) K'
    (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1) εv 0
    (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) 𝔓
    (extendFamily _ (chamberFlowPairActivity (1 / 2) L m T K vK ε α κd bE mbar p0
      (tunedFlowMass (stopLevel L m r T K vK) L
        (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
        (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
        (chamberFlowMass L m T K vK ε α κd)
        (chamberFlowStep (1 / 2) L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) Y Λ cR cκ cfl κd
    (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
    (size (L * chamberFlowSide L m T K (j + 1))) wt hM1 hvac hE hm0 hεδ hs₄ hμ hμ1 hNK hdvd
    hodd hN3 h4 hM h226 hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt

end AbelianGauge

end TunedFlowStopConstants

section TowerConstants

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- REDUCTION on the remaining numerical premises of
`exists_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop` (named first, all standing: the
calibration premises `2 e C ℓ² P ≤ c_δ`, `4 C ℓ² P ≤ e^{-ε}`, the cube relations of `K'`, the
bounds on `M₀`, `𝒮`, `c_κ`, `c_fl`, the polymer sum and the weight `wt`). WEAKER THAN THE PRINT,
said first: every item of that statement stands (`ρ = 1/2`; `Y_*` the carrier's tower fine
density normalised at the periodic free operator; the external families `𝔓_i` parameters; `p₀`
before the threshold on `m`; the lattice-unit and continuity clauses not stated).

**The first clause of prop:term-remainder at the stop of the tuned trajectory, with the
constants before the blocking factor** (QED3.tex 31a47c5 l.14961–14971; "the conditions are
uniform in the cutoff", l.14846–14852): the conclusion of
`exists_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop`, with `∃ 𝒮 ≥ 1, ∃ M₀,
∃ c_δ > 0` bound after `α` and the linear orders of the index types and before `L`, the basis,
`κ_d`, `ε`, `p₀`, the threshold on `m`, `p` and `ē`: the premise `M₀ L^{k_*} ≤ L^{k_*} L^m` is a
condition on `m` at a constant fixed before it. -/
theorem exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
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
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE (j + 1)
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
            (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
            (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
            (Real.exp (-depthLogCharge L vK K))
            (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
            (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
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
              chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
              (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                depthMass L mbar K) 1).det.re /
            (chamberDiracC (n := 2) (ZMod.torusCast
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
              (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                depthMass L mbar K)
              (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
            ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
              (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) * (1 + δ) ∧
        ‖δ‖ ≤ 1 / 2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, HSc⟩ :=
    exists_constants_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, hL2400⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL1 : 1 < L := by omega
  have hL13 : 13 ≤ L := by omega
  refine ((exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower
      (ρ := 1 / 2) (by norm_num) (by norm_num) L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar
      hα p0).and (HSc L hL hL8
      hL2400 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα)).mono fun m hm ↦ ?_
  obtain ⟨HM, HS⟩ := hm
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := HM p
  obtain ⟨ē₂, hē₂, H2⟩ := HS p p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl
    h8 h4b he18 hpol hwt θ A hA hmean
  have hjK : j + 1 ≤ K := by
    rw [hj]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL (by linarith) hscale h31 hT hK).2.1
  have hpm : ∀ n s : ℕ, (L : ℝ) ^ n * depthMass L mbar (s + n) = depthMass L mbar s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [pow_succ, ← add_assoc, mul_assoc, mul_comm (L : ℝ), depthMass_succ_mul (NeZero.pos L),
        ih]
  have hμe := hpm (j + 1) (K - (j + 1))
  rw [Nat.sub_add_cancel hjK] at hμe
  have hμ0 : 0 < (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) _) (depthMass_pos hL1 hmbar K)
  have hμ1 : (L : ℝ) ^ (j + 1) * depthMass L mbar K ≤ 1 :=
    hμe.trans_le (depthMass_le_one hL1 hmbar _)
  obtain ⟨hcpos, hratio⟩ := det_chamberDiracC_one_div_det_seam_eq_ofReal
    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) (ρ := 1 / 2)
    (μ := depthMass L mbar K) (by norm_num) (depthMass_pos hL1 hmbar K)
    (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
  have key : ∀ (c' : ℝ) (x D T1 T2 : ℂ), 0 < c' → x = (c' : ℂ) → D = x * T2 → T2 = T1 →
      T1 = ((c'⁻¹ : ℝ) : ℂ) * D := by
    intro c' x D T1 T2 hc' hx hD hT
    subst hx hD hT
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc'.ne', Complex.ofReal_one, one_mul]
  have hfield : ∀ (s : ℝ) (B C : LatticeLink (Fin 3 → ZMod
      (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ)
      (φ : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) → ℝ),
      s • (B - gradient (Pi.single · 1) φ + C) =
        s • (B + C) + gradient (Pi.single · 1) (-(s • φ)) := by
    intro s B C φ
    rw [map_neg, map_smul]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have alg : ∀ (c' a : ℝ) (n : ℕ), c' * Real.exp (-(0 * (n : ℝ) ^ 3) + 0) * a = c' * a := by
    intro c' a n
    simp
  refine (H2 hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    (hstop.trans (min_le_right _ _)) j hj P hP0 hPle rfl
    ((L : ℝ) ^ (j + 1) * depthMass L mbar K) K' 0 (𝔓 (j + 1))
    (fun θ' A' ↦ towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE (j + 1)
        (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
        (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
        (Real.exp (-depthLogCharge L vK K))
        (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
        (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
        (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
          (A' + fun l : LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
            θ' l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
              ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))
    (fun _ ↦ ((((chamberDiracC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
            depthMass L mbar K) 1).det.re /
        (chamberDiracC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
            depthMass L mbar K)
          (linkPhaseC (Real.exp (-depthLogCharge L vK K))
            (chamberSeamField
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ : ℝ) : ℂ))
    (fun θ' ↦ ((chamberDiracC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
            depthMass L mbar K) 1).det.re /
        (chamberDiracC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
            depthMass L mbar K)
          (linkPhaseC (Real.exp (-depthLogCharge L vK K))
            (chamberSeamField
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
      ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
          (fun ν ↦ ((θ' ν + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) cκ cfl wt ?_ ?_ hδ1 hδ2 hμ0 hμ1 hK' hdvd hodd h3
    h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol hwt).1 θ A hA hmean
  · intro θ' A' hA' hmean'
    have h := H1 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
      (hstop.trans (min_le_left _ _)) 𝔓 h𝔓 j hj P hP0 hPle θ' A' hA' hmean'
    have hgauge := (congrArg (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE
      (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
      (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
      (Real.exp (-depthLogCharge L vK K))
      (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
      (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
      (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))
      (hfield (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ)) A' (fun l ↦ θ' l.dir /
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
        (basePointPotential A' 0))).trans (towerFineDensity_add_gradient hL _ _ _ _ _ _ _ _ _ _ _
        _ _ _)
    exact key _ _ _ _ _ hcpos hratio h hgauge
  · intro θ'
    have hv := twistCoarseRatio_vacuumNormalisation_eq_ofReal (L := L) (k := j + 1)
      (J := L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (ZMod.torusCast (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) hL1
      (by omega) (fun ν ↦ ZMod.torusCast_single _ ν) hμ0 hμ1
      (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
      (fun _ ↦ ((((chamberDiracC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
            depthMass L mbar K) 1).det.re /
        (chamberDiracC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
            depthMass L mbar K)
          (linkPhaseC (Real.exp (-depthLogCharge L vK K))
            (chamberSeamField
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ : ℝ) : ℂ))
      (fun _ ↦ ((chamberDiracC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
            depthMass L mbar K) 1).det.re /
        (chamberDiracC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
            depthMass L mbar K)
          (linkPhaseC (Real.exp (-depthLogCharge L vK K))
            (chamberSeamField
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹) (fun _ ↦ rfl) 0 0
      Complex.ofReal_zero.symm 0
      ((Finset.sum_eq_zero fun X _ ↦ h𝔓 (j + 1) X).trans Complex.ofReal_zero.symm) θ'
    exact hv.2.trans (congrArg Complex.ofReal (alg _ _ _))

/-- REDUCTION on the remaining numerical premises of
`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop` (named first, all
standing, among them `e_*^{1/4-9ε} ≤ 1/8`). WEAKER THAN THE PRINT, said first: the zero mark
`𝒞 = 0` only of "`Z_tm` has no zero on the polydisc" (l.18092–18093); `ρ = 1/2`; `Y_*` the
carrier's tower fine density at the zero external field `A_χ`; the items of the statement
composed stand. STRONGER at that point: the real part is positive, not only nonzero.

**The zero-mark terminal density has positive real part** (QED3.tex 31a47c5 l.18136–18139: "the
zero-mark denominator is nonzero"; eq:term-density-remainder l.14963–14969 with `ε₁ ≤ 1/16`,
l.14855–14861): at the stop level `j + 1 = k_*`, for every `θ` and every mean-zero real `A` with
`|curl A| ≤ P`, `0 < Re Y_*((L^{k_*})^{1/2}(A + c_θ))`. Proof: `Y_* = c⁻¹ R_θ (1 + δ)` with
`‖δ‖ ≤ 1/16` (`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop`),
`c > 0` (`det_chamberDiracC_one_div_det_seam_eq_ofReal`), `R_θ > 0`
(`twistCoarseRatio_antiperiodic_pos` at `μ_k = L^{k_*} m̄_K ∈ (0, 1]`), so
`Re Y_* ≥ c⁻¹ R_θ (1 - 1/16) > 0`. -/
theorem exists_constants_forall_re_towerFineDensity_pos_of_tunedFlowStop {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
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
      0 < (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE (j + 1)
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
            (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
            (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
            (Real.exp (-depthLogCharge L vK K))
            (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
            (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
            (chamberSeamField
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
            (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
              (A + fun l : LatticeLink (Fin 3 → ZMod
                  (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
                θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))).re := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, hL2400⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL1 : 1 < L := by omega
  have hL13 : 13 ≤ L := by omega
  refine (H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m hm p ↦ ?_
  obtain ⟨ē, hē, H'⟩ := hm p
  refine ⟨ē, hē, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl
    h8 h4b he18 hpol hwt θ A hA hmean
  obtain ⟨δ, hY, hδ⟩ := H' hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX
    hp0 hmbar hstop 𝔓 h𝔓 j hj P hP0 hPle K' cκ cfl wt hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ
    hcfl h8 h4b he18 hpol hwt θ A hA hmean
  have hjK : j + 1 ≤ K := by
    rw [hj]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL (by linarith) hscale h31 hT hK).2.1
  have hpm : ∀ n s : ℕ, (L : ℝ) ^ n * depthMass L mbar (s + n) = depthMass L mbar s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [pow_succ, ← add_assoc, mul_assoc, mul_comm (L : ℝ), depthMass_succ_mul (NeZero.pos L),
        ih]
  have hμe := hpm (j + 1) (K - (j + 1))
  rw [Nat.sub_add_cancel hjK] at hμe
  have hμ0 : 0 < (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) _) (depthMass_pos hL1 hmbar K)
  have hμ1 : (L : ℝ) ^ (j + 1) * depthMass L mbar K ≤ 1 :=
    hμe.trans_le (depthMass_le_one hL1 hmbar _)
  obtain ⟨hcpos, -⟩ := det_chamberDiracC_one_div_det_seam_eq_ofReal
    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) (ρ := 1 / 2)
    (μ := depthMass L mbar K) (by norm_num) (depthMass_pos hL1 hmbar K)
    (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
  have hx := mul_pos (inv_pos.2 hcpos) (twistCoarseRatio_antiperiodic_pos (ZMod.torusCast
    (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) hL1 (Nat.succ_pos j)
    (fun ν ↦ ZMod.torusCast_single _ ν) hμ0 hμ1 θ)
  rw [hY, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
  refine mul_pos hx ?_
  linarith [Complex.abs_re_le_norm δ, neg_abs_le δ.re]

end AbelianGauge

end TowerConstants
