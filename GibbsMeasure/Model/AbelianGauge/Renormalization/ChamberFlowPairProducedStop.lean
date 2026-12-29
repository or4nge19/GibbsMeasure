/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopConstants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderWilson

/-!
# prop:term-remainder at the stop of a produced trajectory

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) is stated "for a controlled real pair on
`R ∈ {R^*, LR^*}`", and thm:term-common-partition (l.15103–15149) applies it on the reference torus
to the pair `P_N(e)` tuned on the TOP torus: there the terminal mass is the top trajectory's `m_*`,
`|m_*| ≤ ⅛ e_*^{3/4-8ε}`, in general not `0` (eq:rgfl-reference-terminal-input, l.13806–13811), and
the terminal vacuum enters the remainder as `e^{-ε_k^v ℓ_*³}` (eq:term-density-remainder,
l.14963–14969). This file states the tower identity and the remainder at the stop of the trajectory
produced from ANY initial pair `(m_in, ε_in^v)` whose masses lie in the window up to and including
the stop (the mass clause of "controlled", l.13548–13550); the activity bound is
prop:rgfl-continuation (l.13603–13610) on the same torus. At a torus's own tuned pair the terminal
mass and vacuum are `0` (l.13650–13651), and the own-pair statements are the instances.

In `AffineSignedPerm`:

* `twistCoarseRatio_vacuumNormalisation_eq_ofReal_wilson`.

In `AbelianGauge`:

* `exists_chargeCeiling_chamberTerminalDensity_producedStop_twist_eq_mul_tower`.
* `exists_constants_forall_density_eq_mul_one_add_of_controlledFlowStop_printedUnits`.
* `exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStop`.
* `abs_vacuum_mul_pow_three_le`.

## References

* QED3.tex 31a47c5: l.13518, l.13548–13550, l.13603–13610, l.13650–13651, l.13806–13811,
  l.14140–14148, l.14835, l.14961–14971, l.15115–15121.
-/

@[expose] public section

noncomputable section

universe u

section VacuumWilson

open Matrix Finset ChamberDirac

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge AbelianGauge.Extraction

section Source

variable {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J)))
/-- **The vacuum normalisation at real data is the complex number of an explicit positive-ratio
real, at every Wilson parameter `ρ > 0`** (QED3.tex 31a47c5 l.14734, l.14754–14756; the vacuum
premise of prop:term-remainder, l.14961–14971): the form of
`twistCoarseRatio_vacuumNormalisation_eq_ofReal` (`ρ = 1/2`) at `ρ > 0`, the same proof. The
vacuum `ε_r` is any real number; at the stop of a produced trajectory it is the produced vacuum. -/
theorem twistCoarseRatio_vacuumNormalisation_eq_ofReal_wilson {ρ : ℝ} (hρ : 0 < ρ)
    (hL : 1 < L) (hk : 1 ≤ k)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (n : ℕ) {Cb F : Type*} [Zero F] (Pol : Finset (Finset Cb)) (𝔓 : Finset Cb → F → ℂ)
    (Λ : (Fin 3 → ℝ) → ℂ) (lam : (Fin 3 → ℝ) → ℝ) (hΛ : ∀ θ, Λ θ = lam θ) (εv : ℂ) (εr : ℝ)
    (hεv : εv = εr) (s : ℝ) (hs : ∑ X ∈ Pol, 𝔓 X 0 = s) (θ : Fin 3 → ℝ) :
    0 < (twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re ∧
    Λ θ * (Complex.exp (-(εv * (n : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
        ((twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
          (twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) =
      ((lam θ * Real.exp (-(εr * (n : ℝ) ^ 3) + s) *
          ((twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
            (twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) := by
  have key : ∀ a b : ℂ, 0 < a.re → 0 = a.im → 0 < b.re → 0 = b.im →
      0 < a.re / b.re ∧
      Λ θ * (Complex.exp (-(εv * (n : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) * (a / b)) =
        ((lam θ * Real.exp (-(εr * (n : ℝ) ^ 3) + s) * (a.re / b.re) : ℝ) : ℂ) := by
    intro a b ha hai hb hbi
    have ea : ((a.re : ℝ) : ℂ) = a :=
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hai)
    have eb : ((b.re : ℝ) : ℂ) = b :=
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hbi)
    have hab : a / b = ((a.re / b.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, ea, eb]
    refine ⟨div_pos ha hb, ?_⟩
    rw [hΛ θ, hεv, hs, hab]
    push_cast
    ring
  have h1 := Complex.pos_iff.1 (det_twistCoarseOperatorC_ofReal_pos p isHermitian_pauli
    pauli_mul_add_pauli_mul sum_smul_bondDirection_standard hρ standardWeights_pos
    (by norm_num) le_rfl hL hk hp hμ hμ1 (fun i ↦ θ i + Real.pi))
  have h2 := Complex.pos_iff.1 (det_twistCoarseOperatorC_ofReal_pos p isHermitian_pauli
    pauli_mul_add_pauli_mul sum_smul_bondDirection_standard hρ standardWeights_pos
    (by norm_num) le_rfl hL hk hp hμ hμ1 (fun _ ↦ Real.pi))
  exact key _ _ h1.1 h1.2 h2.1 h2.2

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @twistCoarseRatio_vacuumNormalisation_eq_ofReal := by
  intro _ _ _ _ _ p hL hk hp μ hμ hμ1 n Cb F _ Pol 𝔓 Λ lam hΛ εv εr hεv s hs θ
  exact twistCoarseRatio_vacuumNormalisation_eq_ofReal_wilson p (ρ := 1 / 2) (by norm_num) hL hk hp
    hμ hμ1 n Pol 𝔓 Λ lam hΛ εv εr hεv s hs θ

end Source

end AffineSignedPerm

end VacuumWilson

section ProducedStop

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace Matrix

open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph
  ExteriorAlgebra.WeightedEven

/-- WEAKER THAN THE PRINT, said first: the frame and the parameters of
`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_stop_eq_mul_tower` (the external
families `𝔓_i` parameters vanishing at the zero connection, the identity at the zero external field
only, the constant `c = det 𝒟_M[1] / det 𝒟_M[e^{i e_0 A_χ}]`, the continuity clause not stated, the
window `|m_i| ≤ w_i^m` below the stop a premise) and of
`exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow` (the carrier's photon constants;
one charge ceiling for each `m` and `p`). The left side is the print's `y_*` at the gauge-fixed
field `A^g + c_θ`, `A^g = A - ∇λ_A`, `λ_A = basePointPotential A 0`; the right side is read at the
same field.

**The stop density at `A^g + c_θ` of the trajectory produced from an initial pair is `c` times the
iterated box density of the fine weight from that pair** (QED3.tex 31a47c5 eq:term-iterated-density
l.14140–14148 at `𝒞_* = 0`, proof l.14191–14196; the density of prop:term-remainder, l.14866–14870):
at the stop level `j + 1 = k_*`, for every initial pair `(m_in, ε_in^v)` whose produced masses
satisfy `|m_i| ≤ e_i^{3/4-8ε}` below the stop, every `θ` and every mean-zero `A` with `|curl A| ≤ P
≤ (-log e_{k_*})^p`, the terminal density of level `k_*` (reference mass `L^{k_*} m̄_K`, charge
`e_{k_*}`, character `π/e_{k_*}`, the PRODUCED vacuum `ε^v_{k_*}` and mass `m_{k_*}`, family
`𝔓_{k_*}`, the pair activity along the produced masses) at `A^g + θ/(e_{k_*} N_*)` equals `c` times
the tower fine density from `(m_in, ε_in^v)` at `(L^{k_*})^{1/2}(A^g + c_θ)`. At the tuned pair the
produced vacuum and mass at the stop are `0` (thm:rgfl-terminal-zero-pair, l.13650–13651), and the
statement there is `exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower` (the
example below). Proof:
`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_stop_eq_mul_tower` at the field of the
admission clause `exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_producedStop_twist_eq_mul_tower
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) 0 =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          εIn
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          mIn
          (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A - gradient (Pi.single · 1) (basePointPotential A 0) +
              fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  have hL13 : 13 ≤ L := by
    have := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
    omega
  refine (exists_chargeCeiling_chamberTerminalDensity_flowPairNative_stop_eq_mul_tower hρ hρ1 L
    hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hb ↦ ?_
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := Hb
  obtain ⟨ē₂, hē₂, H2⟩ :=
    exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow hα0 hα1 L hL hL13 bE m p
      hε.le hεbar
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn
    hμ 𝔓 h𝔓 j hj P hP0 hPle θ A hA _ ↦ ?_⟩
  exact H1 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _)) mIn εIn hμ
    𝔓 h𝔓 j hj _
    (H2 r T K vK (by linarith) hscale h31 hT hK (hstop.trans (min_le_right _ _)) j hj P hP0 hPle
      (fun B ↦ basePointPotential B 0) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) θ A hA)

-- The statement at a torus's own tuned pair is the instance at that pair: there the produced
-- vacuum and mass at the stop are `0` and the produced masses are the tuned masses.
example : type_of% @exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower := by
  intro ρ hρ hρ1 L _ hL α hα0 hα1 κb _ bE hbE hLfl _ _ _ _ κd hκd1 hκd2 ε hε hεbar hα p0
  refine ((exists_chargeCeiling_chamberTerminalDensity_producedStop_twist_eq_mul_tower hρ hρ1 L hL
    hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).and
    (exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1.le L hL hα0 hα1 bE hbE
      hLfl κd hκd1 hκd2 ε hε hεbar hα)).mono fun m hm ↦ ?_
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := hm.1 p
  obtain ⟨ē₂, hē₂, H2⟩ := hm.2 p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle θ A hA hmean ↦ ?_⟩
  have hcg : ∀ (v₁ v₂ m₁ m₂ : ℂ) (X₁ X₂ : chamberFlowPairSpace L m T K vK ε α κd (j + 1)),
      v₁ = v₂ → m₁ = m₂ → X₁ = X₂ →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) v₁ m₁
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
          (extendFamily _ X₁.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) 0 =
        chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) v₂ m₂
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
          (extendFamily _ X₂.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) 0 := by
    intro v₁ v₂ m₁ m₂ X₁ X₂ h1 h2 h3
    subst h1 h2 h3
    rfl
  obtain ⟨hpair, hprod, -, hμt, hvt, -, hbd, -⟩ := H2 r T K vK mbar c _ rfl hc hvK hr hscale h31
    hT hK hcX hp0 hmbar (hstop.trans (min_le_right _ _))
  beta_reduce at hμt hbd
  have h18 : ∀ x y : ℝ, x ≤ 1 / 8 * y → 0 ≤ y → x ≤ y := fun x y h hy ↦ by linarith
  generalize hpr : chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r = pr
  obtain rfl := hpr.symm.trans hpair
  refine Eq.trans ?_ (H1 r T K vK mbar (by linarith) hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_left _ _)) _ _
    (fun i hi ↦ h18 _ _ (hbd i hi.le).1 (Real.rpow_nonneg (Real.exp_pos _).le _)) 𝔓 h𝔓 j hj P
    hP0 hPle θ A hA hmean)
  refine hcg 0 _ 0 _ _ _ ?_ ?_ (chamberFlowPairActivity_congr ρ L m T K vK ε α κd bE mbar p0
    (j + 1) fun i hi ↦ (congrArg Prod.fst (hprod i (by omega))).symm)
  · rw [hj]
    exact ((congrArg Complex.ofReal hvt).trans Complex.ofReal_zero).symm
  · rw [hj]
    exact ((congrArg Complex.ofReal hμt).trans Complex.ofReal_zero).symm

/-- **REDUCTION on M1 and VAC: prop:term-remainder at the stop of a CONTROLLED trajectory, in the
print's units, with `𝒮`, `M₀`, `c_δ` bound after `ρ` and `α` and before `L`, at every Wilson
parameter `0 < ρ ≤ 1`** (QED3.tex 31a47c5 l.14961–14971, "for a controlled real pair on `R ∈ {R^*,
LR^*}`"; the stop conditions are "uniform in the cutoff", l.14846–14852). PREMISES, named first and
all standing: M1, the density identity `Y(θ, A) = Λ(θ) y_*(A^g + c_θ; 0)` on `terminalSmall N P`,
`y_*` the stop density at the vacuum `ε^v`, the terminal mass `m_s` and the pair activity along the
mass sequence `μ`; VAC, the vacuum normalisation; the kernel clause; the window of `m_s`, `‖m_s‖ ≤
e^{3/4-8ε}`; the remaining numerical premises of
`exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits_wilson` (the polymer sum at
`κ_d`). DISCHARGED: the activity premise M2 along `μ`, by prop:rgfl-continuation (l.13603–13610,
`exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate`), from the window `|μ_i| ≤
e_i^{3/4-8ε}` for `i ≤ k_*`. This window is the mass clause of "controlled", "`|m_j| ≤ w_j^m`
throughout, including the stop" (l.13549–13550), with `w_j^m = e_j^{3/4-8ε}` (l.13518): the same
inequality at the same levels. Also discharged: the leg weight, the non-empty polymers and the cube
count. WEAKER THAN THE PRINT, besides the premises: the weaker-than-print items of both statements;
the frame of the second (odd `L`, the print's `c_fl L^{-3/8+6/200} ≤ 1/16` with `4^8 ≤ L` and `2400
≤ L^{1/8-3/400}`; `0 < ε ≤ 1/200`; `1 - ε < α`; an eventual cube exponent `m`; for each `p` and `p0`
one existential ceiling). GENERALISATION: the mass sequence and the terminal mass are any in the
window; the trajectory produced from an initial pair with `m_s = m_{k_*}` is one instance, the tuned
trajectory with `m_s = 0` another. BINDER ORDER: `ρ`, `α` and the linear orders; `∃ 𝒮 ≥ 1, ∃ M₀, ∃
c_δ > 0`; `L` with its frame, the basis, `κ_d`, `ε`; `∀ᶠ m`; `p`, `p0`; `∃ ē`; the photon constants,
`C^F`, `γ^F`; the data `r, T, K, v_K, m̄` and their hypotheses; `μ` and its window; `j`; `P`; `e`;
`μ_k, K', ε^v, m_s, 𝔓, Y, Λ, c_R, c_κ, c_fl, wt`; M1; VAC; the window of `m_s`; the remaining
premises. -/
theorem exists_constants_forall_density_eq_mul_one_add_of_controlledFlowStop_printedUnits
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
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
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
  filter_upwards [exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate hρ hρ1 L hL
    hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m Hm
  intro p p0
  obtain ⟨ē₁, hē₁, H₁⟩ := Hm p0
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂c L hL (le_trans (by norm_num) hL8) bE m p hε.le hεbar
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun {CP γP} hCP hγP hP {CF γF} hCF hγF
    r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ j hj P hP0 hPle {e} he μk
    K' _ εv ms 𝔓 Y Λ cR cκ cfl wt _ hM1 hvac hm hεδ hs₄ hμk hμk1 hNK hdvd hodd hN3 h4 hM h226
    hcκ0 hcfl hs₁ hs₂ hs₃ hcκ hwt ↦ ?_⟩
  have hE := (H₁ r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _)) μ hμ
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
    (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1)
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) Y Λ cR cκ cfl κd
    (fun g ↦ activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1)
    (size (L * chamberFlowSide L m T K (j + 1))) wt hM1 hvac hE hm hεδ hs₄ hμk hμk1 hNK hdvd
    hodd hN3 h4 hM h226 hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt


/-- REDUCTION on the remaining numerical premises of
`exists_constants_forall_density_eq_mul_one_add_of_controlledFlowStop_printedUnits` (named first,
all standing: the calibration premises `2 e C ℓ² P ≤ c_δ`, `4 C ℓ² P ≤ e^{-ε}`, the cube relations
of `K'`, the bounds on `M₀`, `𝒮`, `c_κ`, `c_fl`, the polymer sum and the weight `wt`) and on the
window `|m_i| ≤ e_i^{3/4-8ε}` for `i ≤ k_*` of the masses produced from `(m_in, ε_in^v)`, the mass
clause of "controlled" (l.13548–13550). WEAKER THAN THE PRINT, said first: `Y_*` the carrier's tower
fine density normalised at the periodic free operator (the constant `c`); the external families
`𝔓_i` parameters vanishing at the zero connection; `p₀` before the threshold on `m`; the
lattice-unit and continuity clauses not stated.

**prop:term-remainder at the stop of the trajectory produced from an initial pair, with its terminal
vacuum, at every Wilson parameter `0 < ρ < 1`** (QED3.tex 31a47c5 eq:term-density-remainder
l.14963–14969, `Y_*(A + c_θ) = e^{-ε_k^v ℓ_*³} R_θ^tw (1 + r_*)`, `|r_*| ≤ ε₁ = ½ e_*^{1/4-9ε}`;
eq:term-iterated-density l.14140–14148): at the stop level `j + 1 = k_*`, for every initial pair
`(m_in, ε_in^v)` in the window, every `θ` and every mean-zero real `A` with `|curl A| ≤ P`,
`Y_*((L^{k_*})^{1/2}(A + c_θ)) = c⁻¹ e^{-ε^v_{k_*} ℓ³} R_θ (1 + δ)` with `‖δ‖ ≤ ½ e_*^{1/4-9ε}`,
`Y_*` the tower fine density from `(m_in, ε_in^v)`, `ε^v_{k_*}` the produced vacuum at the stop, `ℓ
= L (L^m K'_{k_*})` and `R_θ` the antiperiodic coarse twist ratio at `μ_k = L^{k_*} m̄_K`. At the
tuned pair the produced vacuum at the stop is `0` (l.13650–13651) and the right side is that of
`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop`. Proof: the remainder at
the controlled stop along the produced masses with `m_s = m_{k_*}`, `ε^v = ε^v_{k_*}`; M1 from the
tower identity at the produced stop and the gauge invariance of the tower density; VAC from the
positivity of the twisted coarse determinants at real data. -/
theorem exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStop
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
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ mIn εIn : ℝ, (∀ i ≤ stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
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
            εIn
            (Real.exp (-depthLogCharge L vK K))
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
            mIn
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
            (Real.exp (-(chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) *
              ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3)) *
            ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
              (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
        ‖δ‖ ≤ 1 / 2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, HSc⟩ :=
    exists_constants_forall_density_eq_mul_one_add_of_controlledFlowStop_printedUnits hρ hρ1.le
      hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, hL2400⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL1 : 1 < L := by omega
  have hL13 : 13 ≤ L := by omega
  refine ((exists_chargeCeiling_chamberTerminalDensity_producedStop_twist_eq_mul_tower hρ hρ1 L hL
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).and (HSc L hL hL8 hL2400 bE hbE hLfl κd
      hκd1 hκd2 ε hε hεbar hα)).mono fun m hm ↦ ?_
  obtain ⟨HM, HS⟩ := hm
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := HM p
  obtain ⟨ē₂, hē₂, H2⟩ := HS p p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn
    hμ 𝔓 h𝔓 j hj P hP0 hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8 h4b
    he18 hpol hwt θ A hA hmean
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
    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) (ρ := ρ)
    (μ := depthMass L mbar K) hρ.le (depthMass_pos hL1 hmbar K)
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
  have alg : ∀ (c' x a : ℝ) (n : ℕ), c' * Real.exp (-(x * (n : ℝ) ^ 3) + 0) * a =
      c' * (Real.exp (-(x * (n : ℝ) ^ 3)) * a) := by
    intro c' x a n
    rw [add_zero, mul_assoc]
  have hmS : ‖(((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1)).1 : ℝ) : ℂ)‖ ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hμ (j + 1) hj.le
  refine (H2 hCP hγP hLan hCF hγF r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_right _ _))
    (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) hμ j hj P hP0 hPle
    rfl ((L : ℝ) ^ (j + 1) * depthMass L mbar K) K'
    ((chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) : ℝ) : ℂ)
    (((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1)).1 : ℝ) : ℂ)
    (𝔓 (j + 1))
    (fun θ' A' ↦ towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
        (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0) εIn
        (Real.exp (-depthLogCharge L vK K))
        (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K) mIn
        (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
          (A' + fun l : LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
            θ' l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
              ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))
    (fun _ ↦ ((((chamberDiracC (n := 2) (ZMod.torusCast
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
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ : ℝ) : ℂ))
    (fun θ' ↦ ((chamberDiracC (n := 2) (ZMod.torusCast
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
      (Real.exp (-(chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) *
        ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3)) *
      ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
          (fun ν ↦ ((θ' ν + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)))
    cκ cfl wt ?_ ?_ hmS hδ1 hδ2 hμ0 hμ1 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol
    hwt).1 θ A hA hmean
  · intro θ' A' hA' hmean'
    have h := H1 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _)) mIn
      εIn (fun i hi ↦ hμ i hi.le) 𝔓 h𝔓 j hj P hP0 hPle θ' A' hA' hmean'
    have hgauge := (congrArg (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE
      (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0) εIn
      (Real.exp (-depthLogCharge L vK K))
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K) mIn
      (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))
      (hfield (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ)) A' (fun l ↦ θ' l.dir /
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
        (basePointPotential A' 0))).trans (towerFineDensity_add_gradient hL _ _ _ _ _ _ _ _ _ _ _
        _ _ _)
    exact key _ _ _ _ _ hcpos hratio h hgauge
  · intro θ'
    have hv := twistCoarseRatio_vacuumNormalisation_eq_ofReal_wilson (L := L) (k := j + 1)
      (J := L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (ZMod.torusCast (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) hρ hL1
      (by omega) (fun ν ↦ ZMod.torusCast_single _ ν) hμ0 hμ1
      (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
      (fun _ ↦ ((((chamberDiracC (n := 2) (ZMod.torusCast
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
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ : ℝ) : ℂ))
      (fun _ ↦ ((chamberDiracC (n := 2) (ZMod.torusCast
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
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹)
      (fun _ ↦ rfl)
      ((chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) : ℝ) : ℂ)
      (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1)) rfl 0
      ((Finset.sum_eq_zero fun X _ ↦ h𝔓 (j + 1) X).trans Complex.ofReal_zero.symm) θ'
    exact hv.2.trans (congrArg Complex.ofReal (alg _ _ _ _))


/-- **The vacuum term at a stop is below the remainder scale** (QED3.tex 31a47c5, proof of
thm:term-common-partition l.15115–15121: "Its terminal vacuum and eq:term-stop-conditions give, at
either stop, `|ε_k^v| ℓ_*³ ≤ 5 c_fl e_*^{1/4-6ε} ℓ_*³ ≤ ¼ e_*^{1/4-7ε} ≤ e_*^{1/4-9ε}`"): for
`0 < e ≤ 1`, `ε ≥ 0`, `C₀, c_κ ≥ 0`, `c ≤ c_fl`, `ℓ ≥ 0`, a vacuum with `|ε^v| ≤ 5 c e^{1/4-6ε}` and
the second stop condition `4 (2 C₀ + c_κ + 5 c_fl + 6) ℓ³ ≤ e^{-ε}` (l.14835):
`|ε^v ℓ³| ≤ e^{1/4-9ε}`. -/
theorem abs_vacuum_mul_pow_three_le {εv c cfl C cκ e ε ℓ : ℝ} (hℓ : 0 ≤ ℓ) (he0 : 0 < e)
    (he1 : e ≤ 1) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hcκ : 0 ≤ cκ) (hc : c ≤ cfl)
    (hv : |εv| ≤ 5 * c * e ^ (1 / 4 - 6 * ε))
    (h4 : 4 * (2 * C + cκ + 5 * cfl + 6) * ℓ ^ 3 ≤ e ^ (-ε)) :
    |εv * ℓ ^ 3| ≤ e ^ (1 / 4 - 9 * ε) := by
  have hℓ3 : 0 ≤ ℓ ^ 3 := pow_nonneg hℓ 3
  have hx : 0 ≤ e ^ (1 / 4 - 6 * ε) := Real.rpow_nonneg he0.le _
  have h20 : 20 * cfl * ℓ ^ 3 ≤ e ^ (-ε) := by
    nlinarith [mul_nonneg hC hℓ3, mul_nonneg hcκ hℓ3]
  have hmul : e ^ (-ε) * e ^ (1 / 4 - 6 * ε) = e ^ (1 / 4 - 7 * ε) := by
    rw [← Real.rpow_add he0]
    congr 1
    ring
  have hmono : e ^ (1 / 4 - 7 * ε) ≤ e ^ (1 / 4 - 9 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge he0 he1 (by linarith)
  rw [abs_mul, abs_of_nonneg hℓ3]
  calc |εv| * ℓ ^ 3 ≤ 5 * c * e ^ (1 / 4 - 6 * ε) * ℓ ^ 3 := mul_le_mul_of_nonneg_right hv hℓ3
    _ ≤ 5 * cfl * e ^ (1 / 4 - 6 * ε) * ℓ ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx) hℓ3
    _ = 1 / 4 * (20 * cfl * ℓ ^ 3) * e ^ (1 / 4 - 6 * ε) := by ring
    _ ≤ 1 / 4 * e ^ (-ε) * e ^ (1 / 4 - 6 * ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h20 (by norm_num)) hx
    _ = 1 / 4 * e ^ (1 / 4 - 7 * ε) := by rw [mul_assoc, hmul]
    _ ≤ e ^ (1 / 4 - 7 * ε) := by linarith [Real.rpow_nonneg he0.le (1 / 4 - 7 * ε)]
    _ ≤ e ^ (1 / 4 - 9 * ε) := hmono

end AbelianGauge

end ProducedStop
