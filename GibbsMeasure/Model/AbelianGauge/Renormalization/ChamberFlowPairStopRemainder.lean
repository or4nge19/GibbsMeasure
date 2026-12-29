/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairIntegratedStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderPrintUnits

/-!
# The activity premise of the terminal remainder at the stop of the tuned trajectory

QED3.tex 31a47c5 lem:terminal-common-perturbation (l.14899–14902) takes, at the stop, the activity
bound and the mass bound of the controlled trajectory (l.13547–13550). The print-units remainder
`exists_forall_density_eq_mul_one_add_of_flowStop_printedUnits` takes them as premises (M2) on an
abstract activity. This file states them in the letters of that statement at the trajectory along
the tuned masses, and composes the two:

* `AbelianGauge.exists_chargeCeiling_flowStop_activityNorm_le_printedUnits`: M2 and its side
  conditions (leg weight, non-empty polymers, cube count) at the stop, with `m_{k_*} = 0`.
* `AbelianGauge.exists_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits`: REDUCTION on
  M1 and VAC; the remainder at the stop of the tuned trajectory in the print's units.

## References

* QED3.tex 31a47c5: l.13547–13550, l.13647–13664, l.14899–14902, l.14961–14971.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory ExteriorAlgebra Filter Topology
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer SimpleGraph CubicalCell

section FlowPairStopRemainder

/-- **The activity premise M2 of the terminal remainder at the stop of the tuned trajectory, in the
letters of the print-units remainder** (QED3.tex 31a47c5 lem:terminal-common-perturbation
l.14899–14902; the controlled trajectory l.13547–13550; thm:rgfl-terminal-zero-pair l.13647–13664).
WEAKER THAN THE PRINT, said first: the frame of
`exists_chargeCeiling_activityNorm_chamberFlowPairActivity_tunedFlowMass_le_of_rate` (odd `L`, the
print's `c_fl L^{-3/8+6/200} ≤ 1/16` of l.13377 with the two hypotheses `4^8 ≤ L` and
`2400 ≤ L^{1/8-3/400}`, which follow from it by arithmetic, not proved in this file; `1 - ε < α`;
an eventual cube exponent `m`; for each `p0` an existential ceiling asked of `e_{k_*}`; the data
conditions with `v_K ≥ 15`), with its weaker-than-print items; against the frame of
`exists_forall_density_eq_mul_one_add_of_flowStop_printedUnits` (odd `L ≥ 13`, every `m`,
`0 ≤ ε`) the conditions on `m`, `ε` and `α` are stronger. NOT GIVEN: the polymer-sum premise
on the constant `c_κ` of that statement. LETTERS FIXED BY EQUATIONS against that statement: `j + 1 =
k_*`, `e = e_{k_*} = exp(-v̂_{K-k_*})` (an equation hypothesis), `N = L (L^m K'_{k_*})`,
`sc = L^{k_*} L^m`, the cube torus `(ℤ/L K'_{k_*})³`, the polymers `Pol` its connected polymers,
`h = activityLegWeight (e^{-1/4}) (e^{-1/4+ε})`, `κ = κ_d`, `d = size (L K'_{k_*})`, the activity
`𝓔` the extension by zero of the pair activity of the trajectory along the tuned masses `m_j`, and
`m_s = m_{k_*}`. CONCLUSION: `m_{k_*} = 0` (l.13649–13650); `‖𝓔‖_{h, κ_d, d, Dom_{k_*}} ≤
e^{1/4-7ε}`; `‖m_{k_*}‖ ≤ e^{3/4-8ε}`; `e^{-1/4+ε} ≤ h g` for every leg `g`; every connected
polymer is non-empty; `card (ℤ/L K'_{k_*})³ ≤ N³`. Proof: the stop form at the tuned masses at the
level `j + 1 ≤ k_*`; `e ≤ 1`. -/
theorem exists_chargeCeiling_flowStop_activityNorm_le_printedUnits
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ {e : ℝ}, e = Real.exp (-depthLogCharge L vK (K - (j + 1))) →
      tunedFlowMass (stopLevel L m r T K vK) L
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
          (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
          (j + 1) = 0 ∧
      activityNorm (fun g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
          (size (L * chamberFlowSide L m T K (j + 1)))
          (connectionDomain (ι := Fin 3) (L ^ (j + 1))
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
            (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0))
            (j + 1)).1.1) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) ∧
      ‖((tunedFlowMass (stopLevel L m r T K vK) L
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
          (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
          (j + 1) : ℝ) : ℂ)‖ ≤ e ^ (3 / 4 - 8 * ε) ∧
      (∀ g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        e ^ (-(1 / 4) + ε) ≤ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) ∧
      (∀ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)), Z.Nonempty) ∧
      (Fintype.card (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1))) : ℝ) ≤
        ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_activityNorm_chamberFlowPairActivity_tunedFlowMass_le_of_rate
    hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m Hm
  intro p0
  obtain ⟨ē, hē, H⟩ := Hm p0
  refine ⟨ē, hē, fun r T K vK mbar c hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hstop j hj {e}
      he ↦
    ?_⟩
  have HS := H r T K vK mbar c _ rfl hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hstop
  dsimp only at HS
  subst he
  obtain ⟨h0, HB⟩ := HS
  obtain ⟨hE, hm⟩ := HB j hj.le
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
  refine ⟨?_, hE, hm, fun g ↦ ?_, fun Z hZ ↦ ?_, ?_⟩
  · rw [hj]
    exact h0
  · rw [h14]
    exact hw _
  · obtain ⟨⟨x, hx⟩⟩ := (mem_connectedPolymers.1 hZ).nonempty
    exact ⟨x, Finset.mem_coe.1 hx⟩
  · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hle : L * chamberFlowSide L m T K (j + 1) ≤
        L * (L ^ m * chamberFlowSide L m T K (j + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _))
    exact_mod_cast Nat.pow_le_pow_left hle 3

/-- **REDUCTION on M1 and VAC: prop:term-remainder at the stop of the TUNED trajectory, in the
print's units, with the activity premise M2 discharged** (QED3.tex 31a47c5 l.14961–14971; the
trajectory bounds l.13547–13550, l.14899–14902; thm:rgfl-terminal-zero-pair l.13647–13664).
PREMISES, named first: M1, the density identity `Y(θ, A) = Λ(θ) y_*(A^g + c_θ; 0)` on
`terminalSmall N P` with `y_*` the stop density of the trajectory along the tuned masses (mass
`m_{k_*} = 0`, polymers the connected polymers, activity the extension by zero of the trajectory's
pair activity); VAC, the vacuum normalisation; the kernel clause and the remaining numerical
premises of `exists_forall_density_eq_mul_one_add_of_flowStop_printedUnits` (with the polymer sum
at `κ_d`). NOT the source statement. DISCHARGED: that statement's premises on the activity norm, the
mass at the stop, the leg weight, the non-empty polymers and the cube count, by
`exists_chargeCeiling_flowStop_activityNorm_le_printedUnits` at `ρ = 1/2`. WEAKER THAN THE PRINT,
besides the premises: the weaker-than-print items of both statements; the frame of the second
(odd `L`, the print's `c_fl L^{-3/8+6/200} ≤ 1/16` with `4^8 ≤ L` and `2400 ≤ L^{1/8-3/400}`, which
follow from it by arithmetic, not proved in this file; `0 < ε ≤ 1/200`; `1 - ε < α`; an eventual
    cube
exponent `m`; for each `p` and `p0` one existential ceiling; the data conditions with `v_K ≥ 15`).
    BINDER ORDER: the fixed parameters; `κ_d`; `ε`; `∀ᶠ m`; `p` (the exponent of
`P ≤ (-log e_*)^p`) and `p0` (the radius exponent of the flow); `∃ ē, 𝒮, M₀, c_δ`; the photon
constants, `C^F`, `γ^F`; the data `r, T, K, v_K, m̄, c` and their hypotheses; `j` with `j + 1 =
    k_*`;
`P`; `e = e_*`; `μ_k, K', ε^v, 𝔓, Y, Λ, c_R, c_κ, c_fl` and the weight `wt`; M1; VAC; the remaining
premises. CONCLUSION: that of `exists_forall_density_eq_mul_one_add_of_flowStop_printedUnits` at
`N = L (L^m K'_{k_*})` (print units, and its lattice-unit form). -/
theorem exists_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∀ p p0 : ℝ,
    ∃ ē : ℝ, 0 < ē ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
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
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_flowStop_activityNorm_le_printedUnits (ρ := 1 / 2)
    (by norm_num) (by norm_num) L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα]
    with m Hm
  intro p p0
  obtain ⟨ē₁, hē₁, H₁⟩ := Hm p0
  obtain ⟨ē₂, hē₂, 𝒮, h𝒮, M₀, cδ, hcδ, H₂⟩ :=
    exists_forall_density_eq_mul_one_add_of_flowStop_printedUnits hα0 hα1 L hL
      (le_trans (by norm_num) hL8) bE m p hε.le hεbar
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, 𝒮, h𝒮, M₀, cδ, hcδ, fun {CP γP} hCP hγP hP {CF γF} hCF hγF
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

end FlowPairStopRemainder

end AbelianGauge
