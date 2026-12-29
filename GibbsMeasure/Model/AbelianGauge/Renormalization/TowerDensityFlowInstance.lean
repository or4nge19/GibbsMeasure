/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityReduction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTowerDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCalibration

/-!
# The reduction of the flow's density to the tower, in the frame of the pair trajectory

QED3_supplement.tex l.4968–4994 (Proposition 6.3, proof, Steps 1 and 2): the number `𝗓_k` is
read from the density `𝓕_k` of the flow (l.4985–4994), which Step 1 identifies with
`𝐓_{k-1} ⋯ 𝐓_0 𝓕_0` on `Dom_k` (l.4981). This file states the reduction
`towerDensity_eq_of_stepTransform` and its reading form
`quadraticReading_val_eq_towerReading_of_stepTransform` in the frame of the carrier's pair
trajectory: the stop `t = k_*`, the terminal torus `N_t = L (L^m K'_t)`, the photon domains
`Dom_{t-d}` and the box radii `v̂_{K-(t-1-d)}^{p₀}` of the trajectory on the sides of the tower,
the level-zero charge `e_0 = e^{-v̂_K}` and the antiperiodic character `π / e_0`.

* `AbelianGauge.chamberInputDensity_congr_of_apply_eq`: the input density depends on the
  activity only through its values at the photon pair `(H_k A, C)` and on the external family
  only through `∑_{X ∈ 𝒫} 𝔓(X, C)` (the density twin of
  `chamberTerminalDensity_congr_of_apply_eq`).
* `AbelianGauge.inv_towerCurlScale_smul_pi_div_exp_neg_depthLogCharge`: the character of the
  tower at level `i`, `c_i⁻¹ π / e_0`, is the trajectory's, `π / e_i`.
* `AbelianGauge.exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow`: the REDUCTION in
  the trajectory's frame, with the domain preservation discharged and the step data of the tower
  written as the trajectory's. Its two premises (the step at the levels `1 ≤ i < t` and the step
  at level zero, for the family `F`) are NOT discharged: the carrier identifies the outputs of
  its exact steps with the trajectory's densities for the INTEGRATED densities only
  (`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_succ_eq_setIntegral`,
  `exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral`), and the
  family `F` is abstract here.

## References

* QED3_supplement.tex: Proposition 6.3, proof, Steps 1 and 2 (l.4968–4994).
* QED3.tex (31a47c5): prop:photon-domain-preservation (l.6254–6270),
  eq:rg-step-input-density (l.10650–10658), eq:rg-step-block-transformation (l.10666–10682),
  eq:rgnl-exact-step (l.12702–12706).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction Polymer

/-! ### The input density reads the activity at the photon pair only -/

/-- **The input density reads the activity at the photon pair only** (QED3.tex 31a47c5
eq:rg-step-input-density l.10650–10658: the input density contains the activities only through
`I_k^x[m, 𝓔](𝒜, C)`, `𝒜 = H_k^ph A`, and the external family only through
`∑_{X ∈ 𝒫} 𝔓_k(X, C)`): two activities that agree at `(H_k A, C)` on every polymer and two
external families with the same sum over `𝒫` give the same density `𝓕_k^x(A, C)`, as elements of
the even algebra. The density twin of `chamberTerminalDensity_congr_of_apply_eq`. -/
theorem chamberInputDensity_congr_of_apply_eq (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 𝔓' : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 𝓔' : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (h𝓔' : ∀ X ζ, 𝓔' X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (h𝔓 : ∑ X ∈ Pol, 𝔓 X C = ∑ X ∈ Pol, 𝔓' X C)
    (hE : ∀ X, 𝓔 X (chamberPhotonField L k N hT A, C) = 𝓔' X (chamberPhotonField L k N hT A, C)) :
    chamberInputDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
      chamberInputDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓' 𝓔' h𝓔' A C := by
  have hI : chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔
      (chamberPhotonField L k N hT A) C =
      chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔'
        (chamberPhotonField L k N hT A) C := by
    unfold chamberStepInteraction
    simp only [hE]
  unfold chamberInputDensity
  rw [h𝔓]
  congr 1
  exact Subtype.ext hI

/-! ### The step data of the tower are the trajectory's -/

/-- **The character of the tower at level `i` is the trajectory's** (QED3.tex 31a47c5
eq:rgfl-physical-scales l.13340, `e_j = e √a_j`, and l.13421, `e_{j+1} = √L e_j`): for `i ≤ K`,
`c_i⁻¹ (π / e^{-v̂_K}) = π / e^{-v̂_{K-i}}` with `c_i = towerCurlScale L (Fin 3) i`, from
`e^{-v̂_K} c_i = e^{-v̂_{K-i}}` (`exp_neg_depthLogCharge_mul_towerCurlScale`). -/
theorem inv_towerCurlScale_smul_pi_div_exp_neg_depthLogCharge {L : ℕ} [NeZero L] (vK : ℝ)
    {K i : ℕ} (hi : i ≤ K) :
    (towerCurlScale L (Fin 3) i)⁻¹ •
        (fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) =
      fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i)) := by
  have h := exp_neg_depthLogCharge_mul_towerCurlScale (L := L) (vK := vK) (Nat.sub_le K i)
  rw [Nat.sub_sub_self hi] at h
  funext I
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← h]
  ring

/-! ### The reduction in the frame of the pair trajectory -/

/-- GENERALISATION of `exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow` to every
level `0 < t ≤ k_*` (QED3_supplement.tex 4c4750b l.4979–4981: the identity holds on `Dom_k` at
every level `k ≤ k_*(R)`), the charge ceiling asked of `e_t`; the case `t = k_*` is that
statement, whose text follows.

**REDUCTION of the flow's density at level `t` to the density of the tower, in the frame of
the pair trajectory** (QED3_supplement.tex l.4968–4994: `𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0` on `Dom_k`,
l.4981, and `𝗓_k` read from `𝓕_k`, l.4985–4994) — NOT the source statement: the family `F` is
abstract. PREMISES, named first: `hstep` (for `d < t - 1` and `A' ∈ Dom_{t-d}`, `F d A'` is the
block transformation of level `t - 1 - d`, at the radius `v̂_{K-(t-1-d)}^{p₀}`, the charge
`e_{t-1-d}`, the character `π / e_{t-1-d}` and the zero external connection, of `F (d + 1)` at
the photon block fields; at the trajectory's densities this is the exact step with its output
identified with the next density, which the carrier proves for the integrated densities only)
and `hbase` (`F (t - 1)` is `s₀` times the left side of the level-zero step at `e_0 = e^{-v̂_K}`,
`π / e_0`, the radius `v̂_K^{p₀}` and any external family `𝔓`). WEAKER than the print, said
first: the charge ceiling `ē` asked of `e_t` is existential, chosen before `m` and the data; the
hypotheses of prop:rgfl-scales (l.13403–13431), `v_K > 0`, `m ≥ 1`, odd `L ≥ 13` with
`L^{3/4} ≥ 8/3`. DISCHARGED: the domain preservation, by
`exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow`; the tower's charge
`e_0 c_i` and character `c_i⁻¹ π / e_0` at level `i` are the trajectory's `e_i` and `π / e_i`.
CONCLUSION, for every `A ∈ Dom_t`: `F 0 A = s₀ e^{∑_X 𝔓(X, 0)} 𝓕_t((L^t)^{1/2} A)`, the density
`towerDensity` of `t` steps on `N_t = L (L^m K'_t)` with the trajectory's radii; and for
`s₀ ≠ 0` the reading of `F 0 A` at every vector is `towerReading` at `(L^t)^{1/2} A`. Every real
lattice mass, reference mass and vacuum energy; no integrability premise. -/
theorem exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow_of_le (L : ℕ) [NeZero L]
    (hL : Odd L) (hL13 : 13 ≤ L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p0 : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (m r T K : ℕ) (vK : ℝ), 1 ≤ m → 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      ∀ t, t ≤ stopLevel L m r T K vK → 0 < t → Real.exp (-depthLogCharge L vK (K - t)) ≤ ē →
      ∀ (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ))
        (pb : ℕ → ℝ),
      (∀ d, Dom d = chamberPhotonDomain L (t - d)
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
          (L ^ (t - d)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (t - d)))) ε α) →
      (∀ d, pb d = depthLogCharge L vK (K - (t - 1 - d)) ^ p0) →
      ∀ (F : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ) →
          WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) × (Fin 2 ⊕ Fin 2)) ×ₗ
              Fin 2)) 1)
        (ρ μ : ℝ) (εv : ℂ) (mf : ℝ) (s₀ : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L *
          towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1)))) (Fin 3) → ℂ) → ℂ)
        (h₀ : L ^ 0 * (L * towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1)) =
          L * towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))
        (h₁ : L * towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1) =
          L ^ 0 * (L * towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))),
      (∀ d, d < t - 1 → ∀ A' ∈ Dom d,
        F d A' = stepTransform (s := Fin 2 ⊕ Fin 2) 1 (pb d)
          (torusBlockIndex L (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d))
          (chamberStepBlockPhase L (t - 1 - d)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
            (Real.exp (-depthLogCharge L vK (K - (t - 1 - d))))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (t - 1 - d)))) A' 0)
          (1 / L) L
          (chamberStepOutgoingPhase L (t - 1 - d)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
            (Real.exp (-depthLogCharge L vK (K - (t - 1 - d)))) A')
          (fun ζ : (Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) ×
              κb ⊕ NoncentralFace (Fin 3) L
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) → ℝ ↦
            F (d + 1) (chamberBlockField L
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) (t - 1 - d) bE A' ζ))) →
      (∀ A' ∈ Dom (t - 1), F (t - 1) A' = s₀ •
        stepTransform (s := Fin 2 ⊕ Fin 2) 1 (pb (t - 1))
          (fun x : ChamberSite (L ^ 0 * (L *
              towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))) ↦
            torusBlockIndex L (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))
              (siteCast h₀ x.1))
          (fun x ↦ chamberStepBlockPhase L 0
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) A' 0 (siteCast h₀ x.1))
          (1 / L) L
          (chamberStepOutgoingPhase L 0
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))
            (Real.exp (-depthLogCharge L vK K)) A')
          (fun z ↦ chamberLevelZeroDensity ρ μ
            (L ^ 0 * (L * towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1)))
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) εv mf Pol 𝔓
            (linkTransport h₁ (chamberBlockField L
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1)) 0 bE A' z))
            (connectionScale L (L ^ 0)
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1)) (0, 0)).1)) →
      ∀ A ∈ Dom 0,
        F 0 A = (s₀ * Complex.exp (∑ X ∈ Pol, 𝔓 X 0)) •
            towerDensity L bE ρ (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) μ εv mf (t - 1)
              (L * (L ^ m * chamberFlowSide L m T K t)) (fun k ↦ pb k)
              (towerCurlScale L (Fin 3) t • A) ∧
          (s₀ ≠ 0 → ∀ v : (Fin 3 → ZMod (towerSize L
              (L * (L ^ m * chamberFlowSide L m T K t)) 0)) × (Fin 2 ⊕ Fin 2) → ℂ,
            quadraticReading v (WeightedEven.val _ 1 (F 0 A)) =
              towerReading L bE ρ (Real.exp (-depthLogCharge L vK K))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) μ εv mf (t - 1)
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) 0) (fun k ↦ pb k)
                (towerCurlScale L (Fin 3) t • A) v) := by
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow_of_le
    L hL hL13 hL38 hε hε' hα0 hα1 bE p0
  refine ⟨ē, hē, fun m r T K vK hm hvK hscale h31 hT hK t ht ht0 hstop Dom pb hDom hpb F ρ μ εv
    mf s₀ Cb Pol 𝔓 h₀ h₁ hstep hbase ↦ ?_⟩
  have htK : t ≤ K :=
    ht.trans (chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK hscale h31 hT hK).2.1
  have hq : ∀ i, i ≤ K → Real.exp (-depthLogCharge L vK K) * towerCurlScale L (Fin 3) i =
      Real.exp (-depthLogCharge L vK (K - i)) := fun i hi ↦ by
    have h := exp_neg_depthLogCharge_mul_towerCurlScale (L := L) (vK := vK) (Nat.sub_le K i)
    rwa [Nat.sub_sub_self hi] at h
  have hc : towerCurlScale L (Fin 3) (t - 1 + 1) = towerCurlScale L (Fin 3) t := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
  intro A hA
  have hF := towerDensity_eq_of_stepTransform L bE ρ (Real.exp (-depthLogCharge L vK K))
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) μ εv mf (t - 1)
    (L * (L ^ m * chamberFlowSide L m T K t)) F Dom pb s₀ Pol 𝔓 h₀ h₁
    (fun d hd A' hA' ↦ by
      rw [hq (t - 1 - d) (by omega),
        inv_towerCurlScale_smul_pi_div_exp_neg_depthLogCharge vK (by omega : t - 1 - d ≤ K)]
      exact hstep d hd A' hA')
    hbase
    (fun d hd A' hA' ζ hζ ↦ by
      rw [hDom] at hA' ⊢
      rw [hpb] at hζ
      exact H m r T K vK hm hvK hscale h31 hT hK t ht hstop d (by omega) A' hA' ζ hζ)
    A hA
  rw [hc] at hF
  refine ⟨hF, fun hs₀ v ↦ ?_⟩
  have hR := quadraticReading_val_eq_towerReading_of_stepTransform L bE ρ
    (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) μ
    εv mf (t - 1) (L * (L ^ m * chamberFlowSide L m T K t)) F Dom pb hs₀ Pol 𝔓 h₀ h₁
    (fun d hd A' hA' ↦ by
      rw [hq (t - 1 - d) (by omega),
        inv_towerCurlScale_smul_pi_div_exp_neg_depthLogCharge vK (by omega : t - 1 - d ≤ K)]
      exact hstep d hd A' hA')
    hbase
    (fun d hd A' hA' ζ hζ ↦ by
      rw [hDom] at hA' ⊢
      rw [hpb] at hζ
      exact H m r T K vK hm hvK hscale h31 hT hK t ht hstop d (by omega) A' hA' ζ hζ)
    A hA v
  rw [hc] at hR
  exact hR

/-- **REDUCTION of the flow's density at the stop to the density of the tower, in the frame of
the pair trajectory** (QED3_supplement.tex l.4968–4994: `𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0` on `Dom_k`,
l.4981, and `𝗓_k` read from `𝓕_k`, l.4985–4994) — NOT the source statement: the family `F` is
abstract. PREMISES, named first: `hstep` (for `d < t - 1` and `A' ∈ Dom_{t-d}`, `F d A'` is the
block transformation of level `t - 1 - d`, at the radius `v̂_{K-(t-1-d)}^{p₀}`, the charge
`e_{t-1-d}`, the character `π / e_{t-1-d}` and the zero external connection, of `F (d + 1)` at
the photon block fields; at the trajectory's densities this is the exact step with its output
identified with the next density, which the carrier proves for the integrated densities only)
and `hbase` (`F (t - 1)` is `s₀` times the left side of the level-zero step at `e_0 = e^{-v̂_K}`,
`π / e_0`, the radius `v̂_K^{p₀}` and any external family `𝔓`). WEAKER than the print, said
first: the charge ceiling `ē` asked of `e_t` is existential, chosen before `m` and the data; the
hypotheses of prop:rgfl-scales (l.13403–13431), `v_K > 0`, `m ≥ 1`, odd `L ≥ 13` with
`L^{3/4} ≥ 8/3`. DISCHARGED: the domain preservation, by
`exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow`; the tower's charge
`e_0 c_i` and character `c_i⁻¹ π / e_0` at level `i` are the trajectory's `e_i` and `π / e_i`.
CONCLUSION, for every `A ∈ Dom_t`: `F 0 A = s₀ e^{∑_X 𝔓(X, 0)} 𝓕_t((L^t)^{1/2} A)`, the density
`towerDensity` of `t` steps on `N_t = L (L^m K'_t)` with the trajectory's radii; and for
`s₀ ≠ 0` the reading of `F 0 A` at every vector is `towerReading` at `(L^t)^{1/2} A`. Every real
lattice mass, reference mass and vacuum energy; no integrability premise. -/
theorem exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow (L : ℕ) [NeZero L]
    (hL : Odd L) (hL13 : 13 ≤ L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p0 : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (m r T K : ℕ) (vK : ℝ), 1 ≤ m → 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      ∀ t, t = stopLevel L m r T K vK → 0 < t → Real.exp (-depthLogCharge L vK (K - t)) ≤ ē →
      ∀ (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ))
        (pb : ℕ → ℝ),
      (∀ d, Dom d = chamberPhotonDomain L (t - d)
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
          (L ^ (t - d)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (t - d)))) ε α) →
      (∀ d, pb d = depthLogCharge L vK (K - (t - 1 - d)) ^ p0) →
      ∀ (F : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ) →
          WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) × (Fin 2 ⊕ Fin 2)) ×ₗ
              Fin 2)) 1)
        (ρ μ : ℝ) (εv : ℂ) (mf : ℝ) (s₀ : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L *
          towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1)))) (Fin 3) → ℂ) → ℂ)
        (h₀ : L ^ 0 * (L * towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1)) =
          L * towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))
        (h₁ : L * towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1) =
          L ^ 0 * (L * towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))),
      (∀ d, d < t - 1 → ∀ A' ∈ Dom d,
        F d A' = stepTransform (s := Fin 2 ⊕ Fin 2) 1 (pb d)
          (torusBlockIndex L (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d))
          (chamberStepBlockPhase L (t - 1 - d)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
            (Real.exp (-depthLogCharge L vK (K - (t - 1 - d))))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (t - 1 - d)))) A' 0)
          (1 / L) L
          (chamberStepOutgoingPhase L (t - 1 - d)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
            (Real.exp (-depthLogCharge L vK (K - (t - 1 - d)))) A')
          (fun ζ : (Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) ×
              κb ⊕ NoncentralFace (Fin 3) L
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) → ℝ ↦
            F (d + 1) (chamberBlockField L
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) (t - 1 - d) bE A' ζ))) →
      (∀ A' ∈ Dom (t - 1), F (t - 1) A' = s₀ •
        stepTransform (s := Fin 2 ⊕ Fin 2) 1 (pb (t - 1))
          (fun x : ChamberSite (L ^ 0 * (L *
              towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))) ↦
            torusBlockIndex L (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))
              (siteCast h₀ x.1))
          (fun x ↦ chamberStepBlockPhase L 0
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) A' 0 (siteCast h₀ x.1))
          (1 / L) L
          (chamberStepOutgoingPhase L 0
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1))
            (Real.exp (-depthLogCharge L vK K)) A')
          (fun z ↦ chamberLevelZeroDensity ρ μ
            (L ^ 0 * (L * towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1)))
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) εv mf Pol 𝔓
            (linkTransport h₁ (chamberBlockField L
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1)) 0 bE A' z))
            (connectionScale L (L ^ 0)
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (t - 1)) (0, 0)).1)) →
      ∀ A ∈ Dom 0,
        F 0 A = (s₀ * Complex.exp (∑ X ∈ Pol, 𝔓 X 0)) •
            towerDensity L bE ρ (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) μ εv mf (t - 1)
              (L * (L ^ m * chamberFlowSide L m T K t)) (fun k ↦ pb k)
              (towerCurlScale L (Fin 3) t • A) ∧
          (s₀ ≠ 0 → ∀ v : (Fin 3 → ZMod (towerSize L
              (L * (L ^ m * chamberFlowSide L m T K t)) 0)) × (Fin 2 ⊕ Fin 2) → ℂ,
            quadraticReading v (WeightedEven.val _ 1 (F 0 A)) =
              towerReading L bE ρ (Real.exp (-depthLogCharge L vK K))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) μ εv mf (t - 1)
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) 0) (fun k ↦ pb k)
                (towerCurlScale L (Fin 3) t • A) v) := by
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow_of_le L hL
    hL13 hL38 hε hε' hα0 hα1 bE p0
  exact ⟨ē, hē, fun m r T K vK hm hvK hscale h31 hT hK t ht ↦
    H m r T K vK hm hvK hscale h31 hT hK t ht.le⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.chamberInputDensity_congr_of_apply_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberInputDensity_congr_of_apply_eq

/-- info:
'AbelianGauge.inv_towerCurlScale_smul_pi_div_exp_neg_depthLogCharge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.inv_towerCurlScale_smul_pi_div_exp_neg_depthLogCharge

/-- info:
'AbelianGauge.exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow

/-- info:
'AbelianGauge.exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_towerDensity_eq_of_stepTransform_of_flow_of_le
