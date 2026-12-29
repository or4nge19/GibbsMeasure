/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonLocalGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPhotonDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerDensity
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerShift

/-!
# The admission clause of the photon domain, and the photon field at the stop

QED3.tex 31a47c5 prop:photon-domain-preservation, first sentence (l.6255–6257): "Under
eq:photon-domain-small-charge, every real bond field on the unit lattice with `‖dA‖_∞ ≤ p_k`
belongs to `Dom_k`"; its proof (l.6273–6276): the local real representative of
eq:photon-curvature-local-regularity has each norm at most `C_B p_k ≤ t_{3,k}/8 < t_{i,k}/4`,
with `B_1 = 0`; its use at the stop (l.14231–14233, l.14866–14870: `A + c_θ` and `A^g + c_θ` lie
in `Dom_k`) and the inclusion of `Dom_k` in `¼ R̃_k` (l.6221–6224, l.14878–14880).

* `exists_photonConstants_mem_chamberPhotonDomain_of_abs_curl_le`: the admission clause at the
  carrier's `Dom_k` (`chamberPhotonDomain`) and the printed `C_B` (`photonLocalConst`) at the
  carrier's photon constants.
* `prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain`: `Dom_k × {0}` lies in the
  connection domain at the full thresholds.
* `exists_chargeCeiling_mul_neg_log_rpow_le_connectionThreshold`: the clause `8 C_B p_k ≤ t_{3,k}`
  of eq:photon-domain-small-charge (l.6245) at `p_k = (-log e_k)^p` below a charge ceiling.
* `exists_photonConstants_chamberPhotonField_sub_gradient_mem_connectionDomain`: the photon field
  of `A - ∇λ + c_θ` with the zero difference field lies in the connection domain.
* `exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow`: the same at
  the stop level of the flow, below one charge ceiling, at the terminal threshold `p_* ≥ P`.
-/

@[expose] public section

open Finset Filter Topology LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction

/-- **prop:photon-domain-preservation, the admission clause** (QED3.tex 31a47c5 l.6255–6257,
proof l.6273–6276). WEAKER than the print, said first: `C_B` is the printed constant
`photonLocalConst C_P γ_P L M` (l.5962–5964) at the carrier's photon constants (the `∃`
constants of `exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`), not at
constants read from the calibration; the side condition `13 (2L + 1) M ≤ 3 N` of the
local-regularity proof (l.5861–5863) is a hypothesis. For `0 ≤ α < 1`, odd `L` and the block
basis `b`: at every level `k`, coarse side `N`, cube side `M ≥ 1`, charge `0 < e ≤ 1`, `ε ≥ 0` and
`P ≥ 0` with `8 C_B P ≤ t_3(e)` (the third clause of eq:photon-domain-small-charge, l.6245, at
`p_k = P`), every real coarse field `A` with `|curl A| ≤ P` lies in `Dom_k` (`chamberPhotonDomain`
at the fine side `L^k`). Proof as printed: the local representative of
`isLocallyGaugeRegular_lineLandauMinimizer_photonLocalConst` (eq:photon-curvature-local-regularity,
global part `B_1 = 0`) has the three norms at most `C_B P ≤ t_3/8 < t_i/4`. GENERALISATION: every
`P ≥ 0`, not only `p_k = (-log e_k)^p`. -/
theorem exists_photonConstants_mem_chamberPhotonDomain_of_abs_curl_le {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (L : ℕ) [NeZero L] (hL : Odd L) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ C γ : ℝ, 4 * Real.exp 2 ≤ C ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ (k N M : ℕ) [NeZero N], 0 < M → 13 * ((2 * L + 1) * M) ≤ 3 * N →
      ∀ e ε P : ℝ, 0 < e → e ≤ 1 → 0 ≤ ε → 0 ≤ P →
        8 * (photonLocalConst C γ L M * P) ≤ connectionThreshold e ε 3 →
        ∀ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
          (∀ Q, |Abelian.curl (Pi.single · 1) A Q| ≤ P) →
            A ∈ chamberPhotonDomain L k N (L ^ k) rfl M e ε α := by
  obtain ⟨C, γ, hC4, hγ, hγ1, h0, h1, h2, -⟩ :=
    exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation hα0 hα1 L hL bE
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hC4
  refine ⟨C, γ, hC4, hγ, hγ1, fun k N M _ hM hN e ε P he he1 hε hP0 h8 A hA ↦ ?_⟩
  have hLk : Odd (L ^ k) := hL.pow
  have hreg := isLocallyGaugeRegular_lineLandauMinimizer_photonLocalConst hC hγ hγ1 hLk
    (h0 (L ^ k) N hLk) (h1 (L ^ k) N hLk) (h2 (L ^ k) N hLk) hM hN A hP0 hA
  have hfield : chamberPhotonField L k N (rfl : L ^ k * N = L ^ k * N) A =
      fun l ↦ ((lineLandauMinimizer (L ^ k) N 1 A l : ℝ) : ℂ) := by
    funext l
    simp only [chamberPhotonField]
    rw [lineLandauMinimizer_eq_linkTransport (L := L) (N := N) k A, linkTransport_linkTransport]
    rfl
  have h3 := connectionThreshold_pos (ε := ε) he 3
  have hB : photonLocalConst C γ L M * P < connectionThreshold e ε 3 / 4 := by linarith
  have hlt : ∀ i : ℕ, i ≤ 3 → photonLocalConst C γ L M * P < connectionThreshold e ε i / 4 :=
    fun i hi ↦ hB.trans_le (by linarith [connectionThreshold_three_le he he1 hε hi])
  change chamberPhotonField L k N rfl A ∈ gaugeDomain (ι := Fin 3) (L ^ k) N M ((L : ℝ) * M) α
    (connectionThreshold e ε 1 / 4) (connectionThreshold e ε 2 / 4)
    (connectionThreshold e ε 3 / 4)
  rw [hfield]
  exact mem_gaugeDomain_of_lt hreg (hlt 1 (by norm_num)) (hlt 2 (by norm_num)) (hlt 3 le_rfl)

/-- **`Dom_k × {0}` lies in the connection domain** (QED3.tex 31a47c5 l.6221–6224: `Dom_k` is
`H_k^ph A ∈ ¼ R̃_k`; l.14878–14880: "The definition of `Dom_k` puts `𝒜` in `¼ R̃_k`"): at a
charge `e > 0` and positive bounds `τ₁, τ₂` of `𝔛_k`, the photon field of a member of `Dom_k`
together with the zero difference field lies in `R̃_k × 𝔛_k` (`connectionDomain`) at the full
thresholds `t_i(e)`. -/
theorem prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain (L : ℕ) [NeZero L]
    (k N M : ℕ) [NeZero N] {e ε α τ₁ τ₂ : ℝ} (he : 0 < e) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    (hA : A ∈ chamberPhotonDomain L k N (L ^ k) rfl M e ε α) :
    (chamberPhotonField L k N (rfl : L ^ k * N = L ^ k * N) A, 0) ∈
      connectionDomain (ι := Fin 3) (L ^ k) N M ((L : ℝ) * M) α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) τ₁ τ₂ := by
  have hA' : chamberPhotonField L k N rfl A ∈ gaugeDomain (ι := Fin 3) (L ^ k) N M
      ((L : ℝ) * M) α (connectionThreshold e ε 1 / 4) (connectionThreshold e ε 2 / 4)
      (connectionThreshold e ε 3 / 4) := hA
  have h4 : ∀ i : ℕ, connectionThreshold e ε i / 4 < connectionThreshold e ε i := fun i ↦ by
    linarith [connectionThreshold_pos (ε := ε) he i]
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hreg⟩ := exists_isLocallyGaugeRegular_of_mem_gaugeDomain hA'
  exact mem_connectionDomain_of_lt hreg ⟨fun y μ ↦ by simp, fun y ν μ ↦ by simp⟩
    (ha₁.trans (h4 1)) (ha₂.trans (h4 2)) (ha₃.trans (h4 3)) hτ₁ hτ₂

/-- **The third clause of eq:photon-domain-small-charge below a charge ceiling** (QED3.tex
31a47c5 l.6245, `8 C_B p_k ≤ t_{3,k}`, at the printed `p_k = (-log e_k)^p`, l.6237–6238;
l.6249–6251: "Since the constants are fixed before the charge, these are conditions on an upper
bound `ē₀`, valid for every `0 < e_k ≤ ē₀`"): for every constant `C ≥ 0`, exponent `p` and
`ε ≤ 1/12` there is `ē > 0` such that every charge `0 < e ≤ ē` has `e < 1` and
`C (-log e)^p ≤ t_3(e)`. -/
theorem exists_chargeCeiling_mul_neg_log_rpow_le_connectionThreshold {C : ℝ} (hC : 0 ≤ C)
    (p : ℝ) {ε : ℝ} (hε : ε ≤ 1 / 12) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      e < 1 ∧ C * (-Real.log e) ^ p ≤ connectionThreshold e ε 3 := by
  have hy : -(1 / 2 : ℝ) + 3 * ε < 0 := by linarith
  have hev := (eventually_neg_log_rpow_le_rpow p one_pos).and
    (((tendsto_rpow_neg_nhdsGT_zero hy).eventually_ge_atTop C).and
      ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds))
  obtain ⟨ē, hē, hP⟩ := exists_pos_forall_le_of_eventually_nhdsGT hev
  refine ⟨ē, hē, fun e he heē ↦ ?_⟩
  obtain ⟨hlog, hCe, he1⟩ := hP e he heē
  refine ⟨he1, ?_⟩
  have hsplit : connectionThreshold e ε 3 = e ^ (-1 / 4 : ℝ) * e ^ (-(1 / 2 : ℝ) + 3 * ε) := by
    rw [connectionThreshold, ← Real.rpow_add he]
    congr 1
    push_cast
    ring
  rw [hsplit]
  calc C * (-Real.log e) ^ p ≤ C * e ^ (-1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hlog hC
    _ = e ^ (-1 / 4 : ℝ) * C := mul_comm _ _
    _ ≤ e ^ (-1 / 4 : ℝ) * e ^ (-(1 / 2 : ℝ) + 3 * ε) :=
      mul_le_mul_of_nonneg_left hCe (Real.rpow_pos_of_pos he _).le

/-- **hζ: the photon field of `A - ∇λ + c_θ`, with the zero difference field, lies in the
connection domain** (QED3.tex 31a47c5 l.14866–14870: "Both `A + c_θ` and `A^g + c_θ` lie in
`Dom_k` by prop:photon-domain-preservation"; l.14231–14233; the admission clause l.6255–6257 and
l.14878–14880). WEAKER than the print, said first: as
`exists_photonConstants_mem_chamberPhotonDomain_of_abs_curl_le` (the carrier's photon constants
in `C_B`; `13 (2L + 1) M ≤ 3 N` a hypothesis), and the terminal threshold `P` enters through the
hypothesis `8 C_B P ≤ t_3(e)`. GENERALISATION: the gauge `A^g = A - ∇λ` at EVERY potential map
`λ` (the composition's `A^g` is `λ A = basePointPotential A 0`), every charge `q` in
`c_θ = θ/(q N)`, every `θ`; the mean-zero condition is kept in the statement (the form the
consumer asks) and is not used: `curl (A - ∇λ + c_θ) = curl A` (`curl_gradient`,
`curl_dirConst`). -/
theorem exists_photonConstants_chamberPhotonField_sub_gradient_mem_connectionDomain {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (L : ℕ) [NeZero L] (hL : Odd L) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ C γ : ℝ, 4 * Real.exp 2 ≤ C ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ (k N M : ℕ) [NeZero N], 0 < M → 13 * ((2 * L + 1) * M) ≤ 3 * N →
      ∀ e ε P τ₁ τ₂ : ℝ, 0 < e → e ≤ 1 → 0 ≤ ε → 0 ≤ P → 0 < τ₁ → 0 < τ₂ →
        8 * (photonLocalConst C γ L M * P) ≤ connectionThreshold e ε 3 →
        ∀ (lam : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 3 → ZMod N) → ℝ) (q : ℝ),
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N P, dirMean A = 0 →
          (chamberPhotonField L k N (rfl : L ^ k * N = L ^ k * N)
              (A - gradient (Pi.single · 1) (lam A) +
                fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)), 0) ∈
            connectionDomain (ι := Fin 3) (L ^ k) N M ((L : ℝ) * M) α
              (connectionThreshold e ε 1) (connectionThreshold e ε 2)
              (connectionThreshold e ε 3) τ₁ τ₂ := by
  obtain ⟨C, γ, hC4, hγ, hγ1, H⟩ :=
    exists_photonConstants_mem_chamberPhotonDomain_of_abs_curl_le hα0 hα1 L hL bE
  refine ⟨C, γ, hC4, hγ, hγ1,
    fun k N M _ hM hN e ε P τ₁ τ₂ he he1 hε hP0 hτ₁ hτ₂ h8 lam q θ A hA _ ↦ ?_⟩
  have hA' : ∀ Q, |Abelian.curl (Pi.single · 1) A Q| ≤ P := hA
  have hc : Abelian.curl (Pi.single · 1) (fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
      θ l.dir / (q * N)) = 0 := curl_dirConst _ fun ν ↦ θ ν / (q * N)
  have hcurl : Abelian.curl (Pi.single · 1) (A - gradient (Pi.single · 1) (lam A) +
      fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) =
      Abelian.curl (Pi.single · 1) A := by
    rw [map_add, map_sub, curl_gradient, hc, sub_zero, add_zero]
  refine prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain L k N M he hτ₁ hτ₂
    (H k N M hM hN e ε P he he1 hε hP0 h8 _ fun Q ↦ ?_)
  rw [hcurl]
  exact hA' Q

/-- WEAKER than the print, said first: the photon constants in `C_B` are the carrier's (as in
`exists_photonConstants_mem_chamberPhotonDomain_of_abs_curl_le`); the hypotheses of
prop:rgfl-scales at `v_K > 0` in the carrier's form and odd `L ≥ 13` are hypotheses; one
existential charge ceiling `ē`, asked of the stop charge `e_{k_*}` (that the print's
`0 < e √h ≤ ē₁`, l.13380, l.13415, implies `e_{k_*} ≤ ē` is not shown); the terminal threshold
is any `P ≤ p_* = (-log e_*)^p` (l.6237–6238 at the stop, l.14133: `χ_* = 1[‖dA‖_∞ ≤ p_*]`); that
a consumer's threshold, written in other units, is at most `p_*` is not stated here.
GENERALISATION: every potential map `λ` of the gauge `A^g = A - ∇λ`, every `q` and `θ` in
`c_θ = θ/(q N)`; the ceiling depends on `(L, α, b, m, p, ε)` only, not on the data.

**hζ at the stop of the flow** (QED3.tex 31a47c5 l.14866–14870: "Both `A + c_θ` and
`A^g + c_θ` lie in `Dom_k` by prop:photon-domain-preservation"; l.14231–14233; the admission
clause l.6255–6257 under the third clause of eq:photon-domain-small-charge, l.6245; l.14878–14880):
for `0 ≤ α < 1`, odd `L ≥ 13`, the block basis, every cube exponent `m`, every exponent `p` and
`0 ≤ ε ≤ 1/200` there is a charge ceiling `ē > 0` such that for all `r, T, K, v_K` with the
hypotheses of prop:rgfl-scales and `e_{k_*} ≤ ē`, at the stop level `j + 1 = k_*` on the side
`N_* = L (L^m K'_{k_*})`, every real `A` with `|curl A| ≤ P ≤ v̂_{K-k_*}^p` (and mean zero) has
`(H_{k_*}^ph (A - ∇λ + c_θ), 0)` in the connection domain of the stop level (thresholds
`t_i(e_{k_*})`, `e_{k_*}^{-1+2ε}`, `e_{k_*}^{-1+3ε}`, cube side `L^m`, radius `L L^m`).
ORDER OF THE BINDERS: the fixed parameters `(α, L, b, m, p, ε)`; `∃ ē`; the data `r, T, K, v_K`
with their hypotheses and `e_{k_*} ≤ ē`; the level `j` with `j + 1 = k_*`; the threshold `P`;
`λ, q, θ`; the field `A`. -/
theorem exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m : ℕ) (p : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (r T K : ℕ) (vK : ℝ), 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ (lam : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) → ℝ) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) → ℝ)
        (q : ℝ) (θ : Fin 3 → ℝ),
      ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P,
        dirMean A = 0 →
        (chamberPhotonField L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) rfl
            (A - gradient (Pi.single · 1) (lam A) +
              fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦
                θ l.dir / (q * (L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ))), 0) ∈
          connectionDomain (ι := Fin 3) (L ^ (j + 1))
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m)
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)) := by
  obtain ⟨C, γ, hC4, hγ, hγ1, H⟩ :=
    exists_photonConstants_chamberPhotonField_sub_gradient_mem_connectionDomain hα0 hα1 L hL bE
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hC4
  have hCB : 0 ≤ photonLocalConst C γ L ((L ^ m : ℕ) : ℝ) :=
    photonLocalConst_nonneg hC hγ L (Nat.cast_nonneg _)
  obtain ⟨ē, hē, hP⟩ := exists_chargeCeiling_mul_neg_log_rpow_le_connectionThreshold
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hCB) p (ε := ε) (by linarith)
  refine ⟨ē, hē, fun r T K vK hvK hscale h31 hT hK hē' j hj P hP0 hPle lam q θ A hA hmean ↦ ?_⟩
  have h13 : 13 ≤ chamberFlowSide L m T K (j + 1) :=
    ((chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK hscale h31 hT hK).2.2.2 (j + 1)
      hj.le).2
  rw [← hj] at hē'
  obtain ⟨he1, hCe⟩ := hP (Real.exp (-depthLogCharge L vK (K - (j + 1)))) (Real.exp_pos _) hē'
  rw [Real.log_exp, neg_neg] at hCe
  have h8 : 8 * (photonLocalConst C γ L ((L ^ m : ℕ) : ℝ) * P) ≤
      connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3 :=
    calc 8 * (photonLocalConst C γ L ((L ^ m : ℕ) : ℝ) * P)
        = 8 * photonLocalConst C γ L ((L ^ m : ℕ) : ℝ) * P := by ring
      _ ≤ 8 * photonLocalConst C γ L ((L ^ m : ℕ) : ℝ) *
          depthLogCharge L vK (K - (j + 1)) ^ p :=
        mul_le_mul_of_nonneg_left hPle (mul_nonneg (by norm_num) hCB)
      _ ≤ _ := hCe
  have hN : 13 * ((2 * L + 1) * L ^ m) ≤
      3 * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) :=
    thirteen_mul_le_of_mul_eq (by omega) h13 (mul_assoc _ _ _)
  exact H (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m)
    (pow_pos (NeZero.pos L) m) hN (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε P _ _
    (Real.exp_pos _) he1.le hε0 hP0 (Real.rpow_pos_of_pos (Real.exp_pos _) _)
    (Real.rpow_pos_of_pos (Real.exp_pos _) _) h8 lam q θ A hA hmean

end AbelianGauge
