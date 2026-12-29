/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPhotonDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepMeanField

/-!
# The step connections in the inverse domain

The domain argument of the step (QED3.tex 31a47c5 l.10593–10619): "Thus both connection pairs
`(𝒜, 𝒞)` and `(𝒜 + 𝒵, 𝒞)` lie in `R̃_k × 𝔛_k`. By eq:rg-total-domain-inclusion, `𝒯`, `𝒯 + 𝒵` and
`𝒯 + 𝒵 - dω_k` […] belong to `G̃_k`. The fine and coarse inverse estimates consequently apply to
them." The inverse domain `G̃_k` (l.7215–7218, l.8719–8725) is the carrier's
`IsLocallyGaugeBounded (L^k) (L N) M (5 M) (e_k^{-1+ε})`; the connections of the step carry the
boundary character `A_χ` (`chamberSeamField`).

* `five_le_of_odd_of_le_rpow`: an odd side with `L^{3/4} ≥ 8/3` is at least `5` (the side
  condition `L ≥ 5` of eq:rg-total-domain-inclusion, l.8731).
* `exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection`: for every `A' ∈ Dom_{k+1}`,
  `𝒞' ∈ 𝔛_{k+1}`, character and `ζ ∈ Box_k`, the total connection `𝒜 + 𝒵(ζ) + 𝒞 + A_χ` of the
  step lies in `G̃_k`, below a charge ceiling fixed by `(L, ε, α, b)`: eq:photon-domain-preserved-
  one-step at the step data (`exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField`),
  the real-gauge invariance of `R̃_k` (`mem_connectionDomain_chamberBlockField`), the scaling
  `𝒞 ∈ 𝔛_k`, eq:rg-total-domain-inclusion `R̃_k + 𝔛_k ⊆ G̃_k`
  (`isLocallyGaugeBounded_add_of_mem_gaugeDomain`, with eq:rg-domain-charge-conditions
  `e^{1/4} + e^ε ≤ 1` proved from the ceiling) and `A ∈ G̃_k ⇒ A + A_χ ∈ G̃_k`
  (`IsLocallyGaugeBounded.add_seam_of_thirteen_le`).
* `exists_chargeCeiling_isUnit_det_chamberStep_of_inverseEstimates` (route step A3c): the
  invertibility premises `hF`, `hK` of `val_blockIntegral_inputDensityAt_chamberStep` at the
  background `𝒯 + A_χ`, as a REDUCTION on ONE statement, the fine and coarse inverse estimates
  on `G̃_k` for the chamber operators of the density (`F_∞ = blockedOperatorC`,
  `K_k = D_k + b_L 𝒜♯𝒜`), premise `hINV`. The carrier proves these estimates only at FBM1's
  operators (`exists_chargeCeiling_localDeterminantExpansion_pos_level`), not at these.
* `isUnit_det_chamberTwoLevel_zero_weights`: `hINV` holds at zero hopping weights and unit mass
  for EVERY connection (data outside the printed regime), so the reduction is not vacuous.

## References

* QED3.tex 31a47c5: l.10593–10619; eq:rg-total-domain-inclusion l.8743–8758;
  eq:rg-domain-charge-conditions l.8736–8741; the inverse domain l.7215–7218, l.10560–10561.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Topology

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-- **An odd side with `L^{3/4} ≥ 8/3` is at least `5`** (QED3.tex 31a47c5 l.6247 and the side
condition `L ≥ 5` of eq:rg-total-domain-inclusion, l.8731): `3^{3/4} < 8/3`, since
`(3^{3/4})^4 = 27 < (8/3)^4`. -/
theorem five_le_of_odd_of_le_rpow {L : ℕ} (hL : Odd L)
    (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) : 5 ≤ L := by
  have h3 := three_le_of_odd_of_le_rpow hL hL38
  by_contra hlt
  have hL3 : L = 3 := by
    obtain ⟨r, hr⟩ := hL
    omega
  subst hL3
  have hx : (((3 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ ((3 : ℕ) : ℝ)),
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h4 : (8 / 3 : ℝ) ^ (4 : ℕ) ≤ (((3 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hL38 4
  rw [hx] at h4
  norm_num at h4

section Domain

variable (L : ℕ) [NeZero L]

/-- **The fluctuation photon field vanishes at `ζ = 0`**: `𝒵(0) = H_k^ph Sq_k 0 = 0`. -/
theorem chamberPhotonField_chamberBlockFluctuation_zero (N k : ℕ) [NeZero N] {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE 0) = 0 := by
  have h0 : chamberBlockFluctuation L N k bE 0 = 0 := by
    simp [chamberBlockFluctuation]
  rw [h0]
  funext l
  simp [chamberPhotonField]

/-- **The step connections lie in the inverse domain `G̃_k`** (QED3.tex 31a47c5 l.10593–10619
with eq:rg-total-domain-inclusion l.8743–8758): for odd `L` with `L^{3/4} ≥ 8/3`,
`0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there is a charge ceiling `ē₀ > 0` (fixed by
`(L, ε, α, b)`) such that for every charge `0 < e_k = q ≤ ē₀`, cube side `M ≥ 9`, level `k`,
coarse side `M K'` with `K' ≥ 13`, box radius `p_{0,k} ≤ e_k^{-ε/4}`, `A' ∈ Dom_{k+1}` and
`𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, every character `α_χ` and every `ζ ∈ Box_k`, the total
connection `𝒜 + 𝒵(ζ) + 𝒞 + A_χ` (`𝒜 = L^{1/2} H_{k+1}^ph A'`, `𝒵(ζ) = H_k^ph Sq_k ζ`,
`𝒞 = 𝒞'_L`) lies in `G̃_k` with the printed bound `e_k^{-1+ε}` and enlargement `5 M`. The ceiling
proves eq:rg-domain-charge-conditions `e_k^{1/4} + e_k^ε ≤ 1` (in the form `2 e_k^{1/4} ≤ 1`,
`2 e_k^ε ≤ 1`) and the hypotheses of eq:photon-domain-preserved-one-step; `L ≥ 5` follows from
`L^{3/4} ≥ 8/3`. -/
theorem exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection (hL : Odd L)
    (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 9 ≤ M → 13 ≤ K' →
      ∀ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
      ∀ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀,
        IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
          ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl
              (chamberBlockFluctuation L (M * K') k bE ζ) +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ) := by
  obtain ⟨ē, hē, hP⟩ :=
    exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField L hL hL38 hε hε' hα0 hα1 bE
  obtain ⟨ē₁, hē₁, hē₁P⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    ((eventually_mul_rpow_le 2 one_pos (by norm_num : (0 : ℝ) < 1 / 4)).and
      (eventually_mul_rpow_le 2 one_pos hε))
  refine ⟨min ē ē₁, lt_min hē hē₁, fun q hq hqē M k K' _ _ hM hK' p₀ hp₀ A' hA' C' hC' αχ ζ hζ ↦
    ?_⟩
  obtain ⟨h4, hεq⟩ := hē₁P q hq (hqē.trans (min_le_right _ _))
  have hL3 := three_le_of_odd_of_le_rpow hL hL38
  have hL5 := five_le_of_odd_of_le_rpow hL hL38
  obtain ⟨hR, hN⟩ := chamberScale_conditions hL3 (by omega : 1 ≤ M) hK'
  have hA := hP q hq (hqē.trans (min_le_left _ _)) M k K' hM hK' p₀ hp₀ A' hA' ζ hζ
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hle : ∀ i : ℕ, connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i / 4 ≤
      connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i := fun i ↦ by
    have := connectionThreshold_pos (ε := ε) hLq i
    linarith
  have hC := connectionScale_snd_mem_differenceDomain L k (M * K') (NeZero.pos M) hq (by linarith)
    hα0 hR hN _ C' (splitGaugeDomain_mono (hle 1) (hle 2) (hle 3) (hle 1) (hle 2) (hle 3) hA') hC'
  obtain ⟨-, hB, hCk⟩ := mem_connectionDomain_chamberBlockField L k (M * K') M bE
    (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) hq ε α A' ζ _ hA hC
  have hR5 : ((5 * M : ℕ) : ℝ) ≤ (L : ℝ) * M := by
    have : (5 : ℝ) ≤ L := by exact_mod_cast hL5
    push_cast
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have ht : connectionThreshold q ε 1 + q ^ (-1 + 2 * ε) ≤ q ^ (-1 + ε) := by
    rw [connectionThreshold_one]
    have e1 : q ^ (-3 / 4 + ε) = q ^ (1 / 4 : ℝ) * q ^ (-1 + ε) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    have e2 : q ^ (-1 + 2 * ε) = q ^ ε * q ^ (-1 + ε) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    have hp := Real.rpow_pos_of_pos hq (-1 + ε)
    rw [e1, e2]
    nlinarith
  have hG := isLocallyGaugeBounded_add_of_mem_gaugeDomain hB hCk hR5
    (Real.rpow_nonneg hq.le _) ht
  have h13 : 13 ≤ L * (M * K') / (L * M) := by
    rw [show L * (M * K') = L * M * K' by ring,
      Nat.mul_div_cancel_left K' (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))]
    exact hK'
  exact hG.add_seam_of_thirteen_le (by omega) ⟨K', by ring⟩ h13 αχ

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **Witness of the inverse-estimate premise at every connection** (data OUTSIDE the printed
regime): at zero hopping weights, `ρ = 0` and unit mass, `F_∞ = 1 + b_k 𝒬♯𝒬` and
`K_k = D_k + b_L 𝒜♯𝒜` are invertible at EVERY connection `B` of the level-`k` torus (the proof
of `isUnit_det_chamberTwoLevel_witness`, which does not use the connection). -/
theorem isUnit_det_chamberTwoLevel_zero_weights (k N : ℕ) [NeZero N] (hL : 1 < L) (hk : 1 ≤ k)
    (γ : Fin 3 → Matrix s s ℂ) (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) 1 (linkPhaseC q B) (chamberSitePhase L k q B)).det ∧
    IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) 1 (linkPhaseC q B) (chamberSitePhase L k q B))
      (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (1 / (L : ℝ))).det := by
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)) (sub_le_blockPenaltyCoeff hLr hk)
  have h0 : ∀ (z : CubicalCell (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) 1 → ℂ) (i : Fin 4),
      bondDifferenceC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ 0 0 z i = 0 := fun z i ↦ by
    simpa using bondDifferenceC_smul_weights (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
      (0 : Fin 4 → ℝ) 0 z 0 i
  have hβ : Function.Surjective fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast rfl v.1) := fun y ↦
    ⟨(torusBlockCenter (L ^ k) (L * N) y, 1), by
      simp only [siteCast_rfl]
      exact torusBlockIndex_torusBlockCenter y⟩
  have hQ := blockAverageUnits_mul_blockLiftUnits (s := s) _
    (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦ chamberSitePhase L k q B v.1)
    hβ
  have hπ : Function.Surjective (torusBlockIndex L N : (Fin 3 → ZMod (L * N)) → _) :=
    fun z ↦ ⟨torusBlockCenter L N z, torusBlockIndex_torusBlockCenter z⟩
  have hQ₂ := blockAverageUnits_mul_blockLiftUnits (s := s) _ (chamberBlockPhase L k N q B) hπ
  constructor
  · unfold blockedOperatorC
    simp only [h0, Finset.sum_const_zero, smul_zero, zero_add]
    exact ChamberDirac.isUnit_det_terminalFineMaps_smul_one hQ one_pos hb.le
  · unfold coarseOperatorC
    simp only [h0, Finset.sum_const_zero, smul_zero, zero_add]
    rw [ChamberDirac.terminalCoarseMaps_smul_one hQ one_pos hb.le]
    exact ChamberDirac.isUnit_det_terminalFineMaps_smul_one hQ₂
      (div_pos (mul_pos hb one_pos) (by linarith)) (one_div_nonneg.2 (Nat.cast_nonneg L))

/-- **The invertibility premises of the block integration at the step background** (QED3.tex
31a47c5 l.10613–10619, route step A3c; the premises `hF`, `hK` of
`val_blockIntegral_inputDensityAt_chamberStep`): for odd `L` with `L^{3/4} ≥ 8/3`,
`0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there is a charge ceiling `ē₀ > 0` such that
for every charge `0 < q ≤ ē₀`, cube side `M ≥ 9`, level `k`, `K' ≥ 13`, `A' ∈ Dom_{k+1}`,
`𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, character `α_χ` and chamber data `(γ, w, ρ, μ)`, the
blocked operator `F_∞` and `K_k = D_k + b_L 𝒜♯𝒜` are invertible at the background
`𝒯 + A_χ = L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ`. REDUCTION on ONE statement, the premise `hINV`:
the fine and coarse inverse estimates on `G̃_k` (`F_∞(B)`, `K_k(B)` invertible for every `B` of
`G̃_k` at the bound `e_k^{-1+ε}`), which the print takes from the propagator estimates
(prop:fine-coarse-resolvents l.7684–7697 on `G̃_k`); the carrier proves them only at FBM1's
operators (`exists_chargeCeiling_localDeterminantExpansion_pos_level`). The membership
`𝒯 + A_χ ∈ G̃_k` is proved (`exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection` at
`ζ = 0`); `hINV` is witnessed at zero weights by `isUnit_det_chamberTwoLevel_zero_weights`. -/
theorem exists_chargeCeiling_isUnit_det_chamberStep_of_inverseEstimates (hL : Odd L)
    (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 9 ≤ M → 13 ≤ K' →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
        (ρ μ : ℝ),
      (∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε)) B →
        IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det ∧
        IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (blockAverageUnits (s := s) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (blockLiftUnits (s := s) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (1 / (L : ℝ))).det) →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
            (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
          (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ))
        (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
          (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det ∧
      IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
            (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
          (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ))
        (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
          (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
        (blockAverageUnits (s := s) (torusBlockIndex L (M * K')) (chamberBlockPhase L k (M * K') q
          ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
        (blockLiftUnits (s := s) (torusBlockIndex L (M * K')) (chamberBlockPhase L k (M * K') q
          ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
        (1 / (L : ℝ))).det := by
  obtain ⟨ē, hē, hG⟩ :=
    exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē, hē, fun q hq hqē M k K' _ _ hM hK' A' hA' C' hC' αχ γ w ρ μ hINV ↦ ?_⟩
  have h0 : (0 : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) ∈
      Set.univ.pi fun _ ↦ Set.Icc (-0) 0 := fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  have hB := hG q hq hqē M k K' hM hK' 0 (Real.rpow_nonneg hq.le _) A' hA' C' hC' αχ 0 h0
  rw [chamberPhotonField_chamberBlockFluctuation_zero, add_zero] at hB
  exact hINV _ hB

end Domain

end AbelianGauge
