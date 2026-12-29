/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMembership

/-!
# The one-step photon domain preservation at the step data

The last assertion of `prop:photon-domain-preservation` (QED3.tex 31a47c5 l.6254–6270, proof
l.6294–6324), eq:photon-domain-preserved-one-step: under eq:photon-domain-small-charge
(l.6241–6248), `A_k^min(A') + Sq_k ζ ∈ Dom_k` for `A' ∈ Dom_{k+1}` and `ζ ∈ Box_k`, with
`e_{k+1} = L^{1/2} e_k`, at the objects of the step (`chamberBlockField`, `chamberPhotonDomain`).

* `chamberBlockFluctuation_eq_mulVec`,
  `chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation`: the step's fluctuation
  `𝒵(ζ) = H_k^ph Sq_k ζ` is the weakened photon fluctuation `𝒵_k(1, ζ) = H C C_k^{1/2} E ζ`
  (`weakenedBasisFluctuation` at the parameters `1`), at every level: the normalisations of
  `Sq_k` and of `C C_k^{1/2} E` agree, and the `k`-step minimiser is the one-step minimiser of
  side `L^k`.
* `rpow_half_div_mul_connectionThreshold_le`, `connectionThreshold_three_le`: the scaling of the
  thresholds, `t_{i,k+1} = L^{-3/8 + iε/2} t_{i,k}`, and `t_{3,k} ≤ t_{i,k}`.
* `mem_chamberPhotonDomain_chamberBlockField_of_isLocallyRegular`: the proof of l.6294–6324 for
  any fluctuation with the three norms at most `t_{3,k}/16`: the scaled level-`k+1` field keeps
  its split (global and local norms below `3 t_{i,k}/32`), the fluctuation is added to the global
  part, and the real gauge `ω_k(A')` is removed.
* `exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField`:
  **eq:photon-domain-preserved-one-step at the step data**, with one charge ceiling `ē₀` fixed by
  `(L, ε, α, b)` before the charge, the cube side, the level and the volume; every smallness
  condition on the charge (eq:photon-domain-small-charge: `2 C_w² c_γ² c_C e^{ε/4} ≤ 1`,
  `8 e^{3/4 - 7ε/2} ≤ 1`, `e ≤ 1`) is proved from `q ≤ ē₀`.
* `exists_chargeCeiling_ne_zero_mem_chamberPhotonDomain_chamberBlockField`: witness at a nonzero
  background `A' ∈ Dom_{k+1}` and a nonzero `ζ` at the corner of the box of the printed radius
  `e_k^{-ε/4}`.
* `exists_chargeCeiling_stepTransform_chamberInputDensity_eq_blockTransform`: step A2 (the change
  of variables of the step) at the data of `thm:rgnl-current-step` as a theorem, the r9 reduction
  `stepTransform_chamberInputDensity_eq_blockTransform_of_mem_chamberActivitySpace` with its premise
  discharged; `exists_chargeCeiling_stepTransform_hypotheses` witnesses its hypotheses (nonzero
  background, the vacuum family `𝓔 = 1`, `𝒞' = 0`).
* `eventually_neg_log_rpow_le_rpow`,
  `exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField_neg_log`: the one-step
  preservation at the printed box radius `p_{0,k} = (-log e_k)^{p_0}`, its condition
  `p_{0,k} ≤ e_k^{-ε/4}` proved from the ceiling.

## References

* QED3.tex 31a47c5: §subsec:photon-domain-bounds l.6200–6324 (eq:photon-domain-small-charge
  l.6241–6248, prop:photon-domain-preservation l.6254–6270), eq:photon-background-one-step
  l.5804–5809, the step data l.10560–10612.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Topology

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-! ### The fluctuation of the step is the weakened fluctuation at the parameters `1` -/

section Fluctuation

variable (L : ℕ) [NeZero L] (N k : ℕ) [NeZero N] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))

/-- **`Sq_k ζ = C C_k^{1/2} E ζ`** (QED3.tex 31a47c5 l.5763–5768, l.6258–6260): the step's photon
fluctuation `L^{-k/2} sliceSqrt (E ζ)` is the coordinate map after the covariance root in the
basis `E = sliceBasis N b`, with no normalisation factor (`sliceSqrt = √(L^k) C C_k^{1/2}`). -/
theorem chamberBlockFluctuation_eq_mulVec
    (ζ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) :
    chamberBlockFluctuation L N k bE ζ =
      (sliceCoordinate (Fin 3) L N * sliceCovarianceRoot (Fin 3) L N k * sliceBasis N bE) *ᵥ ζ := by
  have hx : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have h43 : ((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ 3 = (L : ℝ) ^ k := by
    rw [div_eq_iff (pow_ne_zero 3 hx.ne')]
    ring
  have hs : ((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) *
      √(((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card (Fin 3)) = 1 := by
    rw [Fintype.card_fin, h43, Real.sqrt_eq_rpow, Real.rpow_neg hx.le,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hx _).ne']
  rw [chamberBlockFluctuation, sliceSqrt, smul_mulVec, smul_smul, hs, one_smul, mulVec_mulVec]

/-- **The step's fluctuation is the weakened fluctuation at the parameters `1`**
(QED3.tex 31a47c5 prop:photon-domain-preservation l.6258–6260, `𝒵_k(1, ζ) = H_k^ph C C_k^{1/2} ζ`,
used at `s = 1` in l.6313–6316): `chamberPhotonField (Sq_k ζ) = weakenedBasisFluctuation (L^k) …
ζ 1` on the level-`k` torus `(ℤ/L^k (L N))³`, for every level `k` (at `k = 0` through the diagonal
family `H_0(1) = 1`), any parameter cubes with `M K = L N`, `2 ≤ L^k M`, `2 ≤ K` and any root
cubes. -/
theorem chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation (hL : Odd L)
    {M K : ℕ} [NeZero K] (M' K' : ℕ) [NeZero K'] (hMK : M * K = L * N) (h2 : 2 ≤ L ^ k * M)
    (hK : 2 ≤ K) (ζ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) :
    chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) =
      weakenedBasisFluctuation (L ^ k) L M K M' K' k bE ζ 1 := by
  have hW : weakenedFluctuation (L ^ k) L M K M' K' k bE
      (fun c ↦ (1 : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) (Sum.inl c))
      (fun c ↦ (1 : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) (Sum.inr c)) =
      (LinearMap.toMatrix' (lineLandauMinimizer (ι := Fin 3) (L ^ k) (L * N) 1)).map
        ((↑) : ℝ → ℂ) *
        (sliceCoordinate (Fin 3) L N * sliceCovarianceRoot (Fin 3) L N k *
          sliceBasis N bE).map ((↑) : ℝ → ℂ) := by
    refine (weakenedFluctuation_one hL k bE 1).trans ?_
    congr 1
    rcases eq_or_ne (L ^ k) 1 with hn | hn
    · simp only [hn, ↓reduceIte, weakenedDiagonal_one, Matrix.one_mul]
      rfl
    · simp only [hn, ↓reduceIte]
      ext b b'
      rw [weakenedLineMinimizer_one hMK h2 hK]
      rfl
  funext l
  have e1 : weakenedBasisFluctuation (L ^ k) L M K M' K' k bE ζ 1 l =
      (((LinearMap.toMatrix' (lineLandauMinimizer (ι := Fin 3) (L ^ k) (L * N) 1) *
        (sliceCoordinate (Fin 3) L N * sliceCovarianceRoot (Fin 3) L N k *
          sliceBasis N bE)) *ᵥ ζ) l : ℂ) := by
    rw [weakenedBasisFluctuation, hW, ← map_ofReal_mul]
    exact (RingHom.map_mulVec Complex.ofRealHom _ ζ l).symm
  rw [e1, ← Matrix.mulVec_mulVec, ← chamberBlockFluctuation_eq_mulVec,
    LinearMap.toMatrix'_mulVec]
  simp only [chamberPhotonField]
  rw [lineLandauMinimizer_eq_linkTransport (L := L) (N := L * N) k
    (chamberBlockFluctuation L N k bE ζ), linkTransport_linkTransport]
  rfl

end Fluctuation

/-! ### The scaling of the thresholds -/

section Thresholds

/-- **The scaled level-`k+1` threshold** (QED3.tex 31a47c5 l.6303–6310): for `e_{k+1} = L^{1/2}
e_k`, `t_{i,k+1} = L^{-3/8 + iε/2} t_{i,k}`, so the norm scaled by `L^{1/2}/D`, `D ≥ L`, of a
level-`k+1` field below `t_{i,k+1}` is below `L^{-7/8 + 3ε/2} t_{i,k} ≤ L^{-3/4} t_{i,k} ≤
3 t_{i,k}/8`, for `i ≤ 3`, `0 ≤ ε ≤ 1/200` and `L^{3/4} ≥ 8/3`. -/
theorem rpow_half_div_mul_connectionThreshold_le {L q ε : ℝ} (hL : 1 ≤ L)
    (hL38 : (8 / 3 : ℝ) ≤ L ^ (3 / 4 : ℝ)) (hq : 0 < q) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    {i : ℕ} (hi : i ≤ 3) {D : ℝ} (hD : L ≤ D) :
    L ^ (1 / 2 : ℝ) / D * connectionThreshold (L ^ (1 / 2 : ℝ) * q) ε i ≤
      3 / 8 * connectionThreshold q ε i := by
  have hL0 : 0 < L := by linarith
  have hct : 0 ≤ connectionThreshold (L ^ (1 / 2 : ℝ) * q) ε i :=
    (connectionThreshold_pos (mul_pos (Real.rpow_pos_of_pos hL0 _) hq) i).le
  have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
  have hiε : (i : ℝ) * ε ≤ 3 * (1 / 200) := mul_le_mul hi' hε' hε (by norm_num)
  have hexp : L ^ (1 / 2 - 1 + (-3 / 4 + i * ε) / 2) ≤ 3 / 8 := by
    calc L ^ (1 / 2 - 1 + (-3 / 4 + i * ε) / 2) ≤ L ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = (L ^ (3 / 4 : ℝ))⁻¹ := Real.rpow_neg hL0.le _
      _ ≤ (8 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL38
      _ = 3 / 8 := by norm_num
  calc L ^ (1 / 2 : ℝ) / D * connectionThreshold (L ^ (1 / 2 : ℝ) * q) ε i
      ≤ L ^ (1 / 2 : ℝ) / L ^ (1 : ℝ) * connectionThreshold (L ^ (1 / 2 : ℝ) * q) ε i := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) hL0 hD) hct
    _ = L ^ (1 / 2 - 1 + (-3 / 4 + i * ε) / 2) * q ^ (-3 / 4 + i * ε) := by
        rw [connectionThreshold]
        exact rpow_half_div_mul_rpow hL0 hq 1 _
    _ ≤ 3 / 8 * q ^ (-3 / 4 + i * ε) :=
        mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hq.le _)
    _ = 3 / 8 * connectionThreshold q ε i := by rw [connectionThreshold]

/-- **An odd side with `L^{3/4} ≥ 8/3` is at least `3`** (QED3.tex 31a47c5 l.6247). -/
theorem three_le_of_odd_of_le_rpow {L : ℕ} (hL : Odd L)
    (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) : 3 ≤ L := by
  obtain ⟨r, hr⟩ := hL
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · subst hr
    norm_num at hL38
  · omega

/-- **`t_{3,k} ≤ t_{i,k}`** for `i ≤ 3` at a charge `0 < e ≤ 1` (QED3.tex 31a47c5 l.6318:
"`t_{3,k}/16 ≤ t_{i,k}/16`"). -/
theorem connectionThreshold_three_le {q ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) {i : ℕ}
    (hi : i ≤ 3) : connectionThreshold q ε 3 ≤ connectionThreshold q ε i := by
  have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
  rw [connectionThreshold, connectionThreshold]
  exact Real.rpow_le_rpow_of_exponent_ge hq hq1 (by push_cast; nlinarith)

end Thresholds

/-! ### The one-step preservation -/

section Preservation

variable (L : ℕ) [NeZero L] (N k : ℕ) [NeZero N] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))

/-- **The one-step domain preservation for a small fluctuation** (QED3.tex 31a47c5 l.6294–6324,
for any fluctuation whose three norms are at most `z ≤ t_{3,k}/16`): for `A' ∈ Dom_{k+1}` at the
charge `L^{1/2} q` and a fluctuation `𝒵(ζ) = H_k^ph Sq_k ζ` with `|𝒵(ζ)|_i ≤ z`, the block field
`A_k(ζ) = A_k^min(A') + Sq_k ζ` lies in `Dom_k` at the charge `q ≤ 1`. The scaled field
`L^{1/2} H_{k+1}^ph A'` keeps its split (`IsLocallyGaugeRegular.scaled`, global and local norms
below `3 t_{i,k}/32`), the fluctuation is added to the global part (below `5 t_{i,k}/32`), and the
real gauge `ω_k(A')` of the background identity is removed (`sub_gradient_mem_splitGaugeDomain`).
The print instead merges the real global summand of `𝒜'` into its local representative
(l.6297–6299: below `t_{i,k+1}/2`, then `3 t_{i,k}/16`); keeping the split needs no reality. -/
theorem mem_chamberPhotonDomain_chamberBlockField_of_isLocallyRegular (hL3 : 3 ≤ L)
    (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {M : ℕ} (hM : 1 ≤ M)
    (hN : 2 * (((M / 2 : ℕ) + (L : ℝ) * M) / L + 1) ≤ N)
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (hn : L * L ^ k * N = L ^ (k + 1) * N)
    {q ε α z : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hα : 0 ≤ α)
    (hz : z ≤ connectionThreshold q ε 3 / 16)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hA' : A' ∈ chamberPhotonDomain L (k + 1) N (L * L ^ k) hn M ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α)
    (ζ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ)
    (hZ : IsLocallyRegular (L ^ k) Set.univ α z z z
      (chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ))) :
    chamberBlockField L N k bE A' ζ ∈ chamberPhotonDomain L k (L * N) (L ^ k) rfl M q ε α := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hc0 : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hA'' : chamberPhotonField L (k + 1) N hn A' ∈ gaugeDomain (ι := Fin 3) (L * L ^ k) N M
      ((L : ℝ) * M) α (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1 / 4)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2 / 4)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3 / 4) := hA'
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, b₁, hb₁, b₂, hb₂, b₃, hb₃, hS⟩ := hA''
  have hS' := hS.mono (le_max_left a₁ b₁) (le_max_left a₂ b₂) (le_max_left a₃ b₃)
    (le_max_right a₁ b₁) (le_max_right a₂ b₂) (le_max_right a₃ b₃)
  have hR := (chamberScale_conditions hL3 hM (le_refl 13)).1
  have e : L * L ^ k * N = L ^ k * (L * N) := by ring
  have hsc := IsLocallyGaugeRegular.scaled (L := L) (n := L ^ k) (N' := N) e (by omega) hS'
    (by positivity) hR hN ((L : ℝ) ^ (1 / 2 : ℝ))
  have hfield : (fun l ↦ (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * chamberPhotonField L (k + 1) N hn A'
      ((LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3))).symm l)) =
      (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' := by
    funext l
    rw [chamberPhotonField_congr_symm L (k + 1) N h hn e A' l]
    rfl
  rw [hfield, abs_of_pos hc0] at hsc
  have hSZ := IsSplitGaugeRegular.add_isLocallyRegular hsc hZ
  -- the scaled bounds are below `3 t_{i,k} / 32`
  have hct : ∀ i : ℕ, 0 < connectionThreshold q ε i := fun i ↦ connectionThreshold_pos hq i
  have hct' : ∀ i : ℕ, 0 < connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i := fun i ↦
    connectionThreshold_pos (mul_pos hc0 hq) i
  have hL2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hLα : (L : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hLα0 : 0 < (L : ℝ) ^ (-α) := Real.rpow_pos_of_pos hL0 _
  have hs₁ : (L : ℝ) ^ (1 / 2 : ℝ) / L * max a₁ b₁ < 3 / 32 * connectionThreshold q ε 1 := by
    have h1 := rpow_half_div_mul_connectionThreshold_le hL1 hL38 hq hε hε' (i := 1)
      (by norm_num) le_rfl
    have h2 : (L : ℝ) ^ (1 / 2 : ℝ) / L * max a₁ b₁ <
        (L : ℝ) ^ (1 / 2 : ℝ) / L * (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1 / 4) :=
      mul_lt_mul_of_pos_left (max_lt ha₁ hb₁) (div_pos hc0 hL0)
    linarith
  have hs₂ : (L : ℝ) ^ (1 / 2 : ℝ) / L ^ 2 * max a₂ b₂ < 3 / 32 * connectionThreshold q ε 2 := by
    have h1 := rpow_half_div_mul_connectionThreshold_le hL1 hL38 hq hε hε' (i := 2)
      (by norm_num) hL2
    have h2 : (L : ℝ) ^ (1 / 2 : ℝ) / L ^ 2 * max a₂ b₂ <
        (L : ℝ) ^ (1 / 2 : ℝ) / L ^ 2 *
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2 / 4) :=
      mul_lt_mul_of_pos_left (max_lt ha₂ hb₂) (div_pos hc0 (by positivity))
    linarith
  have hs₃ : (L : ℝ) ^ (1 / 2 : ℝ) / L ^ 2 * ((L : ℝ) ^ (-α) * max a₃ b₃) <
      3 / 32 * connectionThreshold q ε 3 := by
    have h1 := rpow_half_div_mul_connectionThreshold_le hL1 hL38 hq hε hε' (i := 3)
      (by norm_num) hL2
    have h3 : (L : ℝ) ^ (-α) * max a₃ b₃ <
        (L : ℝ) ^ (-α) * (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3 / 4) :=
      mul_lt_mul_of_pos_left (max_lt ha₃ hb₃) hLα0
    have h4 : (L : ℝ) ^ (-α) * (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3 / 4) ≤
        connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3 / 4 :=
      mul_le_of_le_one_left (by linarith [hct' 3]) hLα
    have h5 := mul_lt_mul_of_pos_left (lt_of_lt_of_le h3 h4)
      (div_pos hc0 (by positivity : (0 : ℝ) < (L : ℝ) ^ 2))
    linarith
  have hz' : ∀ i : ℕ, i ≤ 3 → z ≤ connectionThreshold q ε i / 16 := fun i hi ↦
    hz.trans (by linarith [connectionThreshold_three_le hq hq1 hε hi])
  have hz1 := hz' 1 (by norm_num)
  have hz2 := hz' 2 (by norm_num)
  have hz3 := hz' 3 le_rfl
  change chamberPhotonField L k (L * N) rfl (chamberBlockField L N k bE A' ζ) ∈
    gaugeDomain (ι := Fin 3) (L ^ k) (L * N) M ((L : ℝ) * M) α (connectionThreshold q ε 1 / 4)
      (connectionThreshold q ε 2 / 4) (connectionThreshold q ε 3 / 4)
  rw [chamberPhotonField_chamberBlockField_eq_sub_gradient L N k bE rfl h A' ζ]
  refine sub_gradient_mem_splitGaugeDomain
    ⟨_, ?_, _, ?_, _, ?_, _, ?_, _, ?_, _, ?_, hSZ⟩ _
  · linarith [hct 1]
  · linarith [hct 2]
  · linarith [hct 3]
  · linarith [hct 1]
  · linarith [hct 2]
  · linarith [hct 3]

/-- **eq:photon-domain-preserved-one-step at the step data** (QED3.tex 31a47c5
prop:photon-domain-preservation l.6254–6270, proof l.6294–6324, under eq:photon-domain-small-charge
l.6241–6248): for odd `L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis
`b`, there is a charge ceiling `ē₀ > 0` such that for every charge `0 < e_k = q ≤ ē₀`, cube side
`M ≥ 9`, level `k`, coarse side `M K'` with `K' ≥ 13`, box radius `p_{0,k} ≤ e_k^{-ε/4}`,
`A' ∈ Dom_{k+1}` at the charge `e_{k+1} = L^{1/2} e_k` and `ζ ∈ Box_k`, the block field
`A_k(ζ) = A_k^min(A') + Sq_k ζ` lies in `Dom_k`. The ceiling depends only on `(L, ε, α, b)`; it
proves `e ≤ 1`, `8 e^{3/4 - 7ε/2} ≤ 1` and `2 C_w² c_γ² c_C e^{ε/4} ≤ 1` at `C_w = 116 C_P`,
`c_C = 3 L^{9/2}` and the torus-uniform row-sum constant `c_γ` (the fluctuation enters at the
parameters `1` only, l.6316, so `C_w` needs no weakening radius). "`ℓ/L` admissible" is not used:
the scaling needs only `K' ≥ 13`. -/
theorem exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField (L : ℕ) [NeZero L]
    (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 9 ≤ M → 13 ≤ K' →
      ∀ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀,
        chamberBlockField L (M * K') k bE A' ζ ∈
          chamberPhotonDomain L k (L * (M * K')) (L ^ k) rfl M q ε α := by
  have hL3 := three_le_of_odd_of_le_rpow hL hL38
  obtain ⟨C, γ, -, hγ, -, -, -, -, -, hfl⟩ :=
    exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation hα0 hα1 L hL bE
  obtain ⟨cγ, -, hcγ⟩ := exists_summabilityConstant L κb (half_pos hγ) one_pos
  have hrate : (0 : ℝ) < 3 / 4 - 7 * ε / 2 := by linarith
  obtain ⟨ē, hē, hēP⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
      ((eventually_mul_rpow_le (2 * (116 * C) ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)))
        one_pos (by positivity : (0 : ℝ) < ε / 4)).and (eventually_mul_rpow_le 8 one_pos hrate)))
  refine ⟨ē, hē, fun q hq hqē M k K' _ _ hM hK' p₀ hp₀ A' hA' ζ hζ ↦ ?_⟩
  obtain ⟨hq1, hch, h8⟩ := hēP q hq hqē
  have hζ' : ∀ c, |ζ c| ≤ max p₀ 0 := fun c ↦
    (abs_le.2 ⟨(hζ c (Set.mem_univ _)).1, (hζ c (Set.mem_univ _)).2⟩).trans (le_max_left _ _)
  have hlog : 2 * 402 * Real.log 1 ≤ γ * M := by
    rw [Real.log_one, mul_zero]
    exact mul_nonneg hγ.le (Nat.cast_nonneg _)
  have hZ := hfl (L ^ k) (M * K') M (L * K') M K' k hL.pow (by ring) hM
    (le_trans (by norm_num) (Nat.mul_le_mul hL3 hK')) rfl hM 1 le_rfl hlog hlog
    (Cw := 116 * C) (γw := γ / 2) (cγ := cγ) (e := q) (ε := ε) (p₀ := max p₀ 0)
    (by rw [one_pow, mul_one]) (half_pos hγ) le_rfl (hcγ (M * K')).1 (hcγ (M * K')).2.1 hq
    (le_max_right _ _) (max_le hp₀ (Real.rpow_nonneg hq.le _)) hch ζ hζ' 1 (fun _ ↦ by simp)
  rw [← chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation L (M * K') k bE hL
    M K' (by ring) (le_trans (by omega) (Nat.le_mul_of_pos_left M (pow_pos (by omega) k)))
    (le_trans (by norm_num) (Nat.mul_le_mul hL3 hK')) ζ] at hZ
  have hz : q ^ (-ε / 2) / 2 ≤ connectionThreshold q ε 3 / 16 := by
    have hsplit : q ^ (-ε / 2) = q ^ (-3 / 4 + 3 * ε) * q ^ (3 / 4 - 7 * ε / 2) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    have hpos := Real.rpow_pos_of_pos hq (-3 / 4 + 3 * ε)
    rw [connectionThreshold_three, hsplit]
    nlinarith
  exact mem_chamberPhotonDomain_chamberBlockField_of_isLocallyRegular L (M * K') k bE hL3 hL38
    (by omega) (chamberScale_conditions hL3 (by omega) hK').2 (by ring) (by ring) hq hq1 hε.le
    hε' hα0 hz A' hA' ζ hZ

/-- **Witness of eq:photon-domain-preserved-one-step at a nonzero background and a nonzero box
point**: for the data of `exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField` there is a
ceiling `ē₀ > 0` such that at every charge `0 < q ≤ ē₀`, cube side `M ≥ 9`, level `k` and
`K' ≥ 13` some NONZERO `A' ∈ Dom_{k+1}` (a multiple of one link, from the openness of
`Dom_{k+1}`) and the NONZERO box point `ζ ≡ e_k^{-ε/4}` (the corner of `Box_k` at the printed
radius) give `A_k(ζ) ∈ Dom_k`. -/
theorem exists_chargeCeiling_ne_zero_mem_chamberPhotonDomain_chamberBlockField (L : ℕ) [NeZero L]
    (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 9 ≤ M → 13 ≤ K' →
      ∃ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ, A' ≠ 0 ∧
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α ∧
      ∃ ζ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ, ζ ≠ 0 ∧
        (∀ c, ζ c = q ^ (-ε / 4)) ∧
        chamberBlockField L (M * K') k bE A' ζ ∈
          chamberPhotonDomain L k (L * (M * K')) (L ^ k) rfl M q ε α := by
  obtain ⟨ē, hē, hP⟩ :=
    exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē, hē, fun q hq hqē M k K' _ _ hM hK' ↦ ?_⟩
  have hn : L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') := by ring
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  -- a nonzero background in the open set `Dom_{k+1}`
  have hΦ : Continuous
      ((linkTransport (ι := Fin 3) ((towerSize_eq (k + 1)).trans hn.symm)).toLinearMap ∘ₗ
        lineLandauMinimizer (ι := Fin 3) L (M * K') (k + 1)) :=
    LinearMap.continuous_of_finiteDimensional _
  have hf : Continuous (chamberPhotonField L (k + 1) (M * K') hn) :=
    continuous_pi fun l ↦ Complex.continuous_ofReal.comp ((continuous_apply l).comp hΦ)
  have hU := (isOpen_splitGaugeDomain (ι := Fin 3) (n := L * L ^ k) (N := M * K') (M := M)
    (R := (L : ℝ) * M) (t₁ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1 / 4)
    (t₂ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2 / 4)
    (t₃ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3 / 4)
    (u₁ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1 / 4)
    (u₂ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2 / 4)
    (u₃ := connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3 / 4) hα0).preimage hf
  have h0 := zero_mem_chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) hn M hLq ε α
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  let l₀ : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) := ⟨0, 0⟩
  set A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ := (r / 2) • Pi.single l₀ 1 with hA'
  have hA'0 : A' ≠ 0 := by
    intro h
    have h1 := congrFun h l₀
    simp only [hA', Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Pi.zero_apply] at h1
    linarith
  have hA'mem : A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) hn M
      ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α := by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, hA', norm_smul, Pi.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  -- a noncentral face, hence a nonzero box point
  have hne : Nonempty (NoncentralFace (Fin 3) L (M * K')) := by
    rw [← Fintype.card_pos_iff]
    have hcard := card_noncentralFace (ι := Fin 3) (L := L) (N := M * K') hL
    rw [Fintype.card_fin] at hcard
    norm_num at hcard
    have hN0 : 0 < (M * K') ^ 3 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne _)) 3
    have hL3 := three_le_of_odd_of_le_rpow hL hL38
    have h9 : (M * K') ^ 3 * 9 ≤ (M * K') ^ 3 * L ^ 2 :=
      Nat.mul_le_mul_left _ (by nlinarith)
    linarith
  obtain ⟨f₀⟩ := hne
  have hp : 0 < q ^ (-ε / 4) := Real.rpow_pos_of_pos hq _
  refine ⟨A', hA'0, hA'mem, fun _ ↦ q ^ (-ε / 4), fun h ↦ hp.ne' (congrFun h (Sum.inr f₀)),
    fun _ ↦ rfl, hP q hq hqē M k K' hM hK' _ le_rfl A' hA'mem _ fun c _ ↦ ?_⟩
  exact ⟨by linarith, le_rfl⟩

end Preservation

/-! ### Step A2 at the step data as a theorem -/

section ChangeOfVariables

/-- **Step A2 at the data of `thm:rgnl-current-step`, closed** (QED3.tex 31a47c5 l.12695–12747
with prop:rg-step-density-identity, proof l.10780–10798, the domains of l.10593–10612 and
eq:photon-domain-preserved-one-step l.6264–6270): for odd `L` with `L^{3/4} ≥ 8/3`,
`0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there is a charge ceiling `ē₀ > 0` (fixed by
`(L, ε, α, b)`) such that for every charge `0 < q ≤ ē₀`, cube side `M ≥ 9`, level `k`, coarse
side `M K'` with `K' ≥ 13`, `𝓔 ∈ K_k^{x,ℂ}` (`chamberActivitySpace`, its gauge clause is used),
box radius `p₀ ≤ q^{-ε/4}`, `A' ∈ Dom_{k+1}` and `𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, the
change of variables of the step holds: `T_k^x` of the input densities at `A_k(ζ)` is the block
transformation with the gauge-free averages of `𝒯 + A_χ` and the unphased outgoing fields of the
densities at the photon connection `𝒜 + 𝒵(ζ)`. The r9 reduction
`stepTransform_chamberInputDensity_eq_blockTransform_of_mem_chamberActivitySpace` with its premise
`hP` discharged by `exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField`; no premise
is another statement's conclusion. -/
theorem exists_chargeCeiling_stepTransform_chamberInputDensity_eq_blockTransform (L : ℕ)
    [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₀ →
    ∀ (ρ μk : ℝ) (M k K' K : ℕ) [NeZero M] [NeZero K'] [NeZero K]
      [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))],
      9 ≤ M → 13 ≤ K' →
    ∀ (cube : ChamberSite (L ^ k * (L * (M * K'))) → Fin 3 → ZMod K) (κ : ℝ)
      (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset (Fin 3 → ZMod K)))
      (𝔓 : Finset (Fin 3 → ZMod K) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
      (𝓔 : Finset (Fin 3 → ZMod K) → connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
          ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
          (connectionThreshold q ε 3) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
        ExteriorAlgebra ℂ
          (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
      (h𝓔K : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M K q ε α κ ((L : ℝ) * M))
      (p₀ : ℝ), p₀ ≤ q ^ (-ε / 4) →
    ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
      A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
    ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L (M * K'))
        (chamberStepBlockPhase L k (M * K') q αχ A' C') (1 / L) L
        (chamberStepOutgoingPhase L k (M * K') q A')
        (fun ζ ↦ chamberInputDensity ρ μk L k (L * (M * K')) (L ^ k * M) rfl cube q α αχ εv m
          Pol 𝔓 (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
          (chamberBlockField L (M * K') k bE A' ζ)
          (connectionScale L (L ^ k) (M * K') (C', 0)).1) =
      ExteriorAlgebra.WeightedEven.blockTransform 1 1 1
        (Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
          (chamberBlockPhase L k (M * K') q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
          (chamberBlockPhase L k (M * K') q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ) e)⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
        (fun ζ ↦ inputDensityAt (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk εv (L * (M * K'))
          (∑ X ∈ Pol, 𝔓 X (connectionScale L (L ^ k) (M * K') (C', 0)).1)
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE ζ) +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              chamberPhotonField L k (L * (M * K')) rfl
                (chamberBlockFluctuation L (M * K') k bE ζ) +
                (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          ⟨chamberStepInteraction ρ μk L k (L * (M * K')) (L ^ k * M) rfl cube q α αχ m Pol
            (extendFamily _ 𝓔)
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              chamberPhotonField L k (L * (M * K')) rfl
                (chamberBlockFluctuation L (M * K') k bE ζ))
            (connectionScale L (L ^ k) (M * K') (C', 0)).1,
            chamberStepInteraction_mem_even ρ μk L k (L * (M * K')) (L ^ k * M) rfl cube q α αχ m
              Pol (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K) _ _⟩) := by
  obtain ⟨ē, hē, hP⟩ :=
    exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē, hē, fun q hq hqē ρ μk M k K' K _ _ _ _ _ _ hM hK' cube κ αχ εv m Pol 𝔓 𝓔 h𝓔K p₀
    hp₀ A' hA' C' hC' ↦ ?_⟩
  have hL3 := three_le_of_odd_of_le_rpow hL hL38
  obtain ⟨hR, hN⟩ := chamberScale_conditions hL3 (by omega : 1 ≤ M) hK'
  exact stepTransform_chamberInputDensity_eq_blockTransform_of_mem_chamberActivitySpace L k
    (M * K') ρ μk M K bE (by ring) (by ring) cube hq (by linarith) hα0 κ hR hN αχ εv m Pol 𝔓 𝓔
    h𝓔K p₀ A' hA' C' hC' fun ζ hζ ↦ hP q hq hqē M k K' hM hK' p₀ hp₀ A' hA' ζ hζ

/-- **Witness of the hypotheses of
`exists_chargeCeiling_stepTransform_chamberInputDensity_eq_blockTransform`**: below its ceiling,
at every odd cube side `M ≥ 9`, level `k` and `K' ≥ 13`, a NONZERO background `A' ∈ Dom_{k+1}`, the
NONZERO vacuum family `𝓔 = 1 ∈ K_k^{x,ℂ}` (at every `κ`, coarse side `K = L K'`) and
`𝒞' = 0 ∈ 𝔛_{k+1}` satisfy them. -/
theorem exists_chargeCeiling_stepTransform_hypotheses (L : ℕ) [NeZero L] (hL : Odd L)
    (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₀ →
    ∀ (M k K' : ℕ) [NeZero M] [NeZero K']
      [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))],
      9 ≤ M → Odd M → 13 ≤ K' → ∀ κ : ℝ,
    ∃ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ, A' ≠ 0 ∧
      A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α ∧
      (fun _ _ ↦ 1) ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ
        ((L : ℝ) * M) ∧
      (0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ∈
        differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) := by
  obtain ⟨ē, hē, hW⟩ :=
    exists_chargeCeiling_ne_zero_mem_chamberPhotonDomain_chamberBlockField L hL hL38 hε hε' hα0
      hα1 bE
  refine ⟨ē, hē, fun q hq hqē M k K' _ _ _ hM hMo hK' κ ↦ ?_⟩
  obtain ⟨A', hA'0, hA', -⟩ := hW q hq hqē M k K' hM hK'
  exact ⟨A', hA'0, hA', one_mem_chamberActivitySpace_of_mul_eq (by ring) hL.pow hMo,
    zero_mem_differenceDomain_chamber
      (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq)⟩

end ChangeOfVariables

/-! ### The printed box radius `p_{0,k} = (-log e_k)^{p_0}` -/

section LogRadius

/-- **The printed box radius is below `e^{-ε/4}` at small charge** (the first condition of
eq:photon-domain-small-charge, QED3.tex 31a47c5 l.6243, at the printed `p_{0,k} = v_k^{p_0}`,
`v_k = -log e_k`, l.6237–6238, l.13350–13354): for every exponent `p` and `ε > 0`,
`(-log e)^p ≤ e^{-ε/4}` for every small positive `e` (`t^p e^{-εt/4} → 0` at `t = -log e`). -/
theorem eventually_neg_log_rpow_le_rpow (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), (-Real.log e) ^ p ≤ e ^ (-ε / 4) := by
  have h1 : Tendsto (fun e : ℝ ↦ -Real.log e) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (ε / 4) (by positivity)).comp h1
  filter_upwards [h2.eventually (eventually_le_nhds one_pos), self_mem_nhdsWithin] with e he he0
  have he0' : 0 < e := he0
  simp only [Function.comp_apply] at he
  have hexp : Real.exp (-(ε / 4) * -Real.log e) = e ^ (ε / 4) := by
    rw [Real.rpow_def_of_pos he0']
    congr 1
    ring
  rw [hexp] at he
  have hpos : 0 < e ^ (ε / 4) := Real.rpow_pos_of_pos he0' _
  rw [show -ε / 4 = -(ε / 4) by ring, Real.rpow_neg he0'.le, ← one_div]
  exact (le_div_iff₀ hpos).2 he

/-- **eq:photon-domain-preserved-one-step at the step data and the printed box radius**
(QED3.tex 31a47c5 prop:photon-domain-preservation l.6254–6270 with `Box_k` of radius
`p_{0,k} = (-log e_k)^{p_0}`, l.6237–6238, l.10591): for every exponent `p` (the print's `p_0`,
l.20933) there is a charge ceiling `ē₀ > 0` such that for every `0 < q ≤ ē₀` the radius
`(-log q)^p` is positive and every `A' ∈ Dom_{k+1}` and `ζ ∈ Box_k` of that radius give
`A_k(ζ) ∈ Dom_k`; `p_{0,k} ≤ e_k^{-ε/4}` is proved from the ceiling
(`eventually_neg_log_rpow_le_rpow`). -/
theorem exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField_neg_log (L : ℕ)
    [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p : ℝ) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₀ → 0 < (-Real.log q) ^ p ∧
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 9 ≤ M → 13 ≤ K' →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-(-Real.log q) ^ p) ((-Real.log q) ^ p),
        chamberBlockField L (M * K') k bE A' ζ ∈
          chamberPhotonDomain L k (L * (M * K')) (L ^ k) rfl M q ε α := by
  obtain ⟨ē, hē, hP⟩ :=
    exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField L hL hL38 hε hε' hα0 hα1 bE
  obtain ⟨ē', hē', hē'P⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    ((eventually_neg_log_rpow_le_rpow p hε).and
      ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds))
  refine ⟨min ē ē', lt_min hē hē', fun q hq hqē ↦ ?_⟩
  obtain ⟨hlog, hq1⟩ := hē'P q hq (hqē.trans (min_le_right _ _))
  exact ⟨Real.rpow_pos_of_pos (neg_pos.2 (Real.log_neg hq hq1)) p,
    fun M k K' _ _ hM hK' A' hA' ζ hζ ↦
      hP q hq (hqē.trans (min_le_left _ _)) M k K' hM hK' _ hlog A' hA' ζ hζ⟩

end LogRadius

end AbelianGauge
