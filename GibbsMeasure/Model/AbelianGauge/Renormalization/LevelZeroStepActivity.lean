/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionSpec
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermFold

/-!
# The outgoing activity of the level-zero step: `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0) ∈ K_1^x`

QED3.tex 31a47c5, thm:rgnl-current-step (l.12695–12742) at `k = 0`, where `𝓔 = 0` (l.12699) and
the outgoing activity is `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)` (l.12730–12733): "Moreover
`𝓔⁺ ∈ K_{k+1}^x`" with eq:rgnl-activity-step-bound (l.12717–12722) at `‖𝓔‖ = 0`,
`‖𝓔⁺‖_1^x ≤ e_1^{1/4-2ε} + e_0^{1/4-6ε}`.

* `exists_odd_levelZeroVolume_le`: the volume condition `M v² ≤ ℓ` (`ℓ = L M K'`) holds at an
  odd `K' = L K''`, `K'' ≥ 13`, for every `v`.
* `exists_chargeCeiling_levelZeroDeterminantGain`: the charge part of the determinant gain
  conditions below one ceiling.
* `exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace`: **`𝓔⁺ ∈ K_1^x` with
  the bound**, for lane C9-B's reblocked determinant term
  (`exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_mem_chamberActivitySpace`
  at `k = 0`) and lane C9's level-zero scaled correction
  (`exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace`) at the same data.
* `levelZeroSingleScaledCorrection` (`_apply`, `rfl`): the one-connection correction formed from
  `(m, 0)`, the level-zero chain at `(𝒜, 0)`.
* `exists_chargeCeiling_levelZeroStepActivity_zero_mem_chamberRealSingleActivitySpace`:
  **`Φ_0(m, 0) = 𝓛E_0^det + E_0^*(m, 0)|_0 ∈ K_1` with the same bound** (l.12869–12876,
  eq:rgfl-activity-recursion at `j = 0`).

The determinant bound is a theorem about the carrier's `chamberDeterminantTerm` (cornered blocks):
as a statement about the printed `δE_0^det` it is a REDUCTION on Divergences DEF-W111-CHAR (a) and
the printed `C_d` at `k = 0`; the identity of `levelZeroScaledCorrection` with the printed `E_0^*`
rests on the step's density identities (lane C9-B). Every hypothesis here is data.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
* [RN1] *Relevant extraction and contraction of local interactions*, §2.2 (the activity spaces).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

section Volume

/-- **The volume condition is satisfiable at every charge** (witness of the hypothesis
`M (-log e)² ≤ L M K'` of `exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace`,
the standing `ℓ ≥ M r_0 ≥ M v_0²` of QED3.tex 31a47c5 l.11203–11205, l.8441–8442, at `v = -log e`):
for `L ≥ 1`, every `M` and every real `v`, `K'' = 2⌈v²⌉ + 13` is odd, `K'' ≥ 13`, and
`M v² ≤ L M (L K'')` (so `K' = L K''` is an admissible volume, l.9479–9480). -/
theorem exists_odd_levelZeroVolume_le (L M : ℕ) (hL : 1 ≤ L) (v : ℝ) :
    ∃ K'' : ℕ, Odd K'' ∧ 13 ≤ K'' ∧ (M : ℝ) * v ^ 2 ≤ ((L * (M * (L * K'')) : ℕ) : ℝ) := by
  refine ⟨2 * ⌈v ^ 2⌉₊ + 13, ⟨⌈v ^ 2⌉₊ + 6, by ring⟩, by omega, ?_⟩
  have hc : v ^ 2 ≤ 2 * (⌈v ^ 2⌉₊ : ℝ) + 13 := by
    have := Nat.le_ceil (v ^ 2)
    have h0 : (0 : ℝ) ≤ ⌈v ^ 2⌉₊ := Nat.cast_nonneg _
    linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hK0 : (0 : ℝ) ≤ 2 * (⌈v ^ 2⌉₊ : ℝ) + 13 := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hMK : (M : ℝ) * v ^ 2 ≤ M * (2 * (⌈v ^ 2⌉₊ : ℝ) + 13) :=
    mul_le_mul_of_nonneg_left hc hM0
  have hLL : (1 : ℝ) ≤ L * L := by nlinarith
  push_cast
  calc (M : ℝ) * v ^ 2 ≤ M * (2 * (⌈v ^ 2⌉₊ : ℝ) + 13) := hMK
    _ ≤ (L * L) * (M * (2 * (⌈v ^ 2⌉₊ : ℝ) + 13)) :=
        le_mul_of_one_le_left (mul_nonneg hM0 hK0) hLL
    _ = L * (M * (L * (2 * (⌈v ^ 2⌉₊ : ℝ) + 13))) := by ring

end Volume

section StepActivity

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **The gain conditions of the determinant term below one ceiling**: for `ε > 0` and a block
side `M`, every small positive charge has `-log e ≥ 9`, `e^ε ≤ 1/4` and
`8 M (-log e / 4 + 4) e^ε ≤ 1` (the charge part of eq:determinant-gain-conditions, QED3.tex
31a47c5 l.8436–8441, in the form carried by lane C9-B's fold; a standing condition of the step,
l.11265–11267). -/
theorem exists_chargeCeiling_levelZeroDeterminantGain {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē → 9 ≤ -Real.log e ∧ e ^ ε ≤ 1 / 4 ∧
      8 * M * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 := by
  have ht : Tendsto (fun e : ℝ ↦ -Real.log e) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h2 : Tendsto (fun e : ℝ ↦ e ^ ε) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 ε (Or.inr hε.le)).tendsto
    rw [Real.zero_rpow hε.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun e : ℝ ↦ 8 * M * (-(Real.log e * e ^ ε) / 4 + 4 * e ^ ε)) (𝓝[>] 0)
      (𝓝 0) := by
    have h := (((tendsto_log_mul_rpow_nhdsGT_zero hε).neg.div_const 4).add
      (h2.const_mul 4)).const_mul (8 * M)
    simp only [neg_zero, zero_div, mul_zero, add_zero] at h
    exact h
  refine exists_pos_forall_le_of_eventually_nhdsGT ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 9),
    eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 4) hε,
    hg.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with e h1 h2 h3
  refine ⟨h1, by rwa [one_mul] at h2, ?_⟩
  calc 8 * M * (-Real.log e / 4 + 4) * e ^ ε
      = 8 * M * (-(Real.log e * e ^ ε) / 4 + 4 * e ^ ε) := by ring
    _ ≤ 1 := h3

/-- **`𝓔⁺ ∈ K_1^x` with eq:rgnl-activity-step-bound at `k = 0`** ([NL1] thm:rgnl-current-step,
QED3.tex 31a47c5 l.12717–12722 at `𝓔 = 0`: "Moreover `𝓔⁺ ∈ K_{k+1}^x` and `‖𝓔⁺‖_{k+1}^x ≤
c_fl L^{-1/4+2ε} ‖𝓔‖_k^x + e_{k+1}^{1/4-2ε} + e_k^{1/4-6ε}`", with the level-zero data
l.12730–12733 "`𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)`"). The quantifiers follow the print
(l.11240–11263): the fixed parameters (`ρ`, the rate `κ ≥ 7κ₀ + 7` with `L(κ - 6κ₀ - 4) - 1 ≥ κ`,
odd `L ≥ 5`, the domain exponent `0 ≤ θ < 1`, MBM1's reflection eigenbasis, `0 < ε ≤ 1/200`, the
Hölder exponent `0 < αh < 1` of FBM1's zero-row bounds); then FBM1's constants `γd > 0`,
`a' ≥ 0` (`IsZeroRowConstant`, eq:zero-row-bounds); then every large block side `M = L^j` (the
printed `M > 4L`, `M^{α₀} - 1 ≥ e^{N_c κ + log 6 c_X}` and FBM1's `M ≥ M_F(a', C_V, κ + 2)`) and
the box exponent `p`; then ONE charge ceiling `ē > 0` (the least of the ceilings of the two
components and of `exists_chargeCeiling_levelZeroDeterminantGain`). For every charge `0 < e ≤ ē`
and the constants of `C_d = determinantCalibConst C^F C_P^{ph} γ_w M` (`γ_w ≥ 0`,
`C^F ≥ 32 a' e^{27(κ+2)}`, l.21016–21018) with the printed fixed charge condition
`8 c_rb L³ C_d M³ e^{2ε} ≤ 1` (l.12688–12690, in eq:rgnl-fixed-smallness l.11262; it holds below a
ceiling, `eventually_mul_rpow_le`), every odd volume `K' ≥ 13` with the standing volume condition
`M (-log e)² ≤ L M K'`
(`ℓ ≥ M r_0`, l.11203–11205; carried, it depends on `K'`; witness
`exists_odd_levelZeroVolume_le`), lattice mass `0 ≤ m ≤ 1`, leg exponent `α ≥ 0`, the source's
antiperiodic character, real `m'` with `|m'| ≤ 8 e^{3/4-8ε}`, the generator orders, the source's
wall-connected polymer families, the weights `h_0/4` and every generator map `f` of the scalar
determinant term (its value does not depend on `f`), the family
`𝓛δE_0^det + E_0^*(m', 0)` restricted to the level-`1` connection domain (charge `L^{1/2} e`,
radius `L M`) is the family of an element of `K_1^x` (`chamberRealActivitySpace`) of norm at most
`(L^{1/2} e)^{1/4-2ε} + e^{1/4-6ε}`. Both terms are at the same data: FBM1's `γ = diag(σ, -σ)`
(`chamberGamma`), `γ₅`, the weights `(6, 6√2, 6√2, 6)`, `b_L = 1/L`, `ρ`, `m`, the charge, the
character, the step maps and the reblocking family `𝒳'`. Proof: lane C9-B's fold at `k = 0`
(membership, the bound `8 c_rb L³ C_d M³ e^{1/4}`, reality; `mk_mem_chamberRealActivitySpace`),
lane C9's `E_0^* ∈ K_1^x` with `‖E_0^*‖ ≤ e^{1/4-6ε}`, the sum in the real subspace,
`activityNorm_add_le`, and the last two steps of eq:rgnl-reblocked-determinant
(`8 c_rb L³ C_d M³ e^{1/4} ≤ e^{1/4-2ε} ≤ e_1^{1/4-2ε}`). A theorem about the carrier's objects; as
a statement about the printed `𝓔⁺` it is a REDUCTION on Divergences DEF-W111-CHAR (a) (the
carrier's cornered `chamberDeterminantTerm` against FBM1's centred blocks) and the printed `C_d`
at `k = 0` (the hypothesis `C^F ≥ 32 a' e^{27(κ+2)}` at the carrier's `a'`), and the identity of
`levelZeroScaledCorrection` with the printed `E_0^*` rests on the step's density identities. -/
theorem exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (p : ℝ),
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
        e ^ (2 * ε) ≤ 1 →
      ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → m ≤ 1 → 13 ≤ K' → Odd K' →
        (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) → starRingEnd ℂ m' = m' →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        ∃ E ∈ chamberRealActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ
            κ ((L : ℝ) * M),
          E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
              θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (fun Y ζ ↦ reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K')) f
                (connectionScale L (L ^ 0) (M * K'))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L M K' 0 m e αχ) X ζ)) Y ζ +
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m
                chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y ζ) ∧
          activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
            E.1 ≤ ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) +
              e ^ (1 / 4 - 6 * ε)) := by
  obtain ⟨γd, hγd, a', ha', hZ, H⟩ :=
    exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_mem_chamberActivitySpace
      hρ hρ1 L hL hL5 hε hε1 hαh0 hαh1
  refine ⟨γd, hγd, a', ha', hZ, ?_⟩
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hκ0 : decay₀ ≤ κ := by linarith
  have hκL : κ ≤ L * (κ - decay₀ - 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L) hd₀]
  obtain ⟨ē₀, hē₀, H₀⟩ := H κ hκ0 hκL
  have hw0 : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> simp
  have hthr : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop,
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ (M : ℝ) := by
    refine Filter.eventually_map.2 ?_
    have ht : Tendsto (fun j : ℕ ↦ (L : ℝ) ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (show 1 < L by omega))
    filter_upwards [ht.eventually_ge_atTop
      (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2))] with j hj
    show fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ ((L ^ j : ℕ) : ℝ)
    exact_mod_cast hj
  have hpow : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∃ j, 2 ≤ j ∧ M = L ^ j :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦ ⟨j, hj, rfl⟩)
  filter_upwards [exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace
    ![6, 6 * √2, 6 * √2, 6] ρ hρ hρ1 hw0 rfl hκ L hL hL5 hLκ (bL := (L : ℝ)⁻¹) (by positivity)
    hθ0 hθ1 hb, hthr, hpow] with M hR hM hj
  intro _ p
  obtain ⟨ē₁, hē₁, H₁⟩ := hR ε p hε hε1
  obtain ⟨j, hj2, hMj⟩ := hj
  have hM' : M = L * L ^ (j - 1) := by
    rw [hMj, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
  have hLM : L ∣ M := ⟨_, hM'⟩
  have hoddM : Odd (M / L) := by
    rw [hM', Nat.mul_div_cancel_left _ (NeZero.pos L)]
    exact hL.pow
  have h4 : 4 * L < M := by
    have h := pow_le_pow_right₀ (show 1 ≤ L by omega) hj2
    rw [← hMj, pow_two] at h
    nlinarith [Nat.mul_le_mul_right L hL5]
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_chargeCeiling_levelZeroDeterminantGain hε (M : ℝ)
  refine ⟨min ē₀ (min ē₁ ē₃), lt_min hē₀ (lt_min hē₁ hē₃), fun e he heē CF CPph γw hγw hCF hc K'
    _ m hm hm1 hK' hK'o hℓ α hα αχ hχ m' hm' hreal _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳 h𝒴 hΛ h𝒳' _ wl _ _ hwl G f ↦
    ?_⟩
  obtain ⟨hv, heε, hgain⟩ := H₃ e he (heē.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hm1' : m ≤ 1 / ((L ^ 0 : ℕ) : ℝ) := by
    rw [pow_zero, Nat.cast_one, div_one]
    exact hm1
  obtain ⟨hmemD, hnormD, hrealD⟩ := H₀ CF CPph γw hγw hCF M K' hLM hoddM h4 hM hK'o hK' 0 m hm
    hm1' e he (heē.trans (min_le_left _ _)) hv heε hgain hℓ θ hθ0 αχ
    (exp_sq_eq_one_of_antiperiodic hχ) f 𝒳' h𝒳'
  obtain ⟨E₁, hE₁, hE₁eq, hE₁n⟩ := H₁ e he
    (heē.trans ((min_le_right _ _).trans (min_le_left _ _))) K' m hm hK' hK'o α hα αχ hχ m' hm'
    hreal h𝒳 h𝒴 hΛ h𝒳' wl hwl
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hw : 0 ≤ fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    activityLegWeight_nonneg (Real.rpow_pos_of_pos he' _).le (Real.rpow_pos_of_pos he' _).le _
  have hdet : 8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
      determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤
      ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) := by
    have hsplit : e ^ (1 / 4 : ℝ) = e ^ (2 * ε) * e ^ (1 / 4 - 2 * ε) := by
      rw [← Real.rpow_add he]
      congr 1
      ring
    have hpos : 0 ≤ e ^ (1 / 4 - 2 * ε) := (Real.rpow_pos_of_pos he _).le
    have hLe : e ≤ (L : ℝ) ^ (1 / 2 : ℝ) * e :=
      le_mul_of_one_le_left he.le (Real.one_le_rpow hL1 (by norm_num))
    calc 8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ)
        = (8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (2 * ε)) *
            e ^ (1 / 4 - 2 * ε) := by
          rw [hsplit]
          ring
      _ ≤ 1 * e ^ (1 / 4 - 2 * ε) := mul_le_mul_of_nonneg_right hc hpos
      _ = e ^ (1 / 4 - 2 * ε) := one_mul _
      _ ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) :=
          Real.rpow_le_rpow he.le hLe (by linarith)
  obtain ⟨E₂, hE₂, hE₂eq, hE₂n⟩ := exists_mem_chamberRealActivitySpace_restrictFamily hmemD
    hrealD ((activityNorm_restrictFamily _).symm.trans_le hnormD)
  refine ⟨E₂ + E₁, add_mem hE₂ hE₁, ?_, ?_⟩
  · rw [Submodule.coe_add, hE₂eq, hE₁eq]
    rfl
  · rw [Submodule.coe_add, ENNReal.ofReal_add (Real.rpow_pos_of_pos he' _).le
      (Real.rpow_pos_of_pos he _).le]
    exact (activityNorm_add_le hw _ _).trans
      (add_le_add (hE₂n.trans (ENNReal.ofReal_le_ofReal hdet)) hE₁n)

end StepActivity

section Single

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The one-connection level-zero scaled correction** `𝒜 ↦ E_0^*(Y; 𝒜, 0)` (data; QED3.tex
31a47c5 l.12542–12543 "Restriction to `𝒞 = 0` gives the one-connection correction formed from
`(m, 𝓔|_0)`", l.13544–13546 "These are the corresponding maps proved earlier"): at `k = 0` the
incoming activity is `𝓔 = 𝓔|_0 = 0` (l.8688–8690) and the one-connection correction formed from
`(m, 0)` is the level-zero chain `levelZeroScaledCorrection` read at `(𝒜, 0)` (the convention of
`chamberSingleScaledCorrection` at `k ≥ 1`; review RV87 F4). It enters
`Φ_0(m, 0) = 𝓛E_0^det + E_0^*(m, 0)|_0` (eq:rgfl-activity-recursion at `j = 0`, l.13533–13546). -/
def levelZeroSingleScaledCorrection
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ) :=
  fun Y A ↦ levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' Y (A, 0)

/-- The one-connection level-zero scaled correction is the chain at `(𝒜, 0)`. -/
theorem levelZeroSingleScaledCorrection_apply
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) :
    levelZeroSingleScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' Y A =
      levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' Y (A, 0) :=
  rfl

end Single

section StepSingle

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **`Φ_0(m, 0) = 𝓛E_0^det + E_0^*(m, 0)|_0 ∈ K_1` with the same bound** (QED3.tex 31a47c5
l.12869–12876: "The restriction to zero external connection commutes with all three terms of
eq:rgnl-full-step. The determinant difference there becomes `E_k^d(X, 𝒜) - E_k^d(X, 0)`";
eq:rgfl-activity-recursion at `j = 0`, l.13533–13546, `Φ_j` l.13552–13554; the one-connection
space `K_1` and "Restriction `𝓔|_0` preserves the real and complex spaces and has norm at most
one", l.8673–8678). With the quantifiers, data and charge ceiling of
`exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace`, the one-connection
family `𝒜 ↦ 𝓛δE_0^det(Y; 𝒜, 0) + E_0^*(Y; 𝒜, 0)` (`𝓛δE_0^det(Y; 𝒜, 0) = 𝓛E_0^det(Y, 𝒜)` by
`Extraction.determinantShift_zero_snd`; the second term is `levelZeroSingleScaledCorrection`)
restricted to the level-`1` gauge domain `R̃_1` is the family of an element of `K_1`
(`chamberRealSingleActivitySpace`) of norm at most `(L^{1/2} e)^{1/4-2ε} + e^{1/4-6ε}`. Proof: the
two-connection theorem read at `(𝒜, 0)` (`exists_mem_chamberRealSingleActivitySpace_apply_zero`,
`restrictFamily_apply_zero_mem_chamberSingleActivitySpace_of_mem`). Labels as the two-connection
theorem (a theorem about the carrier's objects; for the printed `Φ_0` a REDUCTION on Divergences
DEF-W111-CHAR (a), the printed `C_d` at `k = 0`, and the step's density identities). -/
theorem exists_chargeCeiling_levelZeroStepActivity_zero_mem_chamberRealSingleActivitySpace
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (p : ℝ),
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
        e ^ (2 * ε) ≤ 1 →
      ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → m ≤ 1 → 13 ≤ K' → Odd K' →
        (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) → starRingEnd ℂ m' = m' →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        ∃ E ∈ chamberRealSingleActivitySpace (L * L ^ 0) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ ((L : ℝ) * M),
          E.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
            (fun Y A ↦ reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K')) f
                (connectionScale L (L ^ 0) (M * K'))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L M K' 0 m e αχ) X ζ)) Y (A, 0) +
              levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m
                chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y A) ∧
          activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
            E.1 ≤ ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) +
              e ^ (1 / 4 - 6 * ε)) := by
  obtain ⟨γd, hγd, a', ha', hZ, H⟩ :=
    exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace ρ hρ hρ1 hκ L hL hL5
      hLκ hθ0 hθ1 hb hε hε1 hαh0 hαh1
  refine ⟨γd, hγd, a', ha', hZ, ?_⟩
  filter_upwards [H] with M HM
  intro _ p
  obtain ⟨ē, hē, Hē⟩ := HM p
  refine ⟨ē, hē, fun e he heē CF CPph γw hγw hCF hc K' _ m hm hm1 hK' hK'o hℓ α hα αχ hχ m' hm'
    hreal _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳 h𝒴 hΛ h𝒳' _ wl _ _ hwl G f ↦ ?_⟩
  obtain ⟨E, hE, hEeq, hEn⟩ := Hē e he heē CF CPph γw hγw hCF hc K' m hm hm1 hK' hK'o hℓ α hα αχ
    hχ m' hm' hreal h𝒳 h𝒴 hΛ h𝒳' wl hwl f
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hF := (mem_chamberRealActivitySpace.1 hE).2
  rw [hEeq] at hF
  have hfin := hEn
  rw [hEeq, activityNorm_restrictFamily] at hfin
  obtain ⟨E', hE', hE'eq⟩ := exists_mem_chamberRealSingleActivitySpace_apply_zero he' hE hEeq
  refine ⟨E', hE', by rw [hE'eq]; rfl, ?_⟩
  rw [hE'eq]
  exact (restrictFamily_apply_zero_mem_chamberSingleActivitySpace_of_mem he' hF hfin).2

end StepSingle

end AbelianGauge
