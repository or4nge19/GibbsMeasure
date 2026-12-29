/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepWindow
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionLipschitz

/-!
# The window estimates of the printed step map at levels `k ≥ 1`, at one decay rate

The membership, size and Lipschitz lines of eq:rgfl-window-estimates (QED3.tex 31a47c5
l.13552–13573, proof l.13574–13584) for the printed one-connection map
`Φ_k(m, E) = 𝓛(R E)^nat + 𝓛 E^det + E^*(m, E)` (`chamberSingleStepActivity`) as ONE statement, at
ONE decay rate (weaker than the print, which allows every rate of
eq:rg-contraction-polymer-parameters), in the shape of the premise `hprint` of lane QED-FLOW's
`norm_chamberFlowStepSucc_le_of_printed` (real data, the real spaces `K_k`, `K_{k+1}` and their
norms, the output charge written `L^{1/2} e_k`).

* `toReal_le_window_sub_of_le_add`: the arithmetic of the Lipschitz line (the linear factor at
  most `1/16`, the coupling-Lipschitz ratio at most `e_{k+1}^ε`);
* `chamberSingleStepActivity_sub_eq`: `Φ_k(m, E) - Φ_k(m', E')` is the contraction of the lift of
  `E - E'` plus `E^*(m, E) - E^*(m', E')` (the determinant term cancels, l.13585–13586);
* `Extraction.IsRealFamily.add`, `norm_chamberRealSingleActivitySpace_eq`,
  `activityNorm_le_ofReal_of_norm_le`, `activityNorm_sub_ne_top`,
  `norm_sub_le_window_of_activityNorm_sub_le`: the reality of a sum and the norm of `K_k`
  read as the activity norm at the real generator weights;
* `exists_chargeCeiling_chamberSingleStepActivity_windowEstimates`: for every real `(m, E)` in the
  unit ball, (a) the restriction of `Φ_k(m, E)` to `R̃_{k+1}` is the family of a member of
  `K_{k+1}`, (b) the size line and (c) the Lipschitz line hold for every such member, at the rate
  of the one-rate correction
  `exists_restrictFamily_chamberSingleScaledCorrection_mem_and_activityNorm_sub_le`.

## References

* QED3.tex (31a47c5): §RG prop:rg-activity-contraction; §RGNL eq:rgnl-reblocked-determinant,
  prop:rgnl-scaled-correction, eq:rgnl-coupling-Lipschitz; §RGFL eq:rgfl-activity-recursion,
  eq:rgfl-window-estimates.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer OddCover SimpleGraph

section Lipschitz

/-- **The Lipschitz line from its two parts** (the arithmetic of QED3.tex 31a47c5 l.13569–13571
with l.13578–13580 and l.13585–13586): for `0 < q`, `L_h ≥ 1` and `7ε ≤ 1/4`, let
`a ≤ a_C + a_S` where `a_C` satisfies the window bound `a_C / w' ≤ c_L (a_E / w)` with
`c_L ≤ 1/16` (`w = q^{1/4-7ε}`, `w' = (L_h q)^{1/4-7ε}`, `a_E` finite) and
`a_S ≤ q^{1/4-6ε} (d_m + a_E / w)` with `d_m ≥ 0`. Then
`a ≤ w' (a_E / (16 w) + (L_h q)^ε (d_m + a_E / w))`, in `ℝ` through `toReal`. The second part
is bounded through `q^{1/4-6ε} ≤ (L_h q)^{1/4-6ε} = w' (L_h q)^ε`. -/
theorem toReal_le_window_sub_of_le_add {a aC aS aE : ℝ≥0∞} {q Lh cL dm ε : ℝ} (hq : 0 < q)
    (hLh : 1 ≤ Lh) (hε7 : 7 * ε ≤ 1 / 4) (ha : a ≤ aC + aS) (hE : aE ≠ ⊤)
    (hC : aC / ENNReal.ofReal ((Lh * q) ^ (1 / 4 - 7 * ε)) ≤
      ENNReal.ofReal cL * (aE / ENNReal.ofReal (q ^ (1 / 4 - 7 * ε))))
    (hcL : cL ≤ 1 / 16) (hdm : 0 ≤ dm)
    (hS : aS ≤ ENNReal.ofReal (q ^ (1 / 4 - 6 * ε) * (dm + aE.toReal / q ^ (1 / 4 - 7 * ε)))) :
    a.toReal ≤ (Lh * q) ^ (1 / 4 - 7 * ε) *
      (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16 +
        (Lh * q) ^ ε * (dm + aE.toReal / q ^ (1 / 4 - 7 * ε))) := by
  have hLq : 0 < Lh * q := mul_pos (by linarith) hq
  have hw : 0 < q ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos hq _
  have hw' : 0 < (Lh * q) ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos hLq _
  have hw0 : ENNReal.ofReal (q ^ (1 / 4 - 7 * ε)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hw
  have hw'0 : ENNReal.ofReal ((Lh * q) ^ (1 / 4 - 7 * ε)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hw'
  have hC' : aC ≤ ENNReal.ofReal cL * (aE / ENNReal.ofReal (q ^ (1 / 4 - 7 * ε))) *
      ENNReal.ofReal ((Lh * q) ^ (1 / 4 - 7 * ε)) :=
    (ENNReal.div_le_iff_le_mul (Or.inl hw'0) (Or.inl ENNReal.ofReal_ne_top)).1 hC
  have hfinC : ENNReal.ofReal cL * (aE / ENNReal.ofReal (q ^ (1 / 4 - 7 * ε))) *
      ENNReal.ofReal ((Lh * q) ^ (1 / 4 - 7 * ε)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.div_lt_top hE hw0).ne)
      ENNReal.ofReal_ne_top
  have hCr : aC.toReal ≤
      max cL 0 * (aE.toReal / q ^ (1 / 4 - 7 * ε)) * (Lh * q) ^ (1 / 4 - 7 * ε) := by
    have h := ENNReal.toReal_mono hfinC hC'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal hw.le,
      ENNReal.toReal_ofReal hw'.le, ENNReal.toReal_ofReal'] at h
  have hCfin : aC ≠ ⊤ := ne_top_of_le_ne_top hfinC hC'
  have hSfin : aS ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
  have hx : 0 ≤ aE.toReal / q ^ (1 / 4 - 7 * ε) := div_nonneg ENNReal.toReal_nonneg hw.le
  have hX : 0 ≤ dm + aE.toReal / q ^ (1 / 4 - 7 * ε) := add_nonneg hdm hx
  have hSr : aS.toReal ≤ q ^ (1 / 4 - 6 * ε) * (dm + aE.toReal / q ^ (1 / 4 - 7 * ε)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_pos_of_pos hq _).le hX)] at h
  have har : a.toReal ≤ aC.toReal + aS.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hCfin, hSfin⟩) ha
    rwa [ENNReal.toReal_add hCfin hSfin] at h
  have h6 : q ^ (1 / 4 - 6 * ε) ≤ (Lh * q) ^ (1 / 4 - 7 * ε) * (Lh * q) ^ ε := by
    rw [← Real.rpow_add hLq, show 1 / 4 - 7 * ε + ε = 1 / 4 - 6 * ε by ring]
    exact Real.rpow_le_rpow hq.le (le_mul_of_one_le_left hq.le hLh) (by linarith)
  have hS2 : q ^ (1 / 4 - 6 * ε) * (dm + aE.toReal / q ^ (1 / 4 - 7 * ε)) ≤
      (Lh * q) ^ (1 / 4 - 7 * ε) * (Lh * q) ^ ε * (dm + aE.toReal / q ^ (1 / 4 - 7 * ε)) :=
    mul_le_mul_of_nonneg_right h6 hX
  have hC2 : max cL 0 * (aE.toReal / q ^ (1 / 4 - 7 * ε)) * (Lh * q) ^ (1 / 4 - 7 * ε) ≤
      (Lh * q) ^ (1 / 4 - 7 * ε) * (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16) :=
    calc max cL 0 * (aE.toReal / q ^ (1 / 4 - 7 * ε)) * (Lh * q) ^ (1 / 4 - 7 * ε) ≤
          1 / 16 * (aE.toReal / q ^ (1 / 4 - 7 * ε)) * (Lh * q) ^ (1 / 4 - 7 * ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (max_le hcL (by norm_num)) hx)
          hw'.le
      _ = (Lh * q) ^ (1 / 4 - 7 * ε) * (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16) := by ring
  have hR : (Lh * q) ^ (1 / 4 - 7 * ε) *
      (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16 +
        (Lh * q) ^ ε * (dm + aE.toReal / q ^ (1 / 4 - 7 * ε))) =
      (Lh * q) ^ (1 / 4 - 7 * ε) * (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16) +
        (Lh * q) ^ (1 / 4 - 7 * ε) * (Lh * q) ^ ε * (dm + aE.toReal / q ^ (1 / 4 - 7 * ε)) := by
    ring
  rw [hR]
  linarith [hCr, hSr, har, hS2, hC2]

/-- **The determinant term cancels in a difference of printed step activities** (QED3.tex 31a47c5
l.13585–13586, "For differences the determinant term cancels"; eq:rgfl-activity-recursion
l.13533–13535): at the data of `chamberSingleStepActivity`, `Φ_k(m, E)(Y; 𝒜') - Φ_k(m', E')(Y; 𝒜')`
is the contraction of the first-connection lift of `E - E'` at `(𝒜', 0)` plus
`E^*(m, E)(Y; 𝒜') - E^*(m', E')(Y; 𝒜')` (`stepActivity_extendFamily_fst_apply_zero_sub` at these
data). -/
theorem chamberSingleStepActivity_sub_eq (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
    [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false]
    (m m' : ℝ) {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (E E' : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m E Y A -
        chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m' E' Y A =
      chamberContraction (rfl : M * K' = M * K') q α (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ k * M) (L * K')) (connectedPolymers (L * K'))
          (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ (E - E') X ζ.1) Y (A, 0) +
        (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
            (m : ℂ) E Y A -
          chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
            (m' : ℂ) E' Y A) := by
  unfold chamberSingleStepActivity
  convert stepActivity_extendFamily_fst_apply_zero_sub L k M K' ![6, 6 * √2, 6 * √2, 6] ρ α bE m₀
    q αχ (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
    (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
    (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
    (connectedPolymers (L * K')) (connectedPolymers (L * K')) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (polymerLiftSign (L ^ k * M) (L * K')) (chamberDeterminantTerm ρ L M K' k m₀ q αχ) E E'
    (m : ℂ) (m' : ℂ) Y A using 3

/-- **The reality requirement is additive** (home: `NormalizedCharge`, after `IsRealFamily`):
`𝐊 (E + E')(X; -ζ̄) = (E + E')(X; ζ)` when it holds for `E` and `E'`. -/
theorem Extraction.IsRealFamily.add {C G D : Type*} [LinearOrder G] [AddCommGroup D]
    [StarAddMonoid D] {kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom : Set D}
    {E E' : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (h : IsRealFamily kr dom E)
    (h' : IsRealFamily kr dom E') : IsRealFamily kr dom (E + E') := fun X ζ hζ ↦ by
  simp only [Pi.add_apply, map_add]
  rw [h X ζ hζ, h' X ζ hζ]

/-- **The norm of `K_k` is the activity norm at the real generator weights**
(`norm_holomorphicActivitySpace` with `(h⁺)^{toNNReal} = h` for the positive weights
`h_k = (e^{-1/4}, e^{-1/4+ε})`). -/
theorem norm_chamberRealSingleActivitySpace_eq {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]
    [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {e ε α κ R₀ : ℝ} (he : 0 < e)
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E : chamberRealSingleActivitySpace n N M K e ε α κ R₀) :
    ‖E‖ = (activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size K) Set.univ E.1.1).toReal := by
  have hw : ∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _)
  have h : ‖E‖ = (activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ))
      (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ)) κ (size K) Set.univ E.1.1).toReal := rfl
  simpa only [hw] using h

/-- **A ball of `K_k` in the activity norm**: `‖E‖ ≤ r` gives
`‖E‖_{h_k} ≤ r` for the activity norm at the real generator weights
(`norm_chamberRealSingleActivitySpace_eq`, the norm being finite). -/
theorem activityNorm_le_ofReal_of_norm_le {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]
    [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {e ε α κ R₀ : ℝ} (he : 0 < e)
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E : chamberRealSingleActivitySpace n N M K e ε α κ R₀) {r : ℝ} (h : ‖E‖ ≤ r) :
    activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
      κ (size K) Set.univ E.1.1 ≤ ENNReal.ofReal r := by
  have hw : ∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _)
  have hfin := activityNorm_lt_top E.1
  simp only [hw] at hfin
  rw [← ENNReal.ofReal_toReal hfin.ne, ← norm_chamberRealSingleActivitySpace_eq he E]
  exact ENNReal.ofReal_le_ofReal h

/-- **The activity norm of a difference in `K_k` is finite** (`activityNorm_le_ofReal_of_norm_le`
at `E - E'`). -/
theorem activityNorm_sub_ne_top {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]
    [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {e ε α κ R₀ : ℝ} (he : 0 < e)
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E E' : chamberRealSingleActivitySpace n N M K e ε α κ R₀) :
    activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
      κ (size K) Set.univ (E.1.1 - E'.1.1) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (activityNorm_le_ofReal_of_norm_le he (E - E') le_rfl)

/-- **A Lipschitz line between members of `K_{k'}` and `K_k` from their families**: if
`F.1.1 = a`, `F'.1.1 = b` and the activity norm of `a - b` (at the real generator weights of
`K_{k'}`) is at most `A ((‖E - E'‖_k)/B/16 + C (D + ‖E - E'‖_k / B))` with `‖E - E'‖_k` the
activity norm of `E - E'`, then `‖F - F'‖ ≤ A (‖E - E'‖ / B / 16 + C (D + ‖E - E'‖ / B))`
(`norm_chamberRealSingleActivitySpace_eq` at the two differences). -/
theorem norm_sub_le_window_of_activityNorm_sub_le {n N K n' N' K' M : ℕ} [NeZero n] [NeZero N]
    [NeZero K] [NeZero n'] [NeZero N'] [NeZero K']
    [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (n' * N') (n' * M) (Fin 2 ⊕ Fin 2))] {e e' ε α κ R₀ : ℝ}
    (he : 0 < e) (he' : 0 < e')
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (n' * N') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e' ^ (-1 / 4 : ℝ)) (e' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    {E E' : chamberRealSingleActivitySpace n N M K e ε α κ R₀}
    {F F' : chamberRealSingleActivitySpace n' N' M K' e' ε α κ R₀} {a b}
    (hF : F.1.1 = a) (hF' : F'.1.1 = b) {A B C D : ℝ}
    (h : (activityNorm (fun g ↦ activityLegWeight (e' ^ (-1 / 4 : ℝ)) (e' ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size K') Set.univ (a - b)).toReal ≤
      A * ((activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
          (ofLex g).1) κ (size K) Set.univ (E.1.1 - E'.1.1)).toReal / B / 16 +
        C * (D + (activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
          (ofLex g).1) κ (size K) Set.univ (E.1.1 - E'.1.1)).toReal / B))) :
    ‖F - F'‖ ≤ A * (‖E - E'‖ / B / 16 + C * (D + ‖E - E'‖ / B)) := by
  subst hF hF'
  have h1 := norm_chamberRealSingleActivitySpace_eq he' (F - F')
  have h2 := norm_chamberRealSingleActivitySpace_eq he (E - E')
  rw [h1, h2]
  exact h

end Lipschitz

section OneRate

/-- REDUCTION on the clauses of the determinant term and of the correction at the data, NAMED
FIRST (premises `hdet`, `hdetn`, `hdetr`: membership in `K_{k+1}^ℂ`, the norm bound `c_d e^{1/4}`
and reality of `𝓛E_k^det`, lane C9-B's
`exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem`;
`hcor`, `hcorn`, `hcorr`: the same with the norm `e^{1/4-6ε}` for `E^*(m, E)`, the one-rate
correction). **Membership, reality and the size line of `Φ_k(m, E)` at one point**
(QED3.tex 31a47c5 l.13566–13568, proof l.13574–13584): with the hypotheses of the contraction on
`K_k` (`chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace`), the linear factor
`c_fl L^{-3/8+11ε/2} ≤ 1/16` and the fixed charge condition `c_d e^{2ε} ≤ 1`, for `E ∈ K_k^ℂ` with
`‖E‖_k ≤ 4 e^{1/4-7ε}`, the restriction of `Φ_k(m, E)` to `R̃_{k+1}` lies in `K_{k+1}^ℂ`, is real
when `E` is (`m` real), and `‖Φ_k(m, E)‖_{k+1} ≤ w_{k+1}^E (‖E‖_k / (16 w_k^E) + 2 e_{k+1}^ε)`.
Proof: the three parts (`chamberSingleStepActivity_eq_add`), the contraction on `K_k` with its
window form and reality, `Extraction.IsRealFamily.add`, `toReal_le_window_of_le_add_add`. -/
theorem restrictFamily_chamberSingleStepActivity_mem_le_window_of_parts
    (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
    [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false] {κd : ℝ}
    (hL : Odd L) (hModd : Odd M) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (hq : 0 < q) (he4 : q ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * q ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * q ^ (2 * ε) ≤ 1) (h90 : 90 * sizeConst * L * M * q ^ ε ≤ 1)
    (hN : 13 * L ^ 2 * M ≤ L * (M * K')) (hκ : 7 * decay₀ + 7 ≤ κd)
    (hLκ : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (hcL : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2) ≤ 1 / 16)
    {cd : ℝ} (hcd : cd * q ^ (2 * ε) ≤ 1)
    (hdet : restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (fun Y A ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
              (connectionScale L (L ^ k) (M * K') (A, 0)))) ∈
      chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
        ((L : ℝ) * M))
    (hdetn : activityNorm
      (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
              (connectionScale L (L ^ k) (M * K') (A, 0))))) ≤
      ENNReal.ofReal (cd * q ^ (1 / 4 : ℝ)))
    (hdetr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (extendFamily _
          (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
              (connectionScale L (L ^ k) (M * K') (A, 0)))))))
    (μ : ℝ) (E : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3) (L ^ k)
      (L * (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
      (connectionThreshold q ε 3) → ExteriorAlgebra ℂ
      (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M))
    (hEB : activityNorm
        (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ E ≤
      ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)))
    (hcor : restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
        (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
        (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
        (μ : ℂ) E) ∈
      chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
        ((L : ℝ) * M))
    (hcorn : activityNorm
      (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
          (μ : ℂ) E)) ≤
      ENNReal.ofReal (q ^ (1 / 4 - 6 * ε)))
    (hcorr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3))
        (extendFamily _ E) → starRingEnd ℂ (μ : ℂ) = (μ : ℂ) →
      IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (extendFamily _
          (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
          (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
            (μ : ℂ) E)))) :
    restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E) ∈
      chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
        ((L : ℝ) * M) ∧
    (IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3))
        (extendFamily _ E) →
      IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (extendFamily _
          (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
          (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E)))) ∧
    (activityNorm
      (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E))).toReal ≤
      ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
        ((activityNorm
        (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ E).toReal /
          q ^ (1 / 4 - 7 * ε) / 16 + 2 * ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ ε) := by
  have hL2 : (2400 : ℝ) ≤ L := le_of_le_rpow_large hL2400
  have hν : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
    positivity
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hwn : 0 ≤ fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    activityLegWeight_nonneg (Real.rpow_pos_of_pos he' _).le (Real.rpow_pos_of_pos he' _).le _
  have hLh : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hqle1 : q ≤ 1 := by
    by_contra h
    have h' := Real.one_lt_rpow (lt_of_not_ge h) hε
    linarith
  obtain ⟨hcon, -, -, hwin, hconr, -⟩ :=
    chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace
      (n := L ^ k) (L := L) (M := M) (Nc := K') hL.pow hL hModd hε hεbar hα hα1 hL2400 hq he4
      h160 h9 h90 hN hκ hLκ hν hE
  have hsplit : restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E) =
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ chamberContraction (rfl : M * K' = M * K') q α (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ k * M) (L * K')) (connectedPolymers (L * K'))
          (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily _ E X ζ.1) Y (A, 0)) +
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
              (connectionScale L (L ^ k) (M * K') (A, 0)))) +
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
          (μ : ℂ) E) := by
    funext Y A
    simp only [restrictFamily, Pi.add_apply]
    exact chamberSingleStepActivity_eq_add ρ L α bE M k K' m₀ q ε αχ p₀ μ E Y A
  rewrite [hsplit]
  refine ⟨add_mem (add_mem hcon hdet) hcor, fun hr ↦ ?_, ?_⟩
  · rw [map_add, map_add]
    exact ((hconr hr).add hdetr).add (hcorr hr (Complex.conj_ofReal μ))
  · exact toReal_le_window_of_le_add_add hq hqle1 hLh hε.le (by linarith only [hεbar])
      ((activityNorm_add_le hwn _ _).trans (add_le_add (activityNorm_add_le hwn _ _) le_rfl))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEB) hwin hcL hdetn hcd hcorn

/-- REDUCTION on the coupling-Lipschitz bound of the correction at the two points, NAMED FIRST
(premise `hLip`: eq:rgnl-coupling-Lipschitz, the norm of `E^*(m, E) - E^*(m', E')` on `R̃_{k+1}`
at most `e^{1/4-6ε}(|m - m'| / e^{3/4-8ε} + ‖E - E'‖_k / e^{1/4-7ε})`, the one-rate correction).
**The Lipschitz line of `Φ_k` at two points** (QED3.tex 31a47c5 l.13569–13571, proof
l.13578–13580 and l.13585–13586): with the hypotheses of the contraction on `K_k` and the linear
factor `c_fl L^{-3/8+11ε/2} ≤ 1/16`, for `E, E' ∈ K_k^ℂ` (`‖E - E'‖_k` finite),
`‖Φ_k(m, E) - Φ_k(m', E')‖_{k+1} ≤ w_{k+1}^E (d_E / 16 + e_{k+1}^ε (d_m + d_E))`,
`d_m = |m - m'| / e^{3/4-8ε}`, `d_E = ‖E - E'‖_k / e^{1/4-7ε}`. Proof: the determinant term
cancels (`chamberSingleStepActivity_sub_eq`), the window form of the contraction on `E - E'`,
`toReal_le_window_sub_of_le_add`. -/
theorem activityNorm_restrictFamily_chamberSingleStepActivity_sub_le_window_of_parts
    (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
    [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false] {κd : ℝ}
    (hL : Odd L) (hModd : Odd M) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (hq : 0 < q) (he4 : q ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * q ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * q ^ (2 * ε) ≤ 1) (h90 : 90 * sizeConst * L * M * q ^ ε ≤ 1)
    (hN : 13 * L ^ 2 * M ≤ L * (M * K')) (hκ : 7 * decay₀ + 7 ≤ κd)
    (hLκ : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (hcL : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2) ≤ 1 / 16)
    (μ μ' : ℝ) (E E' : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3) (L ^ k)
      (L * (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
      (connectionThreshold q ε 3) → ExteriorAlgebra ℂ
      (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M))
    (hE' : E' ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M))
    (hLip : activityNorm
      (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
          (μ : ℂ) E -
        chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
          (μ' : ℂ) E')) ≤
      ENNReal.ofReal (q ^ (1 / 4 - 6 * ε) * (|μ - μ'| / q ^ (3 / 4 - 8 * ε) +
        (activityNorm
        (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ (E - E')).toReal /
          q ^ (1 / 4 - 7 * ε))))
    (hfin : activityNorm
        (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ (E - E') ≠ ⊤) :
    (activityNorm
      (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E) -
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ' E'))).toReal ≤
      ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
        ((activityNorm
        (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ (E - E')).toReal /
            q ^ (1 / 4 - 7 * ε) / 16 + ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ ε *
          (|μ - μ'| / q ^ (3 / 4 - 8 * ε) +
            (activityNorm
        (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ (E - E')).toReal /
              q ^ (1 / 4 - 7 * ε))) := by
  have hL2 : (2400 : ℝ) ≤ L := le_of_le_rpow_large hL2400
  have hν : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
    positivity
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hwn : 0 ≤ fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    activityLegWeight_nonneg (Real.rpow_pos_of_pos he' _).le (Real.rpow_pos_of_pos he' _).le _
  have hLh : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hwinD := (chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace
      (n := L ^ k) (L := L) (M := M) (Nc := K') hL.pow hL hModd hε hεbar hα hα1 hL2400 hq he4
      h160 h9 h90 hN hκ hLκ hν (sub_mem hE hE')).2.2.2.1
  have hdiff : restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E) -
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ' E') =
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ chamberContraction (rfl : M * K' = M * K') q α (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ k * M) (L * K')) (connectedPolymers (L * K'))
          (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily _ (E - E') X ζ.1) Y (A, 0)) +
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
          (μ : ℂ) E -
        chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
          (μ' : ℂ) E') := by
    funext Y A
    simp only [restrictFamily, Pi.add_apply, Pi.sub_apply]
    exact chamberSingleStepActivity_sub_eq ρ L α bE M k K' m₀ q ε αχ p₀ μ μ' E E' Y A
  rewrite [hdiff]
  exact toReal_le_window_sub_of_le_add hq hLh (by linarith only [hεbar])
    (activityNorm_add_le hwn _ _) hfin hwinD hcL
    (div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hq _).le) hLip

/-- REDUCTION on the clauses of the determinant term and of the correction at the data, NAMED
FIRST (premises `hdet`, `hdetn`, `hdetr`, `hcor1`: lane C9-B's determinant term and the first part
of the one-rate correction at these data). **Target (a) in the shape of `hprint`**: for real
`(m, E)` in the unit ball (`E ∈ K_k`), the restriction of `Φ_k(m, E)` to `R̃_{k+1}` is the family
of a member of `K_{k+1}` (`restrictFamily_chamberSingleStepActivity_mem_le_window_of_parts`, the
reality of the output and `mk_mem_chamberRealSingleActivitySpace`). -/
theorem exists_mem_chamberRealSingleActivitySpace_restrictFamily_chamberSingleStepActivity_of_parts
    (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
    [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false] {κd : ℝ}
    (hL : Odd L) (hModd : Odd M) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (hq : 0 < q) (he4 : q ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * q ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * q ^ (2 * ε) ≤ 1) (h90 : 90 * sizeConst * L * M * q ^ ε ≤ 1)
    (hN : 13 * L ^ 2 * M ≤ L * (M * K')) (hκ : 7 * decay₀ + 7 ≤ κd)
    (hLκ : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (hcL : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2) ≤ 1 / 16)
    [Fact (∀ g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    {cd : ℝ} (hcd : cd * q ^ (2 * ε) ≤ 1)
    (hdet : restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (fun Y A ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
              (connectionScale L (L ^ k) (M * K') (A, 0)))) ∈
      chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
        ((L : ℝ) * M))
    (hdetn : activityNorm
      (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
              (connectionScale L (L ^ k) (M * K') (A, 0))))) ≤
      ENNReal.ofReal (cd * q ^ (1 / 4 : ℝ)))
    (hdetr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (extendFamily _
          (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
              (connectionScale L (L ^ k) (M * K') (A, 0)))))))
    (hcor1 : ∀ (mₖ : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3) (L ^ k)
      (L * (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
      (connectionThreshold q ε 3) → ExteriorAlgebra ℂ
      (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
      activityNorm
        (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ E ≤ ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) →
      ‖mₖ‖ ≤ 4 * q ^ (3 / 4 - 8 * ε) →
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K'))
          (connectedPolymers (L * K')) (mₖ : ℂ) E) ∈
        chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
        ((L : ℝ) * M) ∧
      activityNorm
        (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
        (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
          (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K'))
            (connectedPolymers (L * K')) (mₖ : ℂ) E)) ≤
        ENNReal.ofReal (q ^ (1 / 4 - 6 * ε)) ∧
      (IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3))
          (extendFamily _ E) → starRingEnd ℂ mₖ = mₖ →
        IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
          (extendFamily _
            (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
              (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
                (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
                (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
                  (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
                (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
                (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
                (connectedPolymers (L * K')) (connectedPolymers (L * K'))
                (connectedPolymers (L * K')) (mₖ : ℂ) E))))) :
    ∀ (μ : ℝ) (E : chamberRealSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd
          ((L : ℝ) * M)),
        |μ| ≤ q ^ (3 / 4 - 8 * ε) → ‖E‖ ≤ q ^ (1 / 4 - 7 * ε) →
        ∃ F : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E.1.1) := by
  intro μ E hμ hE
  have hw0 : 0 < q ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos hq _
  have hwm : 0 < q ^ (3 / 4 - 8 * ε) := Real.rpow_pos_of_pos hq _
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hEm := (mem_chamberRealSingleActivitySpace.1 E.2).2
  have hEB := (activityNorm_le_ofReal_of_norm_le hq E hE).trans (ENNReal.ofReal_le_ofReal
    (by linarith only [hw0] : q ^ (1 / 4 - 7 * ε) ≤ 4 * q ^ (1 / 4 - 7 * ε)))
  have hcorB := hcor1 (μ : ℂ) E.1.1 hEm hEB
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hμ.trans (by linarith only [hwm]))
  have hK := restrictFamily_chamberSingleStepActivity_mem_le_window_of_parts ρ L α bE M k K' m₀
    q ε αχ p₀ hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9 h90 hN hκ hLκ hcL hcd hdet
    hdetn hdetr μ E.1.1 hEm hEB hcorB.1 hcorB.2.1 hcorB.2.2
  exact ⟨⟨⟨_, hK.1.1⟩, mk_mem_chamberRealSingleActivitySpace hK.1
    (hK.2.1 (mem_realActivitySpace.1 (mem_chamberRealSingleActivitySpace.1 E.2).1))⟩, rfl⟩

/-- REDUCTION on the clauses of the determinant term and of the correction at the data, NAMED
FIRST (premises as in
`exists_mem_chamberRealSingleActivitySpace_restrictFamily_chamberSingleStepActivity_of_parts`).
**Target (b) in the shape of `hprint`**: for real `(m, E)` in the unit ball, every member `F` of
`K_{k+1}` with the family of `Φ_k(m, E)` has `‖F‖ ≤ w_{k+1}^E (‖E‖ / (16 w_k^E) + 2 e_{k+1}^ε)`
(the norms of `K_k`, `K_{k+1}` read as activity norms, `norm_chamberRealSingleActivitySpace_eq`). -/
theorem norm_le_window_of_restrictFamily_chamberSingleStepActivity_of_parts
    (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
    [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false] {κd : ℝ}
    (hL : Odd L) (hModd : Odd M) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (hq : 0 < q) (he4 : q ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * q ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * q ^ (2 * ε) ≤ 1) (h90 : 90 * sizeConst * L * M * q ^ ε ≤ 1)
    (hN : 13 * L ^ 2 * M ≤ L * (M * K')) (hκ : 7 * decay₀ + 7 ≤ κd)
    (hLκ : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (hcL : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2) ≤ 1 / 16)
    [Fact (∀ g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    {cd : ℝ} (hcd : cd * q ^ (2 * ε) ≤ 1)
    (hdet : restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (fun Y A ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
              (connectionScale L (L ^ k) (M * K') (A, 0)))) ∈
      chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
        ((L : ℝ) * M))
    (hdetn : activityNorm
      (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
              (connectionScale L (L ^ k) (M * K') (A, 0))))) ≤
      ENNReal.ofReal (cd * q ^ (1 / 4 : ℝ)))
    (hdetr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (extendFamily _
          (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
              (connectionScale L (L ^ k) (M * K') (A, 0)))))))
    (hcor1 : ∀ (mₖ : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3) (L ^ k)
      (L * (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
      (connectionThreshold q ε 3) → ExteriorAlgebra ℂ
      (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
      activityNorm
        (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ E ≤ ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) →
      ‖mₖ‖ ≤ 4 * q ^ (3 / 4 - 8 * ε) →
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K'))
          (connectedPolymers (L * K')) (mₖ : ℂ) E) ∈
        chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
        ((L : ℝ) * M) ∧
      activityNorm
        (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
        (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
          (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K'))
            (connectedPolymers (L * K')) (mₖ : ℂ) E)) ≤
        ENNReal.ofReal (q ^ (1 / 4 - 6 * ε)) ∧
      (IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3))
          (extendFamily _ E) → starRingEnd ℂ mₖ = mₖ →
        IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
          (extendFamily _
            (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
              (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
                (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
                (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
                  (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
                (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
                (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
                (connectedPolymers (L * K')) (connectedPolymers (L * K'))
                (connectedPolymers (L * K')) (mₖ : ℂ) E))))) :
    ∀ (μ : ℝ) (E : chamberRealSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd
          ((L : ℝ) * M)),
        |μ| ≤ q ^ (3 / 4 - 8 * ε) → ‖E‖ ≤ q ^ (1 / 4 - 7 * ε) →
        ∀ F : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E.1.1) →
          ‖F‖ ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
            (‖E‖ / q ^ (1 / 4 - 7 * ε) / 16 + 2 * ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ ε) := by
  intro μ E hμ hE F hF
  have hw0 : 0 < q ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos hq _
  have hwm : 0 < q ^ (3 / 4 - 8 * ε) := Real.rpow_pos_of_pos hq _
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hEm := (mem_chamberRealSingleActivitySpace.1 E.2).2
  have hEB := (activityNorm_le_ofReal_of_norm_le hq E hE).trans (ENNReal.ofReal_le_ofReal
    (by linarith only [hw0] : q ^ (1 / 4 - 7 * ε) ≤ 4 * q ^ (1 / 4 - 7 * ε)))
  have hcorB := hcor1 (μ : ℂ) E.1.1 hEm hEB
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hμ.trans (by linarith only [hwm]))
  have hK := restrictFamily_chamberSingleStepActivity_mem_le_window_of_parts ρ L α bE M k K' m₀
    q ε αχ p₀ hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9 h90 hN hκ hLκ hcL hcd hdet
    hdetn hdetr μ E.1.1 hEm hEB hcorB.1 hcorB.2.1 hcorB.2.2
  rewrite [norm_chamberRealSingleActivitySpace_eq he' F, hF,
    norm_chamberRealSingleActivitySpace_eq hq E]
  exact hK.2.2

/-- REDUCTION on the coupling-Lipschitz bound of the correction at the data, NAMED FIRST (premise
`hcor2`: the second part of the one-rate correction). **Target (c) in the shape of `hprint`**: for
real `(m, E)`, `(m', E')` in the unit ball, every two members `F`, `F'` of `K_{k+1}` with the
families of `Φ_k(m, E)`, `Φ_k(m', E')` have
`‖F - F'‖ ≤ w_{k+1}^E (d_E / 16 + e_{k+1}^ε (d_m + d_E))`
(`activityNorm_restrictFamily_chamberSingleStepActivity_sub_le_window_of_parts`). -/
theorem norm_sub_le_window_of_restrictFamily_chamberSingleStepActivity_of_parts
    (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
    [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false] {κd : ℝ}
    (hL : Odd L) (hModd : Odd M) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (hq : 0 < q) (he4 : q ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * q ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * q ^ (2 * ε) ≤ 1) (h90 : 90 * sizeConst * L * M * q ^ ε ≤ 1)
    (hN : 13 * L ^ 2 * M ≤ L * (M * K')) (hκ : 7 * decay₀ + 7 ≤ κd)
    (hLκ : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (hcL : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2) ≤ 1 / 16)
    [Fact (∀ g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (hcor2 : ∀
      (m₁ m₂ : ℂ) (E₁ E₂ : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3) (L ^ k)
      (L * (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
      (connectionThreshold q ε 3) → ExteriorAlgebra ℂ
      (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      E₁ ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
      E₂ ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
      activityNorm
        (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ E₁ ≤ ENNReal.ofReal (q ^ (1 / 4 - 7 * ε)) →
      activityNorm
        (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ E₂ ≤ ENNReal.ofReal (q ^ (1 / 4 - 7 * ε)) →
      ‖m₁‖ ≤ q ^ (3 / 4 - 8 * ε) → ‖m₂‖ ≤ q ^ (3 / 4 - 8 * ε) →
      activityNorm
        (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
        (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
          (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K'))
            (connectedPolymers (L * K')) (m₁ : ℂ) E₁ -
          chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K'))
            (connectedPolymers (L * K')) (m₂ : ℂ) E₂)) ≤
        ENNReal.ofReal (q ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / q ^ (3 / 4 - 8 * ε) +
          (activityNorm
            (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
              κd (size (L * K')) Set.univ (E₁ - E₂)).toReal / q ^ (1 / 4 - 7 * ε)))) :
    ∀ (μ μ' : ℝ) (E E' : chamberRealSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd
          ((L : ℝ) * M)),
        |μ| ≤ q ^ (3 / 4 - 8 * ε) → |μ'| ≤ q ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ q ^ (1 / 4 - 7 * ε) → ‖E'‖ ≤ q ^ (1 / 4 - 7 * ε) →
        ∀ F : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E.1.1) →
        ∀ F' : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F'.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ' E'.1.1) →
          ‖F - F'‖ ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
            (‖E - E'‖ / q ^ (1 / 4 - 7 * ε) / 16 + ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ ε *
              (|μ - μ'| / q ^ (3 / 4 - 8 * ε) + ‖E - E'‖ / q ^ (1 / 4 - 7 * ε))) := by
  intro μ μ' E E' hμ hμ' hE hE' F hF F' hF'
  have hw0 : 0 < q ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos hq _
  have hwm : 0 < q ^ (3 / 4 - 8 * ε) := Real.rpow_pos_of_pos hq _
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hEm := (mem_chamberRealSingleActivitySpace.1 E.2).2
  have hE'm := (mem_chamberRealSingleActivitySpace.1 E'.2).2
  have hLip := hcor2 (μ : ℂ) (μ' : ℂ) E.1.1 E'.1.1 hEm hE'm
    (activityNorm_le_ofReal_of_norm_le hq E hE) (activityNorm_le_ofReal_of_norm_le hq E' hE')
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hμ)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hμ')
  have hμμ : ‖(μ : ℂ) - (μ' : ℂ)‖ = |μ - μ'| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rewrite [hμμ] at hLip
  exact norm_sub_le_window_of_activityNorm_sub_le hq he' hF hF'
    (activityNorm_restrictFamily_chamberSingleStepActivity_sub_le_window_of_parts ρ L α bE M
      k K' m₀ q ε αχ p₀ hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9 h90 hN hκ hLκ hcL μ μ'
      E.1.1 E'.1.1 hEm hE'm hLip (activityNorm_sub_ne_top hq E E'))

/-- **Label RV124-a:** the membership in the real K_{k+1} and the size and Lipschitz lines of
eq:rgfl-window-estimates for the printed one-connection map at k ≥ 1, IN AN EXISTENTIAL FRAME: one
existential rate κ_d of the printed window; an existential C^F inside the fixed charge condition, an
existential threshold on M = L^j and an existential ceiling (that the print's conditions imply them
is not shown). (a) and (b) rest on lane C9-B's determinant theorem on the carrier's cornered
convention (membership, reality and norm of 𝓛E^det). The parameter choice l.10187–10188 / l.13377,
the fixed charge condition l.12689–12691 and the volume condition are hypotheses. The first two
entries of the display, the ‖·‖^x size clause (l.13574), j = 0 (l.13587–13588) and Φ^x are not
stated. The contraction on the one-connection space is READING / OPEN (ruling 36 item 3).

USES lane C9-B's determinant theorem inside the proof (no determinant premise): the determinant part
of the size line (b) is read through the norm bound of
lane C9-B's `exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem`, which is
stated for the cornered convention of the determinant term; the membership (a) uses the same theorem
(membership and reality of the determinant term). The proof of the Lipschitz line (c) does not use
that bound (the determinant term cancels in differences): the determinant-free form of (c) is
`norm_sub_le_window_of_restrictFamily_chamberSingleStepActivity_of_parts` (L1037), while in this
statement (c) sits under the common hypotheses. WEAKER
than the print: at ONE decay rate `κ_d` (the rate of the one-rate correction
`exists_restrictFamily_chamberSingleScaledCorrection_mem_and_activityNorm_sub_le`), not at every
rate of eq:rg-contraction-polymer-parameters. The parameter choice `c_fl L^{-3/8+6ε̄} ≤ 1/16`
(l.10187–10188, l.13377) and the fixed charge condition `8 c_rb L³ C_d M³ e_k^{2ε} ≤ 1`
(l.12689–12691) are hypotheses, as printed. READING / OPEN for the contraction part: the print does
not write the contraction on the one-connection space `K_k` on which eq:rgfl-window-estimates is
stated (l.13552–13573); it cites the pair statement prop:rg-activity-contraction (l.10013–10039,
eq:rg-contraction-window l.10032–10036, cited at l.13579–13581), whose proof (l.10041–10203) is on
the pair spaces, and the restriction sentences (l.8673–8678, l.10037–10038, l.13544–13546), which
bound only restrictions of pair activities; the contraction on `K_k` is that proof read at one
connection.

**eq:rgfl-window-estimates for `Φ_k` at every level `k ≥ 1`: membership, size and Lipschitz
lines as ONE statement** (QED3.tex 31a47c5 l.13552–13573, proof l.13574–13586). With the
quantifiers, data and hypotheses of
`exists_chargeCeiling_activityNorm_restrictFamily_chamberSingleStepActivity_le_window` and the
positivity of the generator weights of `K_k` and `K_{k+1}` (their norms), for REAL data in the
unit ball (`|m| ≤ w_k^m = e_k^{3/4-8ε}`, `E ∈ K_k` with `‖E‖_k ≤ w_k^E = e_k^{1/4-7ε}`,
l.13555–13556; `e_k = q`, `e_{k+1} = L^{1/2} q`):
* (a) the restriction of `Φ_k(m, E)` to `R̃_{k+1}` is the family of a member `F` of `K_{k+1}`
  (real; thm:rgnl-current-step, "Moreover", l.12717);
* (b) every such `F` has `‖F‖_{k+1} ≤ w_{k+1}^E (‖E‖_k / (16 w_k^E) + 2 e_{k+1}^ε)`
  (l.13566–13568);
* (c) every two such `F`, `F'` (of `(m, E)`, `(m', E')`) have
  `‖F - F'‖_{k+1} ≤ w_{k+1}^E (d_E / 16 + e_{k+1}^ε (d_m + d_E))`, `d_m = |m - m'| / w_k^m`,
  `d_E = ‖E - E'‖_k / w_k^E` (l.13569–13571).
This is the premise `hprint` of lane QED-FLOW's `norm_chamberFlowStepSucc_le_of_printed` at
abstract level data (cube side `M`, torus side `K'`, charge `q`, bare mass `m₀`, character `α_χ`,
box radius `p₀`). Proof: ONE instance of the one-rate correction gives its membership, norm,
reality and eq:rgnl-coupling-Lipschitz at the rate of the spaces; (a), (b) from the three parts
(`chamberSingleStepActivity_eq_add`), the contraction on `K_k` with its window form and reality,
the determinant term with its norm and reality and `toReal_le_window_of_le_add_add`; (c) from the
cancellation of the determinant term (`chamberSingleStepActivity_sub_eq`), the window form of the
contraction on `E - E'`, eq:rgnl-coupling-Lipschitz and `toReal_le_window_sub_of_le_add`. -/
theorem exists_chargeCeiling_chamberSingleStepActivity_windowEstimates
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α → ∃ CF : ℝ,
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      ∀ {k K' : ℕ} [NeZero K'] (m₀ : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
        [Fact (0 < p₀)]
        [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
          (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
          (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
        [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false]
        [Fact (∀ g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
          0 < (activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
        [Fact (∀ g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
          0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)],
      1 ≤ k → Odd K' → 13 * L ≤ K' → (M : ℝ) * (-Real.log q) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF 0 0 M * (M : ℝ) ^ 3 *
        q ^ (2 * ε) ≤ 1 →
      0 ≤ m₀ → m₀ ≤ 1 / (L ^ k : ℕ) → p₀ ≤ q ^ (-ε / 4) →
      (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
      (∀ (μ : ℝ) (E : chamberRealSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd
          ((L : ℝ) * M)),
        |μ| ≤ q ^ (3 / 4 - 8 * ε) → ‖E‖ ≤ q ^ (1 / 4 - 7 * ε) →
        ∃ F : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E.1.1)) ∧
      (∀ (μ : ℝ) (E : chamberRealSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd
          ((L : ℝ) * M)),
        |μ| ≤ q ^ (3 / 4 - 8 * ε) → ‖E‖ ≤ q ^ (1 / 4 - 7 * ε) →
        ∀ F : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E.1.1) →
          ‖F‖ ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
            (‖E‖ / q ^ (1 / 4 - 7 * ε) / 16 + 2 * ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ ε)) ∧
      ∀ (μ μ' : ℝ) (E E' : chamberRealSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd
          ((L : ℝ) * M)),
        |μ| ≤ q ^ (3 / 4 - 8 * ε) → |μ'| ≤ q ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ q ^ (1 / 4 - 7 * ε) → ‖E'‖ ≤ q ^ (1 / 4 - 7 * ε) →
        ∀ F : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E.1.1) →
        ∀ F' : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F'.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ' E'.1.1) →
          ‖F - F'‖ ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
            (‖E - E'‖ / q ^ (1 / 4 - 7 * ε) / 16 + ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ ε *
              (|μ - μ'| / q ^ (3 / 4 - 8 * ε) + ‖E - E'‖ / q ^ (1 / 4 - 7 * ε))) := by
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  -- the existentials are eliminated with `Exists.elim` (no `cases` on the large goal)
  refine (exists_restrictFamily_chamberSingleScaledCorrection_mem_and_activityNorm_sub_le
      ![6, 6 * √2, 6 * √2, 6] ρ sum_smul_bondDirection_standard hρ standardWeights_pos
      (by rw [show (Fin.last (2 + 1) : Fin 4) = 3 from rfl]; norm_num)
      (abs_le.2 ⟨by linarith, hρ1⟩) L hL hL8 hα0 hα1 hα0 hα1 bE hbE).elim fun κd hκ ↦ ?_
  have hκd1 := hκ.1
  have hκd2 := hκ.2.1
  have HE := hκ.2.2
  have hd0 : 0 ≤ decay₀ := by
    unfold decay₀
    have := Real.log_nonneg (show (1 : ℝ) ≤ 72 by norm_num)
    positivity
  have hκ0 : decay₀ ≤ κd := by linarith
  have hκL : κd ≤ L * (κd - decay₀ - 1) := by
    have h : (L : ℝ) * (κd - 6 * decay₀ - 4) ≤ L * (κd - decay₀ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  refine ⟨κd, hκd1, hκd2, fun ε hε hεbar hα ↦ ?_⟩
  refine (exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem hρ hρ1 L hL
    hL5 hε hεbar hαh0 hαh1).elim fun γd hγ ↦ hγ.2.elim fun a' ha ↦ ?_
  refine (ha.2.2 κd hκ0 hκL).elim fun ē₀ hē ↦ ?_
  have hē₀ := hē.1
  have H2 := hē.2
  refine ⟨32 * a' * Real.exp (27 * (κd + 2)), ?_⟩
  have hT : ∀ᶠ M in Filter.map (L ^ ·) atTop, L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧ Odd M ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2) ≤ (M : ℝ) := by
    rw [Filter.eventually_map]
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt
      (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2))
      (by exact_mod_cast hL1 : (1 : ℝ) < L)
    filter_upwards [eventually_ge_atTop (j + 2)] with i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hdiv : L ^ (j + 2 + d) / L = L ^ (j + 1 + d) := by
      rw [show j + 2 + d = (j + 1 + d) + 1 by ring, pow_succ, Nat.mul_div_cancel _ (by omega)]
    refine ⟨dvd_pow_self L (by omega), by rw [hdiv]; exact hL.pow, ?_, hL.pow, ?_⟩
    · calc 4 * L < L * L := by nlinarith
        _ = L ^ 2 := (sq L).symm
        _ ≤ L ^ (j + 2 + d) := Nat.pow_le_pow_right (by omega) (by omega)
    · calc fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2) ≤ (L : ℝ) ^ j := hj.le
        _ ≤ (L : ℝ) ^ (j + 2 + d) :=
          pow_le_pow_right₀ (by exact_mod_cast hL1.le) (by omega)
        _ = ((L ^ (j + 2 + d) : ℕ) : ℝ) := by push_cast; rfl
  filter_upwards [HE, hT] with M hME hMT
  intro _
  have hLM := hMT.1
  have hMLodd := hMT.2.1
  have h4L := hMT.2.2.1
  have hModd := hMT.2.2.2.1
  have hthr := hMT.2.2.2.2
  refine (hME ε hε hεbar).elim fun ē₁ h₁ ↦ ?_
  refine (exists_chargeCeiling_contractionConditions hε (L : ℝ) (M : ℝ)).elim fun ē₂ h₂ ↦ ?_
  refine (exists_chargeCeiling_levelZeroDeterminantGain hε (M : ℝ)).elim fun ē₃ h₃ ↦ ?_
  have hē₁ := h₁.1
  have H1 := h₁.2
  have hē₂ := h₂.1
  have H3 := h₂.2
  have hē₃ := h₃.1
  have H4 := h₃.2
  refine ⟨min (min ē₁ ē₀) (min ē₂ ē₃), lt_min (lt_min hē₁ hē₀) (lt_min hē₂ hē₃),
    fun q hq hqē k K' _ m₀ αχ p₀ _ _ _ _ _ _ _ _ _ _ hk hK'o hK'L hvol hfix hm0 hm1 hp₀ hχ ↦
      ?_⟩
  have hq1 : q ≤ ē₁ := hqē.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq0 : q ≤ ē₀ := hqē.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq2 : q ≤ ē₂ := hqē.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq3 : q ≤ ē₃ := hqē.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hH3 := H3 q hq hq2
  have he4 := hH3.1
  have h160 := hH3.2.1
  have h9 := hH3.2.2.1
  have h90 := hH3.2.2.2
  have hH4 := H4 q hq hq3
  have hlog := hH4.1
  have hgain := hH4.2.2
  have hN : 13 * L ^ 2 * M ≤ L * (M * K') := by
    calc 13 * L ^ 2 * M = L * M * (13 * L) := by ring
      _ ≤ L * M * K' := Nat.mul_le_mul_left _ hK'L
      _ = L * (M * K') := by ring
  have hν : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) k
    positivity
  have hν48 : ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 * (48 * ((L ^ k * M : ℕ) : ℝ) ^ 3) =
      (M : ℝ) ^ 3 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) k
    push_cast at this ⊢
    have h' : (L : ℝ) ^ k ≠ 0 := this.ne'
    field_simp
  -- the one-rate correction and the determinant term at these data
  have hcorA := H1 q hq hq1 (k := k) (K' := K') m₀ (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (connectedPolymers (L * K')) p₀ 1
    (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
    le_rfl (by omega) hK'o hk (𝒴 := connectedPolymers (L * K')) (fun Y ↦ mem_connectedPolymers)
    hm0 hm1 (CT := reconstructionRowConstant L (1 - (L : ℝ)⁻¹)) (fun X ↦ mem_connectedPolymers)
    (by norm_num) rfl hν.le hν48 rfl (Λp := connectedPolymers (L * K'))
    (fun Y ↦ mem_connectedPolymers) (𝒳' := connectedPolymers (L * K'))
    (fun X ↦ mem_connectedPolymers) hp₀ (fun ν ↦ hχ _)
  have hdetA := (H2 (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl M K' hLM hMLodd
    h4L hthr hK'o (by omega) k m₀ hm0 hm1 q hq hq0 hlog he4 hgain hvol α hα0 αχ
    (fun I ↦ by rw [hχ I]; norm_num)
    (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
      (show L ^ k * M ≤ L * L ^ k * M by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
    (connectedPolymers (L * K')) (fun X ↦ mem_connectedPolymers))
  have hdet := hdetA.1
  have hdetn := hdetA.2.1
  have hdetr := hdetA.2.2
  simp only [reblockFamily_algebraMap] at hdet hdetn hdetr
  have hcL : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2) ≤ 1 / 16 := by
    have hc0 : 0 ≤ 61 * (sizeConst * count₀) := by
      unfold sizeConst count₀
      positivity
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hL1.le) (by linarith)) hc0).trans hLfl
  exact ⟨exists_mem_chamberRealSingleActivitySpace_restrictFamily_chamberSingleStepActivity_of_parts
      ρ L α bE M k K' m₀ q ε αχ p₀ hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9 h90 hN hκd1 hκd2
      hcL hfix hdet hdetn hdetr hcorA.1,
    norm_le_window_of_restrictFamily_chamberSingleStepActivity_of_parts ρ L α bE M k K' m₀ q ε αχ
      p₀ hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9 h90 hN hκd1 hκd2 hcL hfix hdet hdetn hdetr
      hcorA.1,
    norm_sub_le_window_of_restrictFamily_chamberSingleStepActivity_of_parts ρ L α bE M k K' m₀ q
      ε αχ p₀ hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9 h90 hN hκd1 hκd2 hcL hcorA.2⟩

end OneRate

end AbelianGauge
