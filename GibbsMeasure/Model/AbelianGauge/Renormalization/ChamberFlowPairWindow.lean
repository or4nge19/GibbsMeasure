/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepFlowStop

/-!
# The window line of the pair step at the levels `k ≥ 1`

The size line of eq:rgfl-window-estimates in the pair norm (QED3.tex 31a47c5 l.13566–13568 with
"The size bound holds also in the norm `‖·‖_{j+1}^x`", l.13574) for the pair step maps
`chamberFlowPairStep` at the levels `k = j + 1 ≥ 1`, from the "Moreover" of thm:rgnl-current-step in
pair form at every decay rate
(`exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate`) and the arithmetic of
l.13574–13584:

* `chamberRealActivitySpace.norm_eq_activityNorm`,
  `chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le`: the norm of `K_k^x` is the activity
  norm at the real generator weights;
* `toReal_le_window_of_le_contraction_add`: the arithmetic of l.13574–13584 (the linear factor
  `c_fl L^{-3/8+11ε/2} ≤ 1/16` and the two source ratios `e_{k+1}^{5ε}`, `L^{-1/8+3ε} e_{k+1}^ε`,
  each at most `e_{k+1}^ε`);
* `chamberFlowPairStepSucc_eq_castSide_of_mem`: on `Ball_k^x(4)` the pair step map is the member of
  the printed sum moved to the next level (REDUCTION on the membership);
* `exists_chargeCeiling_chamberFlowPairStep_window_of_rate`: the window line
  `‖Φ_k^x(ν, 𝓔)‖/w_{k+1}^E ≤ (‖𝓔‖/w_k^E)/16 + 2 e_{k+1}^ε` at every level `k ≥ 1` and every rate of
  the window, a theorem below one charge ceiling.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGFL eq:rgfl-window-estimates (l.13552–13588), prop:rgfl-continuation
  (l.13602–13634); §RGNL thm:rgnl-current-step (l.12695–12741); eq:rg-contraction-window
  (l.10032–10036).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

section Norm

/-- **The norm of `K_k^x` is the activity norm at the real generator weights**
(`norm_holomorphicActivitySpace` with `(h⁺)^{toNNReal} = h` for the positive weights
`h_k = (e^{-1/4}, e^{-1/4+ε})`); the pair copy of `norm_chamberRealSingleActivitySpace_eq`. -/
theorem chamberRealActivitySpace.norm_eq_activityNorm {n N M K : ℕ} [NeZero n] [NeZero N]
    [NeZero K] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {e ε α κ R₀ : ℝ}
    (he : 0 < e)
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E : chamberRealActivitySpace n N M K e ε α κ R₀) :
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

/-- **A ball of `K_k^x` in the activity norm**: `‖E‖ ≤ r` gives `‖E‖_{h_k} ≤ r` for the activity
norm at the real generator weights (`chamberRealActivitySpace.norm_eq_activityNorm`, the norm being
finite); the pair copy of `activityNorm_le_ofReal_of_norm_le`. -/
theorem chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le {n N M K : ℕ} [NeZero n]
    [NeZero N] [NeZero K] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    {e ε α κ R₀ : ℝ} (he : 0 < e)
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E : chamberRealActivitySpace n N M K e ε α κ R₀) {r : ℝ} (h : ‖E‖ ≤ r) :
    activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
      κ (size K) Set.univ E.1.1 ≤ ENNReal.ofReal r := by
  have hw : ∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _)
  have hfin := activityNorm_lt_top E.1
  simp only [hw] at hfin
  rw [← ENNReal.ofReal_toReal hfin.ne, ← chamberRealActivitySpace.norm_eq_activityNorm he E]
  exact ENNReal.ofReal_le_ofReal h

end Norm

section Window

/-- **The window line from the bound of the "Moreover"** (the arithmetic of QED3.tex 31a47c5
l.13574–13584): for `0 < q`, `L ≥ 1` with `L^{1/2} q ≤ 1`, `0 ≤ ε`, `6ε ≤ 1/4`, `c ≥ 0` with the
linear factor `c L^{-3/8+11ε/2} ≤ 1/16` (l.13578–13580), a finite `a_E` and
`a ≤ c L^{-1/4+2ε} a_E + (L^{1/2} q)^{1/4-2ε} + q^{1/4-6ε}` (the shape of
eq:rgnl-activity-step-bound, l.12719–12722, at `e_k = q`, `e_{k+1} = L^{1/2} q`):
`a ≤ w' (a_E / (16 w) + 2 (L^{1/2} q)^ε)` in `ℝ` through `toReal`, `w = q^{1/4-7ε}`,
`w' = (L^{1/2} q)^{1/4-7ε}`. The linear term: `c L^{-1/4+2ε} = c L^{-3/8+11ε/2} L^{1/8-7ε/2}` and
`w'/w = L^{1/8-7ε/2}`. The two source ratios (l.13581–13584): `(L^{1/2} q)^{1/4-2ε}/w' =
(L^{1/2} q)^{5ε} ≤ (L^{1/2} q)^ε` (base at most `1`), and `q^{1/4-6ε} ≤ (L^{1/2} q)^{1/4-6ε} =
w' (L^{1/2} q)^ε` (the print's `L^{-1/8+3ε} e_{k+1}^ε ≤ e_{k+1}^ε`, as `L^{1/2} ≥ 1`). -/
theorem toReal_le_window_of_le_contraction_add {a aE : ℝ≥0∞} {q L c ε : ℝ} (hq : 0 < q)
    (hL : 1 ≤ L) (hLq : L ^ (1 / 2 : ℝ) * q ≤ 1) (hε : 0 ≤ ε) (hε6 : 6 * ε ≤ 1 / 4)
    (hc0 : 0 ≤ c) (hc : c * L ^ (-(3 / 8 : ℝ) + 11 / 2 * ε) ≤ 1 / 16) (hE : aE ≠ ⊤)
    (ha : a ≤ ENNReal.ofReal (c * L ^ (-(1 / 4 : ℝ) + 2 * ε)) * aE +
      ENNReal.ofReal ((L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) + q ^ (1 / 4 - 6 * ε))) :
    a.toReal ≤ (L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
      (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16 + 2 * (L ^ (1 / 2 : ℝ) * q) ^ ε) := by
  have hL0 : 0 < L := by linarith
  have hLh : 0 < L ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hLq0 : 0 < L ^ (1 / 2 : ℝ) * q := mul_pos hLh hq
  have hx0 : 0 ≤ aE.toReal := ENNReal.toReal_nonneg
  have hcL : 0 ≤ c * L ^ (-(1 / 4 : ℝ) + 2 * ε) := mul_nonneg hc0 (Real.rpow_nonneg hL0.le _)
  have hs : 0 ≤ (L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) + q ^ (1 / 4 - 6 * ε) :=
    add_nonneg (Real.rpow_nonneg hLq0.le _) (Real.rpow_nonneg hq.le _)
  have ha' : a ≤ ENNReal.ofReal (c * L ^ (-(1 / 4 : ℝ) + 2 * ε) * aE.toReal +
      ((L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) + q ^ (1 / 4 - 6 * ε))) := by
    rw [ENNReal.ofReal_add (mul_nonneg hcL hx0) hs, ENNReal.ofReal_mul hcL,
      ENNReal.ofReal_toReal hE]
    exact ha
  have har : a.toReal ≤ c * L ^ (-(1 / 4 : ℝ) + 2 * ε) * aE.toReal +
      ((L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) + q ^ (1 / 4 - 6 * ε)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha'
    rwa [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hcL hx0) hs)] at h
  have hw : 0 < q ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos hq _
  have hsplitL : (L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) =
      L ^ (1 / 8 - 7 / 2 * ε) * q ^ (1 / 4 - 7 * ε) := by
    rw [Real.mul_rpow hLh.le hq.le, ← Real.rpow_mul hL0.le]
    congr 2
    ring
  have hsplitc : L ^ (-(1 / 4 : ℝ) + 2 * ε) =
      L ^ (-(3 / 8 : ℝ) + 11 / 2 * ε) * L ^ (1 / 8 - 7 / 2 * ε) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hqq : q ^ (1 / 4 - 7 * ε) * (q ^ (1 / 4 - 7 * ε))⁻¹ = 1 := mul_inv_cancel₀ hw.ne'
  have hlin : c * L ^ (-(1 / 4 : ℝ) + 2 * ε) * aE.toReal ≤
      (L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) * (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16) := by
    rw [hsplitL, hsplitc]
    have hB : 0 ≤ L ^ (1 / 8 - 7 / 2 * ε) * aE.toReal :=
      mul_nonneg (Real.rpow_nonneg hL0.le _) hx0
    calc c * (L ^ (-(3 / 8 : ℝ) + 11 / 2 * ε) * L ^ (1 / 8 - 7 / 2 * ε)) * aE.toReal
        = c * L ^ (-(3 / 8 : ℝ) + 11 / 2 * ε) * (L ^ (1 / 8 - 7 / 2 * ε) * aE.toReal) := by ring
      _ ≤ 1 / 16 * (L ^ (1 / 8 - 7 / 2 * ε) * aE.toReal) := mul_le_mul_of_nonneg_right hc hB
      _ = 1 / 16 * (L ^ (1 / 8 - 7 / 2 * ε) * aE.toReal) *
            (q ^ (1 / 4 - 7 * ε) * (q ^ (1 / 4 - 7 * ε))⁻¹) := by rw [hqq, mul_one]
      _ = L ^ (1 / 8 - 7 / 2 * ε) * q ^ (1 / 4 - 7 * ε) *
            (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16) := by ring
  have h5 : (L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) ≤
      (L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) * (L ^ (1 / 2 : ℝ) * q) ^ ε := by
    rw [← Real.rpow_add hLq0]
    exact Real.rpow_le_rpow_of_exponent_ge hLq0 hLq (by linarith)
  have h6 : q ^ (1 / 4 - 6 * ε) ≤
      (L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) * (L ^ (1 / 2 : ℝ) * q) ^ ε := by
    rw [← Real.rpow_add hLq0, show 1 / 4 - 7 * ε + ε = 1 / 4 - 6 * ε by ring]
    exact Real.rpow_le_rpow hq.le
      (le_mul_of_one_le_left hq.le (Real.one_le_rpow hL (by norm_num))) (by linarith)
  have hR : (L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
      (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16 + 2 * (L ^ (1 / 2 : ℝ) * q) ^ ε) =
      (L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) * (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16) +
        2 * ((L ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) * (L ^ (1 / 2 : ℝ) * q) ^ ε) := by ring
  rw [hR]
  linarith [har, hlin, h5, h6]

end Window

section Ball

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

omit [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] in
open Classical in
/-- **On `Ball_k^x(4)` the pair step map at a level `k = j + 1 ≥ 1` is the member of the printed
sum** (REDUCTION on the membership `hF`, named first; QED3.tex 31a47c5 eq:rgfl-slot-recursion
l.13536–13540, the step maps l.13552–13554, the existence condition l.13548–13549). PREMISE `hF`:
`F` is a member of `K_{k+1}^x` at the step's output torus `(L·L^k, M K'_k, K'_k, L^{1/2} e_k)` whose
family is the printed sum `𝓛(R𝓔)^nat + 𝓛δE_k^det + E_k^*(μ, 𝓔)` restricted to
`R̃_{k+1} × 𝔛_{k+1}` — the "Moreover" of thm:rgnl-current-step in pair form (l.12717), a theorem
below the charge ceiling
(`exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate`).
Under the non-degenerate level data `h`, `|μ| ≤ 4 e_k^{3/4-8ε}` and `‖𝓔‖ ≤ 4 e_k^{1/4-7ε}`, the
truncated map `chamberFlowPairStepSucc` is `F` moved to level `k + 1` (`castSide`): the truncation
is not entered. The pair copy of `chamberFlowStepSucc_eq_castSide_of_mem`. -/
theorem chamberFlowPairStepSucc_eq_castSide_of_mem
    (j : ℕ) (μ : ℝ) (E : chamberFlowPairSpace L m T K vK ε α κ (j + 1))
    (h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
      m + 2 ≤ T + (K - (j + 1 + 1))) :
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
        ∀ F : chamberRealActivitySpace (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
          F.1.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 3 * ε)))
            (fun Y ζ ↦
              chamberContraction (rfl : L ^ m * chamberFlowSide L m T K (j + 1) =
                  L ^ m * chamberFlowSide L m T K (j + 1))
                (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (extendFamily _ E.1.1) Y ζ +
              reblockFamily (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K (j + 1))))
                (chamberLegScaling
                  (show L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) =
                    L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
                  (show L ^ (j + 1) * L ^ m ≤ L * L ^ (j + 1) * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1)))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ
                    (ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                      (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K (j + 1)) (j + 1) (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))) X ζ)) Y ζ +
              chamberScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
                (chamberFlowSide L m T K (j + 1)) (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
                (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
                    Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
                  (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
                  (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
                (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
                (coarseTransportMap (ZMod.torusCast _) L (j + 1)
                  (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (μ : ℂ) E.1.1 Y ζ) →
      |μ| ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
      ‖E‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
      chamberFlowPairStepSucc ρ L m T K vK ε α κ bE mbar p0 j μ E =
      chamberRealActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F := by
  intro F hF hμ hE
  unfold chamberFlowPairStepSucc
  refine (dite_eq_left h).trans ?_
  exact dite_and_exists_choose_eq _ 0 ⟨hμ, hE⟩ hF
    (fun F' hF' ↦ Subtype.ext (Subtype.ext (hF'.trans hF.symm)))

end Ball

section EveryRate

open Classical in
/-- Label RV133-x. THE SIZE LINE OF THE WINDOW IN THE PAIR NORM, LEVELS k ≥ 1, EVERY RATE. QED3.tex
31a47c5 l.13566–13568 in ‖·‖^x (l.13574): ‖Φ_k^x(ν, 𝓔)‖/w_{k+1}^E ≤ (‖𝓔‖/w_k^E)/16 + 2e_{k+1}^ε on
the unit ball, for chamberFlowPairStep. At degenerate level data the map is 0 and the line holds
trivially; that the map is the printed member at non-degenerate data is label RV133-v. NOT STATED:
the Lipschitz line in the pair norm (the print states only the size line there). Frame and
hypotheses as label RV133-v, with c_fl L^{−3/8+6/200} ≤ 1/16 (l.13377) a named hypothesis.

WEAKER than the print, said first: the existential frame (for each rate `κ_d` and each `ε`, an
existential threshold on the exponent `m` of the cube side `L^m`, and for each `p₀` one existential
charge ceiling `ē`, asked of the charge `e_k` of the level; that the print's ceiling implies it is
not shown); the parameter choice `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377), the volume condition at
the level and `m̄ > 0` are hypotheses; only the size line is stated (the print states only the size
line in the pair norm, l.13574); the level-`k` step uses lane C9-B's determinant theorem inside the
proof (through the "Moreover" in pair form), on the carrier's cornered convention of
`chamberDeterminantTerm`. The rate is NOT a weakening: every rate of the window.

ORDER OF THE BINDERS: the rate `κ_d` first (every rate of the window, exactly
`7 κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6 κ₀ - 4) - 1`), then `ε`, then the threshold on `m` (eventually), then
`p₀`, then the ceiling `ē` (after the rate, `ε`, `m` and `p₀`), then the data `T, K, v_K, m̄`, the
level `j`, then the incoming point `(ν, 𝓔)`. `C^F = 32 a' e^{27(κ_d+2)}`, `C_P^{ph} = γ_w = 0` and
FBM1's constants are chosen inside the proof (after the rate), the fixed charge condition
(l.12689–12691) and the box radius `v̂^{p₀} ≤ e^{-ε/4}` are conditions on the ceiling.

**The window line of the pair step at every level `k = j + 1 ≥ 1`, at EVERY decay rate** (QED3.tex
31a47c5 eq:rgfl-window-estimates l.13566–13568 in the pair norm, l.13574, with the arithmetic of
l.13574–13584): for every rate `κ_d` of the window (l.10016–10019), every `0 < ε ≤ 1/200` with
`1 - ε < α`, every large `m` and every `p₀` there is a charge ceiling `ē > 0` such that, for all
`T, K, v_K, m̄ > 0` and every level `k = j + 1` with `e_k = exp(-v̂_{K-k}) ≤ ē` and the volume
condition `M (-log e_k)² ≤ L M K'_k`, every real `|ν| ≤ w_k^m = e_k^{3/4-8ε}` and every
`𝓔 ∈ K_k^x` with `‖𝓔‖ ≤ w_k^E = e_k^{1/4-7ε}` satisfy
`‖Φ_k^x(ν, 𝓔)‖ / w_{k+1}^E ≤ (‖𝓔‖ / w_k^E) / 16 + 2 e_{k+1}^ε` — the premise of
`norm_chamberFlowPairActivity_le_of_window` at the level `k`. Proof: at degenerate level data the
map is `0`; otherwise the "Moreover" in pair form at `κ_d` gives the member `F` of the printed sum
with `‖F‖ ≤ c_fl L^{-1/4+2ε} ‖𝓔‖ + (L^{1/2} e_k)^{1/4-2ε} + e_k^{1/4-6ε}`; the ball identity
`chamberFlowPairStepSucc_eq_castSide_of_mem`, `castSide` an isometry, `e_{k+1} = L^{1/2} e_k`
(l.13340) and `toReal_le_window_of_le_contraction_add` (with `c_fl L^{-3/8+11ε/2} ≤
c_fl L^{-3/8+6/200}` for `ε ≤ 1/200`, and `e_{k+1} ≤ 1` from the ceiling).

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_chamberFlowPairStep_window_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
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
      ∀ (T K : ℕ) (vK mbar : ℝ) (j : ℕ), 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK (K - (j + 1))))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) →
      ∀ (ν : ℝ) (𝓔 : chamberFlowPairSpace L m T K vK ε α κd (j + 1)),
      |ν| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
      ‖𝓔‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
      ‖chamberFlowPairStep ρ L m T K vK ε α κd bE mbar p0 (j + 1) ν 𝓔‖ /
          Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) ^ (1 / 4 - 7 * ε) ≤
        ‖𝓔‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) / 16 +
          2 * Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) ^ ε := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hL0' : (0 : ℝ) < L := by linarith
  have hc0 : 0 ≤ 61 * (sizeConst * count₀) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num [sizeConst]) (by unfold count₀; positivity))
  intro κd hκd1 hκd2 ε hε hεbar hα
  have hc : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 / 2 * ε) ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)) hc0).trans
      hLfl
  obtain ⟨γd, -, a', -, -, H⟩ :=
    exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate hρ hρ1 L hL hL8
      hL2400 hα0 hα1 (αh := 1 / 2) (by norm_num) (by norm_num) bE hbE κd hκd1 hκd2 ε hε hεbar hα
  refine (Filter.eventually_map.1 H).mono fun m hm p0 ↦ ?_
  obtain ⟨ē₁, hē₁, H₁⟩ := @hm ⟨pow_ne_zero m (NeZero.ne L)⟩
  obtain ⟨ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_fixedChargeCondition (32 * a' * Real.exp (27 * (κd + 2))) hε L (L ^ m)
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_chargeCeiling_rpow_le_exp_neg_rpow p0 hε
  have hē₄ : 0 < (L : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL0' _
  refine ⟨min (min ē₁ ē₂) (min ē₃ ((L : ℝ) ^ (-(1 / 2 : ℝ)))),
    lt_min (lt_min hē₁ hē₂) (lt_min hē₃ hē₄), fun T K vK mbar j hmbar hq hvol ν 𝓔 hν h𝓔 ↦ ?_⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hw0' : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) ^ (1 / 4 - 7 * ε) :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  by_cases h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
      m + 2 ≤ T + (K - (j + 1 + 1))
  swap
  · have h0 : chamberFlowPairStep ρ L m T K vK ε α κd bE mbar p0 (j + 1) ν 𝓔 = 0 := by
      change chamberFlowPairStepSucc ρ L m T K vK ε α κd bE mbar p0 j ν 𝓔 = 0
      unfold chamberFlowPairStepSucc
      exact dite_eq_right_of_eq_false (eq_false h)
    rw [h0, norm_zero, zero_div]
    positivity
  have hq₁ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₁ :=
    hq.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq₂ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₂ :=
    hq.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq₃ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₃ :=
    hq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq₄ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
    hq.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h13 : 13 * L ≤ chamberFlowSide L m T K (j + 1) :=
    thirteen_mul_le_chamberFlowSide hL13 h.2.2.1 h.2.2.2
  have hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
      (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
    ⟨legWeight_pos hw hw₁ hw₂⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact one_pos
      · exact legWeight_pos hw hw₁ hw₂ b⟩
  have hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) :=
    mul_pos (Real.rpow_pos_of_pos hL0' _) he
  have hν4 : |ν| ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) :=
    hν.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  have h𝓔4 : ‖𝓔‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) :=
    h𝓔.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  have hEB := chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le he 𝓔
    ((chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd j 𝓔).symm.trans_le h𝓔4)
  obtain ⟨F, hFmem, hFeq, hFn⟩ := H₁ (Real.exp (-depthLogCharge L vK (K - (j + 1)))) he hq₁
    (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl (H₂ _ he hq₂) (k := j + 1)
    (K' := chamberFlowSide L m T K (j + 1)) (depthMass L mbar K)
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    (depthLogCharge L vK (K - (j + 1)) ^ p0) (by omega) hL.pow h13 hvol
    (depthMass_pos hL1 hmbar K).le (depthMass_le_one_div_pow_of_succ_le hL1 hmbar (by omega))
    (H₃ _ hq₃) (fun _ ↦ exp_I_mul_ofReal_mul_ofReal_pi_div he.ne') ν 𝓔.1.1 𝓔.2.2
    (mem_realActivitySpace.1 𝓔.2.1) hEB hν4
  have hball := chamberFlowPairStepSucc_eq_castSide_of_mem ρ L m T K vK ε α κd bE mbar p0 j ν 𝓔
    h ⟨F, hFmem⟩ hFeq hν4 h𝓔4
  have hn : ‖chamberFlowPairStep ρ L m T K vK ε α κd bE mbar p0 (j + 1) ν 𝓔‖ =
      (activityNorm (fun g : ActivityLeg (L * L ^ (j + 1) * (L ^ m *
          chamberFlowSide L m T K (j + 1))) (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1) κd (size (chamberFlowSide L m T K (j + 1))) Set.univ
        F.1).toReal :=
    ((congrArg norm hball).trans (chamberRealActivitySpace.norm_castSide _ _ _ _ _)).trans
      (chamberRealActivitySpace.norm_eq_activityNorm he' ⟨F, hFmem⟩)
  have hEn : ‖𝓔‖ = (activityNorm (fun g ↦ activityLegWeight
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1) κd
      (size (L * chamberFlowSide L m T K (j + 1))) Set.univ 𝓔.1.1).toReal :=
    (chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd j 𝓔).trans
      (chamberRealActivitySpace.norm_eq_activityNorm he _)
  have hLq : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ 1 := by
    calc (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))
        ≤ (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hq₄ (Real.rpow_nonneg hL0'.le _)
      _ = 1 := by rw [← Real.rpow_add hL0', add_neg_cancel, Real.rpow_zero]
  have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
  have hrun : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) =
      Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) := by
    rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
      Real.sqrt_eq_rpow, mul_comm]
  have hwin := toReal_le_window_of_le_contraction_add he hL1' hLq hε.le (by linarith) hc0 hc
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEB) hFn
  rw [div_le_iff₀ hw0', hn, hEn, ← hrun]
  exact hwin.trans_eq (mul_comm _ _)

end EveryRate

end AbelianGauge
