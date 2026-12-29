/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerStepOnto
public import GibbsMeasure.Model.LatticeGauge.BlockSumStep
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantTower
public import GibbsMeasure.Mathlib.Topology.Algebra.Star.SelfAdjoint
public import GibbsMeasure.Mathlib.Analysis.Normed.Ring.Units
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exp
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.SelfAdjointComplexify

/-!
# The one-step face right inverse at a curved background

At a background `W` whose plaquettes are within `a₀` of `1`, the face field in the local frames
`F = frameFaceField L W` is an approximate right inverse of the linearised one-step average
`q = q(W)` (`norm_stepAverageDeriv_frameFaceField_sub_le`, `‖q F B - B‖ ≤ θ ‖B‖`,
`θ = stepOntoConst · a₀`). Research source: RS18 round 5, §19.1
(`codex/research/rs18/solution-r5.md`), (R5.17)–(R5.18).

* `frameFaceFieldCLM L W`: `F` as a continuous linear map, of norm at most `1`.
* **`q F` is diagonal in the coarse link (R5.17)**: on a coarse torus of side `N ≥ 3`, a face link
  with its two ends in the two blocks of `c` is a face link of `c`
  (`eq_of_torusBlockIndex_mem_of_face`), and `q` on `c` reads only the links with both ends in
  those blocks (`stepAverageDeriv_apply_eq_zero`); so `(q F B)(c) = D_c (B c)`
  (`stepAverageDeriv_frameFaceField_apply`), `D_c = stepFaceBlock L N W c`, with
  `‖D_c - 1‖ ≤ θ` (`norm_stepFaceBlock_sub_one_le`), from the plaquettes of the box of the frame
  of `c` alone (`norm_stepFaceBlock_sub_one_le_of_near`).
* **The face right inverse (R5.18)** `r_W = F D⁻¹` (`stepFaceInverse`): for `θ < 1` every `D_c` is
  invertible with `‖D_c⁻¹‖ ≤ (1 - θ)⁻¹` (Neumann series,
  `isUnit_and_norm_ringInverse_stepFaceBlock_le`),
  `q r_W = 1` (`stepAverageDeriv_stepFaceInverse`), `‖r_W B‖ ≤ (1 - θ)⁻¹ ‖B‖`
  (`norm_stepFaceInverse_le`), and `r_W B` vanishes off the face links
  (`stepFaceInverse_apply_of_not_face`). Witness of the hypotheses: the flat background
  (`stepAverageDeriv_stepFaceInverse_one`).
* **The complexified blocks** (RS18 §19.3): `‖(D_c)_ℂ - 1‖ ≤ 2 θ` and, for `2 θ < 1`,
  `‖(D_c)_ℂ⁻¹‖ ≤ (1 - 2 θ)⁻¹` (`isUnit_and_norm_ringInverse_selfAdjointComplexify_stepFaceBlock_le`,
  from `‖T_ℂ‖ ≤ 2 ‖T‖`, `ContinuousLinearMap.norm_selfAdjointComplexify_le`), from the box of the
  frame of `c` alone. The identification of `(D_c)_ℂ` with the block of the complex derivative of
  the holomorphic average is not here.
* **The one-step bound** `‖q(W) Y‖ ≤ (C_Q + θ) ‖Y‖`, `C_Q = 4 (d + 1) L`
  (`norm_stepAverageDeriv_apply_le`; before (R5.22)), row by row from the box of the frame of the
  row (`norm_stepAverageDeriv_apply_apply_le_of_near`).
* **The face right inverse along the tower (R5.19)–(R5.20)** `J_i = r_{K-1} ∘ ⋯ ∘ r_i`
  (`towerFaceInverse`), `r_ℓ` at the averaged field `Ū^{ℓ+1}(U)` (`levelFieldN`): for curvature
  bounds `a_ℓ` at every level, `‖J_i B‖ ≤ ∏_{i ≤ ℓ < K} (1 - θ_ℓ)⁻¹ ‖B‖`
  (`norm_towerFaceInverse_apply_le`; row by row, `norm_towerFaceInverse_apply_le_of_rows`), and
  `‖J_i‖ ≤ e^{2σ}` for `θ_ℓ ≤ 1 / 2`, `∑ θ_ℓ ≤ σ` (`norm_towerFaceInverse_le_exp`,
  `Real.prod_inv_one_sub_le_exp_two_mul`). `J_i B` vanishes off the links crossing a face of level
  `i` and reads `B` on the link of level `i` only (`towerFaceInverse_apply_eq_zero`).

* **The tower on a read cone** (A1c): for sets `S ℓ` of links closed under reading
  (`blockAverageReadLinks`) with the loops of `S ℓ` near `1`, the averaged fields and the
  coordinates are analytic on `S` (`analyticAt_coe_levelFieldN_apply_of_cone`), so the rows of
  `Q_i(U)` on `S i` are derivatives (`towerAverageDeriv` is the pi of the rows), and they satisfy
  the chain rule `Q_i(U)(c) = (q(Ū^{i+1}) ∘ Q_{i+1}(U))(c)`
  (`exists_towerAverageDeriv_apply_eq_of_cone`); nothing is assumed off the cone. Every link along
  `c.dir` from the block of `c` is read on `c` (`mk_mem_blockAverageReadLinks_torusBlockIndex`), so
  `J_i` keeps data in the cone, and `q(W)` on `c` reads only those links
  (`stepAverageDeriv_apply_eq_zero_of_readLinks`): `(Q_i(U) J_i B)(c) = B c` on the rows of the cone
  for `B` supported in it (`towerAverageDeriv_towerFaceInverse_of_rows`), with
  `‖J_i B‖ ≤ ∏ (1 - θ_ℓ)⁻¹ ‖B‖` from the boxes of the rows
  (`towerAverageDeriv_towerFaceInverse_and_norm_le_of_near`; with the row chain rule proved,
  `exists_towerAverageDeriv_towerFaceInverse_of_cone`). `Q_i(U)` on a row `c` of the cone reads
  only the links in the blocks of the end points of `c` (`towerAverageDeriv_apply_eq_zero_of_cone`).
  Witness: the flat background with every link in the cone
  (`towerAverageDeriv_comp_towerFaceInverse_one`).

**Not here.** The mixed inverse `R_U = J (I - E_U)` on the retained bonds and its bounds,
(R5.21)–(R5.23), on the read cone of the retained bonds (`LargeField/CurvedMixedRightInverse`).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [Nonempty ι] {L N : ℕ}
  [NeZero L] [NeZero N]

/-! ### The face field as a continuous linear map -/

section Linear

omit [NeZero L] [NeZero N] in
theorem frameFaceField_add (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B B' : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    frameFaceField L W (B + B') = frameFaceField L W B + frameFaceField L W B' := by
  funext l
  simp only [frameFaceField, Pi.add_apply]
  split_ifs <;> simp [map_add]

omit [NeZero L] [NeZero N] in
theorem frameFaceField_smul (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (r : ℝ)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    frameFaceField L W (r • B) = r • frameFaceField L W B := by
  funext l
  simp only [frameFaceField, Pi.smul_apply]
  split_ifs <;> simp [map_smul]

omit [NeZero L] [NeZero N] in
theorem frameFaceField_sub (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B B' : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    frameFaceField L W (B - B') = frameFaceField L W B - frameFaceField L W B' := by
  funext l
  simp only [frameFaceField, Pi.sub_apply]
  split_ifs <;> simp [map_sub]

omit [NeZero L] [NeZero N] in
theorem frameFaceFieldC_add (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B B' : LatticeLink (ι → ZMod N) ι → A) :
    frameFaceFieldC L W (B + B') = frameFaceFieldC L W B + frameFaceFieldC L W B' := by
  funext l
  simp only [frameFaceFieldC, Pi.add_apply]
  split_ifs <;> simp [map_add]

omit [NeZero L] [NeZero N] in
/-- The complex face field is `ℂ`-linear. -/
theorem frameFaceFieldC_smul (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ℂ)
    (B : LatticeLink (ι → ZMod N) ι → A) :
    frameFaceFieldC L W (z • B) = z • frameFaceFieldC L W B := by
  funext l
  simp only [frameFaceFieldC, Pi.smul_apply]
  split_ifs <;> simp [unitaryConj_smul_complex]

variable (L) in
/-- **The face field in the local frames as a continuous linear map**, of norm at most `1`
(`norm_coe_frameFaceField_le`). -/
noncomputable def frameFaceFieldCLM (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) :
    (LatticeLink (ι → ZMod N) ι → selfAdjoint A) →L[ℝ]
      (LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) :=
  LinearMap.mkContinuous
    { toFun := frameFaceField L W
      map_add' := frameFaceField_add W
      map_smul' := frameFaceField_smul W } 1 fun B ↦ by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun l ↦ norm_coe_frameFaceField_le W B l

@[simp]
theorem frameFaceFieldCLM_apply (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    frameFaceFieldCLM L W B = frameFaceField L W B :=
  rfl

end Linear

/-! ### The face field is diagonal for the linearised average (R5.17) -/

section Diagonal

/-- **`q F` is diagonal in the coarse link** (RS18 (R5.17)): on a coarse torus of side `N ≥ 3`, at
every background, `q(W) (F B)` on `c` depends only on `B c`. -/
theorem stepAverageDeriv_frameFaceField_apply_congr (hN3 : 3 ≤ N)
    {W : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
    {B B' : LatticeLink (ι → ZMod N) ι → selfAdjoint A} {c : LatticeLink (ι → ZMod N) ι}
    (h : B c = B' c) :
    stepAverageDeriv L N W (frameFaceField L W B) c =
      stepAverageDeriv L N W (frameFaceField L W B') c := by
  have h0 : stepAverageDeriv L N W (frameFaceField L W (B - B')) c = 0 := by
    refine stepAverageDeriv_apply_eq_zero fun l h1 h2 ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rw [frameFaceField]
    split_ifs with hface
    · rw [eq_of_torusBlockIndex_mem_of_face hN3 h1 h2 hface, Pi.sub_apply, h, sub_self, map_zero]
    · rfl
  rw [frameFaceField_sub, map_sub, Pi.sub_apply, sub_eq_zero] at h0
  exact h0

variable (L N) in
/-- **The diagonal block `D_c` of `q F`** (RS18 (R5.17)): `v ↦ q(W) (F (δ_c v)) (c)`. -/
noncomputable def stepFaceBlock (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (c : LatticeLink (ι → ZMod N) ι) : selfAdjoint A →L[ℝ] selfAdjoint A :=
  (ContinuousLinearMap.proj c).comp ((stepAverageDeriv L N W).comp ((frameFaceFieldCLM L W).comp
    (ContinuousLinearMap.single ℝ (fun _ : LatticeLink (ι → ZMod N) ι ↦ selfAdjoint A) c)))

theorem stepFaceBlock_apply (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (c : LatticeLink (ι → ZMod N) ι) (v : selfAdjoint A) :
    stepFaceBlock L N W c v = stepAverageDeriv L N W (frameFaceField L W (Pi.single c v)) c :=
  rfl

/-- **`q F` acts on `c` by its diagonal block** (RS18 (R5.17)): `(q(W) (F B))(c) = D_c (B c)`, at
every background. -/
theorem stepAverageDeriv_frameFaceField_apply (hN3 : 3 ≤ N)
    {W : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod N) ι) :
    stepAverageDeriv L N W (frameFaceField L W B) c = stepFaceBlock L N W c (B c) := by
  rw [stepFaceBlock_apply]
  exact stepAverageDeriv_frameFaceField_apply_congr hN3 (by simp)

/-- **The diagonal blocks from the plaquettes of the box of their frame** (RS18 (R5.17) localised
to the face-frame readers, §19.3): on a coarse torus of side `N ≥ 3` with `2 R < L N`, at every
background, every coarse link `c` whose plaquettes within `R` of the centre of its block in every
direction are within `a₀ < stepCompareRadius` of `1` has `‖D_c - 1‖ ≤ θ = stepOntoConst · a₀`
(`norm_stepAverageDeriv_frameFaceField_apply_sub_le` on `δ_c v`). Nothing is assumed on `W`
outside the box of the frame of `c`. -/
theorem norm_stepFaceBlock_sub_one_le_of_near (hN : 2 * stepFrameRadius ι L < L * N)
    (hN3 : 3 ≤ N) (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (c : LatticeLink (ι → ZMod N) ι) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L N c.site ν).valMinAbs| ≤ stepFrameRadius ι L) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀) :
    ‖stepFaceBlock L N W c - 1‖ ≤ stepOntoConst ι A L * a₀ := by
  have hC := stepOntoConst_nonneg (ι := ι) (A := A) L
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h := norm_stepAverageDeriv_frameFaceField_apply_sub_le hN hN3 W c ha₀ ha₀ρ hW
    (Pi.single c v)
  rw [Pi.norm_single, Pi.single_eq_same] at h
  rw [show (stepFaceBlock L N W c - 1) v = stepFaceBlock L N W c v - v from rfl,
    stepFaceBlock_apply]
  exact h

/-- **The diagonal blocks are within `θ = C a₀` of `1`** (RS18 (R5.17)), at a background whose
plaquettes are within `a₀ < stepCompareRadius` of `1`, on a coarse torus of side `N ≥ 3` with
`2 R < L N` (`norm_stepFaceBlock_sub_one_le_of_near`). -/
theorem norm_stepFaceBlock_sub_one_le (hN : 2 * stepFrameRadius ι L < L * N) (hN3 : 3 ≤ N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (c : LatticeLink (ι → ZMod N) ι) :
    ‖stepFaceBlock L N W c - 1‖ ≤ stepOntoConst ι A L * a₀ :=
  norm_stepFaceBlock_sub_one_le_of_near hN hN3 W c ha₀ ha₀ρ fun p _ ↦ hW p

/-- **One row of the one-step linearised average is bounded by `C_Q + θ`, from the plaquettes of
the box of its frame** (RS18 §19.2, before (R5.22), localised as §19.3): on a coarse torus with
`2 R < L N`, `R = stepFrameRadius`, every coarse link `c` whose plaquettes within `R` of the
centre of its block in every direction are within `a₀ < stepCompareRadius` of `1` has
`‖q(W) Y (c)‖ ≤ (4 (d + 1) L + C a₀) ‖Y‖`: the row of `c` is differentiable there
(`analyticAt_stepCoord_apply_of_loop`), in the frame of `c` it is within `C a₀` of the flat
average (`norm_stepAverageDeriv_sub_linearAverageC_le_of_loop`), which is bounded by
`C_Q = 4 (d + 1) L` (`norm_linearAverageC_le`), and the frame is unitary. Nothing is assumed on
`W` outside the box of the frame of `c`. -/
theorem norm_stepAverageDeriv_apply_apply_le_of_near (hN : 2 * stepFrameRadius ι L < L * N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (c : LatticeLink (ι → ZMod N) ι)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L N c.site ν).valMinAbs| ≤ stepFrameRadius ι L) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) :
    ‖stepAverageDeriv L N W Y c‖ ≤
      (4 * (Fintype.card ι + 1) * L + stepOntoConst ι A L * a₀) * ‖Y‖ := by
  have hC := stepOntoConst_nonneg (ι := ι) (A := A) L
  set y := torusBlockCenter L N c.site with hydef
  set u := torusFrame W y (stepFrameRadius ι L) with hudef
  have hRm : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℤ) ≤ stepFrameRadius ι L := by
    simp only [stepFrameRadius]
    push_cast
    nlinarith
  have hmar : ∀ κ, frameBoxLow y (stepFrameRadius ι L) κ + (2 * (Fintype.card ι + 1) * L : ℕ) ≤
      ((fun κ ↦ (y κ).valMinAbs) + 0) κ ∧ ((fun κ ↦ (y κ).valMinAbs) + 0) κ +
        (2 * (Fintype.card ι + 1) * L : ℕ) ≤ frameBoxHigh y (stepFrameRadius ι L) κ := fun κ ↦ by
    simp only [frameBoxLow, frameBoxHigh, Pi.add_apply, Pi.zero_apply, add_zero]
    constructor <;> omega
  have hcy : y = ZMod.torusCast (L * N) ((fun κ ↦ (y κ).valMinAbs) + 0) := by
    rw [add_zero, ZMod.torusCast_valMinAbs]
  obtain ⟨hpre, hstr⟩ :=
    torusFrame_blockWord_bounds (L := L) W y (stepFrameRadius ι L) hN ha₀ hW hmar c.dir
  rw [← hcy] at hpre hstr
  have hloopW := fun t (ht : t ∈ loopIndex L) ↦
    norm_pathHolonomy_blockLoopWord_sub_one_le_sq_of_near hN W c ha₀ hW ht
  have hloopu : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) y
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀ := fun t ht ↦ by
    rw [norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one u W y c.dir ht]
    exact hloopW t ht
  have hSW := analyticAt_stepCoord_apply_of_loop W c ha₀ ha₀ρ hloopW
  have hSu := analyticAt_stepCoord_apply_of_loop _ c ha₀ ha₀ρ hloopu
  have hY : ∀ l, ‖(Y l : A)‖ ≤ ‖Y‖ := fun l ↦ norm_le_pi_norm Y l
  have hq := norm_stepAverageDeriv_sub_linearAverageC_le_of_loop _ c ha₀ ha₀ρ hloopu hpre hstr
    (frameConjInv (fun x ↦ (u x)⁻¹) Y) (norm_coe_frameConjInv_inv_le u Y hY)
  rw [coe_stepAverageDeriv_frame W u c hSW.differentiableAt hSu.differentiableAt, ← hydef] at hq
  have hlin := norm_linearAverageC_le (fun l ↦ (frameConjInv (fun x ↦ (u x)⁻¹) Y l : A)) c
    (norm_nonneg Y) fun l _ ↦ norm_coe_frameConjInv_inv_le u Y hY l
  have hθ : stepCompareConst ι A L * (a₀ + (2 * (Fintype.card ι + 1) * L : ℕ) *
      (((2 * frameDepth (ι := ι) (stepFrameRadius ι L) + 1 : ℕ) : ℝ) ^ 2 * a₀)) * ‖Y‖ =
        stepOntoConst ι A L * a₀ * ‖Y‖ := by
    rw [stepOntoConst, stepFrameConst]
    ring
  have htri := norm_sub_norm_le (unitaryConj (u y) (stepAverageDeriv L N W Y c : A))
    (linearAverageC L N (fun l ↦ (frameConjInv (fun x ↦ (u x)⁻¹) Y l : A)) c)
  rw [norm_unitaryConj_apply] at htri
  change ‖(stepAverageDeriv L N W Y c : A)‖ ≤ _
  nlinarith [norm_nonneg Y]

/-- **The one-step linearised average is bounded by `C_Q + θ`** (RS18 §19.2, before (R5.22)): at a
background `W` whose plaquettes are within `a₀ < stepCompareRadius` of `1`, on a coarse torus with
`2 R < L N`, `‖q(W) Y‖ ≤ (4 (d + 1) L + C a₀) ‖Y‖`, row by row
(`norm_stepAverageDeriv_apply_apply_le_of_near`). -/
theorem norm_stepAverageDeriv_apply_le (hN : 2 * stepFrameRadius ι L < L * N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) :
    ‖stepAverageDeriv L N W Y‖ ≤
      (4 * (Fintype.card ι + 1) * L + stepOntoConst ι A L * a₀) * ‖Y‖ := by
  have hC := stepOntoConst_nonneg (ι := ι) (A := A) L
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦
    norm_stepAverageDeriv_apply_apply_le_of_near hN W c ha₀ ha₀ρ (fun p _ ↦ hW p) Y

end Diagonal

/-! ### The face right inverse (R5.18) -/

section Inverse

/-- **The diagonal blocks are invertible, with `‖D_c⁻¹‖ ≤ (1 - θ)⁻¹`** (RS18 (R5.18), the Neumann
series, `isUnit_and_norm_ringInverse_le_div` at `1`), for `θ = C a₀ < 1`, from the plaquettes of
the box of the frame of `c` alone (`norm_stepFaceBlock_sub_one_le_of_near`). -/
theorem isUnit_and_norm_ringInverse_stepFaceBlock_le (hN : 2 * stepFrameRadius ι L < L * N)
    (hN3 : 3 ≤ N) (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (c : LatticeLink (ι → ZMod N) ι) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L N c.site ν).valMinAbs| ≤ stepFrameRadius ι L) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (hθ : stepOntoConst ι A L * a₀ < 1) :
    IsUnit (stepFaceBlock L N W c) ∧
      ‖Ring.inverse (stepFaceBlock L N W c)‖ ≤ (1 - stepOntoConst ι A L * a₀)⁻¹ := by
  have h1 : ‖Ring.inverse (1 : selfAdjoint A →L[ℝ] selfAdjoint A)‖ ≤ 1 := by
    rw [Ring.inverse_one]
    exact ContinuousLinearMap.norm_id_le
  obtain ⟨hu, hn⟩ := isUnit_and_norm_ringInverse_le_div
    (R := selfAdjoint A →L[ℝ] selfAdjoint A) isUnit_one h1
    (norm_stepFaceBlock_sub_one_le_of_near hN hN3 W c ha₀ ha₀ρ hW) (by rwa [one_mul])
  refine ⟨hu, hn.trans (le_of_eq ?_)⟩
  rw [one_mul, one_div]

/-- **The complexified diagonal blocks** (RS18 round 5, §19.3, applied to (R5.17)): the complex
linear extension `(D_c)_ℂ` of `D_c` (`ContinuousLinearMap.selfAdjointComplexify`) is within
`2 θ`, `θ = C a₀`, of `1`, and for `2 θ < 1` it is invertible with
`‖(D_c)_ℂ⁻¹‖ ≤ (1 - 2 θ)⁻¹` (Neumann series), on a coarse torus of side `N ≥ 3` with `2 R < L N`,
for every coarse link `c` whose plaquettes within `R` of the centre of its block are within
`a₀ < stepCompareRadius` of `1` (`norm_stepFaceBlock_sub_one_le_of_near`; nothing is assumed on
`W` outside the box of the frame of `c`). -/
theorem isUnit_and_norm_ringInverse_selfAdjointComplexify_stepFaceBlock_le
    (hN : 2 * stepFrameRadius ι L < L * N) (hN3 : 3 ≤ N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (c : LatticeLink (ι → ZMod N) ι)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L N c.site ν).valMinAbs| ≤ stepFrameRadius ι L) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (hθ : 2 * (stepOntoConst ι A L * a₀) < 1) :
    ‖(stepFaceBlock L N W c).selfAdjointComplexify - 1‖ ≤ 2 * (stepOntoConst ι A L * a₀) ∧
      IsUnit (stepFaceBlock L N W c).selfAdjointComplexify ∧
      ‖Ring.inverse (stepFaceBlock L N W c).selfAdjointComplexify‖ ≤
        (1 - 2 * (stepOntoConst ι A L * a₀))⁻¹ := by
  have h2 : ‖(stepFaceBlock L N W c).selfAdjointComplexify - 1‖ ≤
      2 * (stepOntoConst ι A L * a₀) := by
    rw [← ContinuousLinearMap.selfAdjointComplexify_one,
      ← ContinuousLinearMap.selfAdjointComplexify_sub]
    refine (ContinuousLinearMap.norm_selfAdjointComplexify_le _).trans ?_
    have := norm_stepFaceBlock_sub_one_le_of_near hN hN3 W c ha₀ ha₀ρ hW
    linarith
  have h1 : ‖Ring.inverse (1 : A →L[ℂ] A)‖ ≤ 1 := by
    rw [Ring.inverse_one]
    exact ContinuousLinearMap.norm_id_le
  obtain ⟨hu, hn⟩ := isUnit_and_norm_ringInverse_le_div (R := A →L[ℂ] A) isUnit_one h1 h2
    (by rwa [one_mul])
  refine ⟨h2, hu, hn.trans (le_of_eq ?_)⟩
  rw [one_mul, one_div]

variable (L N) in
/-- **The face right inverse** `r_W = F D⁻¹` (RS18 (R5.18)): the face field in the local frames of
the coarse field `c ↦ D_c⁻¹ (B c)`. -/
noncomputable def stepFaceInverse (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A :=
  frameFaceField L W fun c ↦ Ring.inverse (stepFaceBlock L N W c) (B c)

/-- **The face right inverse vanishes off the face links** (RS18 (R5.18): the support of `r_W` is
the face support of `F`). -/
theorem stepFaceInverse_apply_of_not_face (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : torusBlockOffset L N l.site l.dir ≠ (L : ℤ) - (L / 2 : ℕ) - 1) :
    stepFaceInverse L N W B l = 0 := by
  rw [stepFaceInverse, frameFaceField, ite_eq_right hl]

/-- **The face right inverse vanishes on the face links of a coarse link where the data vanish**
(RS18 (R5.18)): `r_W B (l)` reads `B` on the coarse link `⟨z, l.dir⟩` of the block `z` of `l`
only. -/
theorem stepFaceInverse_apply_eq_zero (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    {B : LatticeLink (ι → ZMod N) ι → selfAdjoint A} {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : B ⟨torusBlockIndex L N l.site, l.dir⟩ = 0) : stepFaceInverse L N W B l = 0 := by
  rw [stepFaceInverse, frameFaceField]
  split_ifs
  · rw [hl, map_zero, map_zero]
  · rfl

/-- **The face right inverse is a right inverse on the rows where `D_c` is invertible**
(RS18 (R5.18), row by row): on a coarse torus of side `N ≥ 3`, at every background, if `D_c` is
invertible on every coarse link `c` where `B c ≠ 0`, then `q(W) r_W B = B`. -/
theorem stepAverageDeriv_stepFaceInverse_of_isUnit (hN3 : 3 ≤ N)
    {W : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
    {B : LatticeLink (ι → ZMod N) ι → selfAdjoint A}
    (hB : ∀ c, B c ≠ 0 → IsUnit (stepFaceBlock L N W c)) :
    stepAverageDeriv L N W (stepFaceInverse L N W B) = B := by
  funext c
  rw [stepFaceInverse, stepAverageDeriv_frameFaceField_apply hN3]
  by_cases hc : B c = 0
  · rw [hc, map_zero, map_zero]
  · exact congrArg (fun T : selfAdjoint A →L[ℝ] selfAdjoint A ↦ T (B c))
      (Ring.mul_inverse_cancel _ (hB c hc))

/-- **The face right inverse is bounded by the inverse blocks of the rows it reads**
(RS18 (R5.18), row by row): if `‖D_c⁻¹‖ ≤ κ` on every coarse link `c` where `B c ≠ 0`, then
`‖r_W B‖ ≤ κ ‖B‖` in the sup norms. -/
theorem norm_stepFaceInverse_le_of_forall (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    {B : LatticeLink (ι → ZMod N) ι → selfAdjoint A} {κ : ℝ} (hκ : 0 ≤ κ)
    (hB : ∀ c, B c ≠ 0 → ‖Ring.inverse (stepFaceBlock L N W c)‖ ≤ κ) :
    ‖stepFaceInverse L N W B‖ ≤ κ * ‖B‖ := by
  have hD : ‖fun c ↦ Ring.inverse (stepFaceBlock L N W c) (B c)‖ ≤ κ * ‖B‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
    by_cases hc : B c = 0
    · rw [hc, map_zero, norm_zero]
      positivity
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (hB c hc) (norm_le_pi_norm B c) (norm_nonneg _) hκ
  exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l ↦
    norm_coe_frameFaceField_le W _ l).trans hD

/-- **The face right inverse is a right inverse of the linearised average** (RS18 (R5.18)):
`q(W) r_W = 1` for `θ = C a₀ < 1`, uniformly in the volume. -/
theorem stepAverageDeriv_stepFaceInverse (hN : 2 * stepFrameRadius ι L < L * N) (hN3 : 3 ≤ N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (hθ : stepOntoConst ι A L * a₀ < 1) (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    stepAverageDeriv L N W (stepFaceInverse L N W B) = B :=
  stepAverageDeriv_stepFaceInverse_of_isUnit hN3 fun c _ ↦
    (isUnit_and_norm_ringInverse_stepFaceBlock_le hN hN3 W c ha₀ ha₀ρ (fun p _ ↦ hW p) hθ).1

/-- **The face right inverse is bounded by `(1 - θ)⁻¹`** (RS18 (R5.18)): `‖r_W B‖ ≤ (1 - θ)⁻¹ ‖B‖`
in the sup norms, `θ = C a₀ < 1`, uniformly in the volume. -/
theorem norm_stepFaceInverse_le (hN : 2 * stepFrameRadius ι L < L * N) (hN3 : 3 ≤ N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (hθ : stepOntoConst ι A L * a₀ < 1) (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    ‖stepFaceInverse L N W B‖ ≤ (1 - stepOntoConst ι A L * a₀)⁻¹ * ‖B‖ :=
  norm_stepFaceInverse_le_of_forall W (inv_nonneg.2 (by linarith)) fun c _ ↦
    (isUnit_and_norm_ringInverse_stepFaceBlock_le hN hN3 W c ha₀ ha₀ρ (fun p _ ↦ hW p) hθ).2

omit [Fintype ι] [Nonempty ι] [NeZero L] [NeZero N] in
/-- The plaquettes of the flat background are `1`. -/
theorem plaquetteHolonomy_one_eq (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    plaquetteHolonomy (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * N)) ι → unitary A) p = 1 := by
  simp [plaquetteHolonomy, squareHolonomy]

/-- **Witness of the hypotheses**: at the flat background (`a₀ = 0`, `θ = 0`) the face right
inverse is a right inverse with `‖r_1 B‖ ≤ ‖B‖`, on every coarse torus of side `N ≥ 3` with
`2 R < L N`. -/
theorem stepAverageDeriv_stepFaceInverse_one (hN : 2 * stepFrameRadius ι L < L * N) (hN3 : 3 ≤ N)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    stepAverageDeriv L N 1 (stepFaceInverse L N 1 B) = B ∧ ‖stepFaceInverse L N 1 B‖ ≤ ‖B‖ := by
  have hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod (L * N)) ι → unitary A) p : unitary A) : A) - 1‖ ≤ 0 :=
    fun p ↦ by simp [plaquetteHolonomy_one_eq]
  have hθ : stepOntoConst ι A L * 0 < 1 := by simp
  refine ⟨stepAverageDeriv_stepFaceInverse hN hN3 1 le_rfl (stepCompareRadius_pos L) hW hθ B, ?_⟩
  simpa using norm_stepFaceInverse_le hN hN3 1 le_rfl (stepCompareRadius_pos L) hW hθ B

variable (L N) in
/-- **The face right inverse as a continuous linear map**: `r_W = F ∘ (c ↦ D_c⁻¹)`. -/
noncomputable def stepFaceInverseCLM (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) :
    (LatticeLink (ι → ZMod N) ι → selfAdjoint A) →L[ℝ]
      (LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) :=
  (frameFaceFieldCLM L W).comp (ContinuousLinearMap.pi fun c ↦
    (Ring.inverse (stepFaceBlock L N W c)).comp (ContinuousLinearMap.proj c))

@[simp]
theorem stepFaceInverseCLM_apply (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    stepFaceInverseCLM L N W B = stepFaceInverse L N W B :=
  rfl

end Inverse

/-! ### The face right inverse along the tower (R5.19)–(R5.20) -/

section Tower

variable {K : ℕ}

omit [LinearOrder ι] [NeZero N] in
/-- On a tower with `2 R < L N`, every level `ℓ` has `2 R < L n_ℓ` and `3 ≤ n_ℓ`. -/
theorem stepFrameRadius_lt_towerSize (hN : 2 * stepFrameRadius ι L < L * N) (ℓ : ℕ) :
    2 * stepFrameRadius ι L < L * towerSize L N ℓ ∧ 3 ≤ towerSize L N ℓ := by
  have hL := NeZero.pos L
  have hR : 12 * L + 8 ≤ 2 * stepFrameRadius ι L := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    simp only [stepFrameRadius]
    nlinarith
  have hsize : N ≤ towerSize L N ℓ := le_towerSize ℓ
  refine ⟨hN.trans_le (Nat.mul_le_mul_left L hsize), ?_⟩
  by_contra h
  have : L * N ≤ L * 12 := Nat.mul_le_mul_left L (by omega)
  omega

variable (L N K) in
/-- **The face right inverse along the tower** (RS18 §19.2, `J_i`): from the level `i ≤ K` to the
finest level `K` of the tower of a background `U`, `J_i = r_{K-1} ∘ ⋯ ∘ r_i`, with
`r_ℓ = stepFaceInverseCLM` at the averaged field `Ū^{ℓ+1}(U)` (`levelFieldN`) of the level
`ℓ + 1`; `J_K = 1`, and `J_i = 0` for `i > K`. -/
noncomputable def towerFaceInverse (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (i : ℕ) :
    (LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) →L[ℝ] FineField ι A L N K :=
  if h : i < K then
    (towerFaceInverse U (i + 1)).comp
      (stepFaceInverseCLM L (towerSize L N i) (levelFieldN A L N K U (i + 1)))
  else if h' : i = K then by subst h'; exact ContinuousLinearMap.id ℝ _ else 0
termination_by K - i

theorem towerFaceInverse_of_lt (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : i < K) (B : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) :
    towerFaceInverse L N K U i B = towerFaceInverse L N K U (i + 1)
      (stepFaceInverse L (towerSize L N i) (levelFieldN A L N K U (i + 1)) B) := by
  rw [towerFaceInverse, dite_eq_left hi]
  rfl

@[simp]
theorem towerFaceInverse_self (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (B : FineField ι A L N K) : towerFaceInverse L N K U K B = B := by
  rw [towerFaceInverse, dite_eq_right (lt_irrefl K), dite_eq_left rfl]
  rfl

/-- **The support of `J_i`** (RS18 §19.2, the support of (R5.17) iterated): `J_i B` vanishes on a
fine link `l` unless `l` crosses from its block of level `i` to the next one along its direction,
and it vanishes there if `B` vanishes on the link of level `i` of `l`. -/
theorem towerFaceInverse_apply_eq_zero
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    {B : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A}
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hB : towerIndex L N K i (l.site + Pi.single l.dir 1) =
        towerIndex L N K i l.site + Pi.single l.dir 1 →
      B ⟨towerIndex L N K i l.site, l.dir⟩ = 0) :
    towerFaceInverse L N K U i B l = 0 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerFaceInverse_self]
    simpa only [towerIndex_self] using hB (by simp only [towerIndex_self])
  | of_succ i hiK ih =>
    rw [towerFaceInverse_of_lt U hiK]
    refine ih fun hcross ↦ ?_
    set s := towerIndex L N K (i + 1) l.site with hs
    have hT := torusBlockIndex_towerIndex_succ (L := L) (N := N) (Nat.succ_le_of_lt hiK) l.site
    simp only [stepFaceInverse, frameFaceField]
    split_ifs with hface
    · have hface' {M : ℕ} (x : ι → ZMod (L * M)) (μ : ι)
          (h : torusBlockOffset L M x μ = (L : ℤ) - (L / 2 : ℕ) - 1) : (x μ).val % L = L - 1 := by
        have hL := NeZero.pos L
        simp only [torusBlockOffset] at h
        omega
      have hmod := hface' (M := towerSize L N i) s l.dir hface
      have hblk := torusBlockIndex_add_single (L := L) (M := towerSize L N i) s l.dir
      rw [ite_eq_left hmod] at hblk
      have hcross' : towerIndex L N K i (l.site + Pi.single l.dir 1) =
          towerIndex L N K i l.site + Pi.single l.dir 1 := by
        rw [← torusBlockIndex_towerIndex_succ (Nat.succ_le_of_lt hiK), hcross]
        exact hblk.trans (congrArg (· + Pi.single l.dir 1) hT)
      have h0 : B ⟨torusBlockIndex L (towerSize L N i) s, l.dir⟩ = 0 := by
        rw [hs, hT]
        exact hB hcross'
      rw [h0, map_zero, map_zero]
    · rfl

/-- **The bound of `J_i` on data read by bounded inverse rows** (RS18 (R5.20), row by row): for row
sets `S ℓ` such that `S (ℓ + 1)` contains every link of level `ℓ + 1` whose block and direction give
a member of `S ℓ` (the support of the face right inverse, `stepFaceInverse_apply_eq_zero`; implied
by closure under reading, `mk_mem_blockAverageReadLinks_torusBlockIndex`) and `‖D_c⁻¹‖ ≤ κ_ℓ` for
`c ∈ S ℓ`, `‖J_i B‖ ≤ ∏_{i ≤ ℓ < K} κ_ℓ ‖B‖` for `B` supported in `S i`. -/
theorem norm_towerFaceInverse_apply_le_of_rows
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hS : ∀ ℓ < K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (ℓ + 1))) ι,
      (⟨torusBlockIndex L (towerSize L N ℓ) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N ℓ)) ι) ∈ S ℓ → l ∈ S (ℓ + 1))
    {κ : ℕ → ℝ} (hκ₀ : ∀ ℓ < K, 0 ≤ κ ℓ)
    (hκ : ∀ ℓ < K, ∀ c ∈ S ℓ,
      ‖Ring.inverse (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c)‖ ≤ κ ℓ)
    {i : ℕ} (hi : i ≤ K) (B : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    (hB : ∀ c ∉ S i, B c = 0) :
    ‖towerFaceInverse L N K U i B‖ ≤ (∏ ℓ ∈ Finset.Ico i K, κ ℓ) * ‖B‖ := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hiK ih =>
    have hκ' : 0 ≤ ∏ ℓ ∈ Finset.Ico (i + 1) K, κ ℓ :=
      Finset.prod_nonneg fun ℓ hℓ ↦ hκ₀ ℓ (Finset.mem_Ico.1 hℓ).2
    rw [towerFaceInverse_of_lt U hiK, Finset.prod_eq_prod_Ico_succ_bot hiK]
    refine (ih _ fun l hl ↦ stepFaceInverse_apply_eq_zero _
      (hB _ fun h ↦ hl (hS i hiK l h))).trans ?_
    rw [mul_comm (κ i), mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_stepFaceInverse_le_of_forall _ (hκ₀ i hiK) fun c hc ↦
      hκ i hiK c (by_contra fun h ↦ hc (hB c h))) hκ'

/-- **The bound of `J_i`** (RS18 (R5.20)): on a tower with `2 R < L N`, at a background whose
averaged fields `Ū^{ℓ+1}(U)`, `ℓ < K`, have plaquettes within `a_ℓ < stepCompareRadius` of `1`
with `θ_ℓ = C a_ℓ < 1`, `‖J_i B‖ ≤ κ_i ‖B‖`, `κ_i = ∏_{i ≤ ℓ < K} (1 - θ_ℓ)⁻¹`. -/
theorem norm_towerFaceInverse_apply_le (hN : 2 * stepFrameRadius ι L < L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a : ℕ → ℝ}
    (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ < 1)
    (hW : ∀ ℓ < K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p :
      unitary A) : A) - 1‖ ≤ a ℓ) {i : ℕ} (hi : i ≤ K)
    (B : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) :
    ‖towerFaceInverse L N K U i B‖ ≤
      (∏ ℓ ∈ Finset.Ico i K, (1 - stepOntoConst ι A L * a ℓ)⁻¹) * ‖B‖ := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hiK ih =>
    obtain ⟨hN', hN3⟩ := stepFrameRadius_lt_towerSize (ι := ι) hN i
    have hκ : 0 ≤ ∏ ℓ ∈ Finset.Ico (i + 1) K, (1 - stepOntoConst ι A L * a ℓ)⁻¹ :=
      Finset.prod_nonneg fun ℓ hℓ ↦ inv_nonneg.2 (by
        linarith [hθ ℓ (Finset.mem_Ico.1 hℓ).2])
    rw [towerFaceInverse_of_lt U hiK, Finset.prod_eq_prod_Ico_succ_bot hiK]
    refine (ih _).trans ?_
    rw [mul_comm ((1 - stepOntoConst ι A L * a i)⁻¹), mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_stepFaceInverse_le hN' hN3 _ (ha₀ i hiK) (haρ i hiK)
      (hW i hiK) (hθ i hiK) B) hκ

/-- **The bound of `J_i` with summable curvature** (RS18 (R5.19)–(R5.20)): if moreover
`θ_ℓ = C a_ℓ ≤ 1 / 2` and `∑_{ℓ < K} θ_ℓ ≤ σ`, then `‖J_i‖ ≤ e^{2σ}`, uniformly in the volume and
the depth. -/
theorem norm_towerFaceInverse_le_exp (hN : 2 * stepFrameRadius ι L < L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a : ℕ → ℝ} {σ : ℝ}
    (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ ≤ 1 / 2)
    (hσ : ∑ ℓ ∈ Finset.range K, stepOntoConst ι A L * a ℓ ≤ σ)
    (hW : ∀ ℓ < K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p :
      unitary A) : A) - 1‖ ≤ a ℓ) {i : ℕ} (hi : i ≤ K) :
    ‖towerFaceInverse L N K U i‖ ≤ Real.exp (2 * σ) := by
  have hC := stepOntoConst_nonneg (ι := ι) (A := A) L
  have hθ₀ (ℓ : ℕ) (hℓ : ℓ < K) : 0 ≤ stepOntoConst ι A L * a ℓ := mul_nonneg hC (ha₀ ℓ hℓ)
  have hsub : Finset.Ico i K ⊆ Finset.range K := fun ℓ hℓ ↦
    Finset.mem_range.2 (Finset.mem_Ico.1 hℓ).2
  have hκ : ∏ ℓ ∈ Finset.Ico i K, (1 - stepOntoConst ι A L * a ℓ)⁻¹ ≤ Real.exp (2 * σ) :=
    Real.prod_inv_one_sub_le_exp_two_mul _ (fun ℓ hℓ ↦ hθ₀ ℓ (Finset.mem_Ico.1 hℓ).2)
      (fun ℓ hℓ ↦ hθ ℓ (Finset.mem_Ico.1 hℓ).2)
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ ↦
        hθ₀ ℓ (Finset.mem_range.1 hℓ)).trans hσ)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun B ↦ ?_
  refine (norm_towerFaceInverse_apply_le hN U ha₀ haρ
    (fun ℓ hℓ ↦ (hθ ℓ hℓ).trans_lt (by norm_num)) hW hi B).trans ?_
  exact mul_le_mul_of_nonneg_right hκ (norm_nonneg B)

/-- **The bound of `J_i` with summable curvature, on data read by the rows of `S`** (RS18
(R5.19)–(R5.20), row by row): for row sets `S ℓ` as in `norm_towerFaceInverse_apply_le_of_rows`
whose rows have the plaquettes of `Ū^{ℓ+1}(U)` in the boxes of their frames within
`a_ℓ < stepCompareRadius` of `1`, with `θ_ℓ = C a_ℓ ≤ 1 / 2` and `∑_{ℓ < K} θ_ℓ ≤ σ`:
`‖J_i B‖ ≤ e^{2σ} ‖B‖` for `B` supported in `S i`, uniformly in the volume and the depth. -/
theorem norm_towerFaceInverse_apply_le_exp_of_rows (hN : 2 * stepFrameRadius ι L < L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hS : ∀ ℓ < K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (ℓ + 1))) ι,
      (⟨torusBlockIndex L (towerSize L N ℓ) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N ℓ)) ι) ∈ S ℓ → l ∈ S (ℓ + 1))
    {a : ℕ → ℝ} {σ : ℝ} (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ ≤ 1 / 2)
    (hσ : ∑ ℓ ∈ Finset.range K, stepOntoConst ι A L * a ℓ ≤ σ)
    (hW : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ)
    {i : ℕ} (hi : i ≤ K) (B : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    (hB : ∀ c ∉ S i, B c = 0) :
    ‖towerFaceInverse L N K U i B‖ ≤ Real.exp (2 * σ) * ‖B‖ := by
  have hC := stepOntoConst_nonneg (ι := ι) (A := A) L
  have hθ₀ (ℓ : ℕ) (hℓ : ℓ < K) : 0 ≤ stepOntoConst ι A L * a ℓ := mul_nonneg hC (ha₀ ℓ hℓ)
  have hκ : ∏ ℓ ∈ Finset.Ico i K, (1 - stepOntoConst ι A L * a ℓ)⁻¹ ≤ Real.exp (2 * σ) :=
    Real.prod_inv_one_sub_le_exp_two_mul _ (fun ℓ hℓ ↦ hθ₀ ℓ (Finset.mem_Ico.1 hℓ).2)
      (fun ℓ hℓ ↦ hθ ℓ (Finset.mem_Ico.1 hℓ).2)
      ((Finset.sum_le_sum_of_subset_of_nonneg
        (fun ℓ hℓ ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hℓ).2) fun ℓ hℓ _ ↦
          hθ₀ ℓ (Finset.mem_range.1 hℓ)).trans hσ)
  refine (norm_towerFaceInverse_apply_le_of_rows U S hS
    (fun ℓ hℓ ↦ inv_nonneg.2 (by linarith [hθ ℓ hℓ])) (fun ℓ hℓ c hc ↦
      (isUnit_and_norm_ringInverse_stepFaceBlock_le (stepFrameRadius_lt_towerSize (ι := ι) hN ℓ).1
        (stepFrameRadius_lt_towerSize (ι := ι) hN ℓ).2 _ c (ha₀ ℓ hℓ) (haρ ℓ hℓ) (hW ℓ hℓ c hc)
        ((hθ ℓ hℓ).trans_lt (by norm_num))).2) hi B hB).trans ?_
  exact mul_le_mul_of_nonneg_right hκ (norm_nonneg B)

end Tower

/-! ### The tower on a read cone (A1c, ruling r50) -/

section Cone

variable {K : ℕ}

omit [Nonempty ι] in
/-- **Every link along `μ` from a block is read by the block average on the coarse link of the
block along `μ`** (RS11 (3.1)): `⟨x, μ⟩` is the first link of the straight segment of the loop of
the double-contour average with the offset of `x` and the axial contour. So the support of the face
right inverse (`stepFaceInverse_apply_eq_zero`) lies in every set of links closed under reading
(the converse on the face links is `eq_of_mem_blockAverageReadLinks_of_face`). -/
theorem mk_mem_blockAverageReadLinks_torusBlockIndex (x : ι → ZMod (L * N)) (μ : ι) :
    (⟨x, μ⟩ : LatticeLink (ι → ZMod (L * N)) ι) ∈
      blockAverageReadLinks L N (⟨torusBlockIndex L N x, μ⟩ : LatticeLink (ι → ZMod N) ι) := by
  set n := torusBlockOffset L N x with hn
  have hΓ := axialWord_mem_contourFamily (ι := ι) n
  refine Or.inr ⟨⟨n, axialWord Finset.univ.toList n, axialWord Finset.univ.toList n⟩,
    mem_loopIndex.2 ⟨torusBlockOffset_mem_blockOffsets x, hΓ, hΓ⟩, ?_⟩
  dsimp only
  rw [blockLoopWord, List.append_assoc, List.append_assoc, pathLinks_append, List.mem_append,
    pathLinks_append, List.mem_append, pathEnd_of_mem_contourFamily hΓ]
  refine Or.inr (Or.inl (mem_pathLinks_replicate_true.2 ⟨0, NeZero.pos L, ?_⟩))
  rw [zero_smul, add_zero]
  congr 1
  conv_lhs => rw [← torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := L) (N := N) x]
  congr 1
  funext ν
  simp [Finset.sum_apply, Pi.single_apply, hn]

omit [Nonempty ι] in
/-- **The one-step linearised average on `c` reads only the links read by the block average on
`c`** (the sharp form of `stepAverageDeriv_apply_eq_zero`, from RS11 Lemma 3.1,
`torusBlockAverageMap_apply_congr`): at every background, `q(W) Y (c) = 0` if `Y` vanishes on
`blockAverageReadLinks L N c`. -/
theorem stepAverageDeriv_apply_eq_zero_of_readLinks
    {W : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
    {Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A} {c : LatticeLink (ι → ZMod N) ι}
    (hY : ∀ l ∈ blockAverageReadLinks L N c, Y l = 0) :
    stepAverageDeriv L N W Y c = 0 := by
  have hconst : (fun τ : ℝ ↦ ((stepCoord L N W (τ • Y) c : selfAdjoint A) : A)) = fun _ ↦ 0 := by
    funext τ
    have hM : torusBlockAverageMap L N (twistField W (τ • Y)) c = torusBlockAverageMap L N W c :=
      torusBlockAverageMap_apply_congr fun l hl ↦ by
        simp [twistField, hY l hl, selfAdjoint.expUnitary_zero]
    simp only [stepCoord, hM, mul_inv_cancel, Unitary.argSelfAdjoint_one, ZeroMemClass.coe_zero]
  by_cases hW : DifferentiableAt ℝ (fun Y ↦ stepCoord L N W Y c) 0
  · have hd := hasDerivAt_coe_stepCoord_smul W c hW Y
    rw [hconst] at hd
    exact Subtype.ext (hd.unique (hasDerivAt_const 0 0))
  · rw [stepAverageDeriv_apply_eq_fderiv_apply, fderiv_zero_of_not_differentiableAt hW]
    rfl

omit [Nonempty ι] in
/-- **The row of `q(W)` on `c` depends only on the links read on `c`**
(`stepAverageDeriv_apply_eq_zero_of_readLinks`). -/
theorem stepAverageDeriv_apply_congr_of_readLinks
    {W : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
    {Y Y' : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A} {c : LatticeLink (ι → ZMod N) ι}
    (h : ∀ l ∈ blockAverageReadLinks L N c, Y l = Y' l) :
    stepAverageDeriv L N W Y c = stepAverageDeriv L N W Y' c := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  exact stepAverageDeriv_apply_eq_zero_of_readLinks fun l hl ↦ by
    rw [Pi.sub_apply, h l hl, sub_self]

omit [Nonempty ι] [NeZero L] [NeZero N] in
/-- **The averaged fields of an analytic family are analytic on a read cone**: for sets `S ℓ` of
links of every level closed under reading (the links read by the block average on a link of `S ℓ`
lie in `S (ℓ + 1)`, `blockAverageReadLinks`), at a parameter where the loops of the links of
`S ℓ`, `ℓ < K`, are within the radius `r` of analyticity of the argument, the averaged field of
level `i` is analytic on the links of `S i`. Nothing is assumed off the cone (the global form is
`analyticAt_coe_levelFieldN_of_arg`). -/
theorem analyticAt_coe_levelFieldN_apply_of_cone {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {r : ℝ}
    (harg : ∀ {f : P → unitary A} {p₀ : P}, AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ →
      ‖(f p₀ : A) - 1‖ < r → AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    {F : P → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {p₀ : P}
    (hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) p₀)
    {S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι)}
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (hU : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K (F p₀) (ℓ + 1))
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ < r)
    {i : ℕ} (hi : i ≤ K) :
    ∀ c ∈ S i, AnalyticAt ℝ (fun p ↦ (levelFieldN A L N K (F p) i c : A)) p₀ := by
  classical
  induction hi using Nat.decreasingInduction with
  | self => exact fun c _ ↦ by simpa only [levelFieldN_self] using hF c
  | of_succ i hiK ih =>
    intro c hc
    -- the field of level `i + 1`, cut to the cone
    let G : P → LatticeLink (ι → ZMod (L * towerSize L N i)) ι → unitary A := fun p l ↦
      if l ∈ S (i + 1) then levelFieldN A L N K (F p) (i + 1) l else 1
    have hGr (p : P) : ∀ l ∈ blockAverageReadLinks L (towerSize L N i) c,
        levelFieldN A L N K (F p) (i + 1) l = G p l := fun l hl ↦ by
      simp only [G, hS i hiK c hc l hl, ↓reduceIte]
    have hGan : ∀ l, AnalyticAt ℝ (fun p ↦ (G p l : A)) p₀ := fun l ↦ by
      by_cases hl : l ∈ S (i + 1)
      · simpa only [G, hl, ↓reduceIte] using ih l hl
      · simpa only [G, hl, ↓reduceIte] using analyticAt_const
    have e (p : P) : levelFieldN A L N K (F p) i c = blockAverage (Pi.single · 1) L (G p)
        (torusBlockCenter L (towerSize L N i) c.site) c.dir := by
      rw [levelFieldN_succ _ hiK]
      exact torusBlockAverageMap_apply_congr (hGr p)
    simp only [e]
    refine analyticAt_coe_blockAverage_of_arg _ harg L hGan _ _ fun t ht ↦ ?_
    rw [← pathHolonomy_congr fun l hl ↦ hGr p₀ l (Or.inr ⟨t, ht, hl⟩)]
    exact hU i hiK c hc t ht


omit [Nonempty ι] in
open Filter Topology in
/-- **The rows of the tower on a read cone and their chain rule** (A1c; RS18 (R5.19) row by row):
there is `r > 0` such that on every tower, for sets `S ℓ` of links closed under reading
(`blockAverageReadLinks`) and a background `U` whose loops on the links of `S ℓ`, `ℓ < K`, are
within `r` of `1`, every row `c ∈ S i` of the coordinates of level `i ≤ K` is analytic at `0` (so
the row of `Q_i(U)` is a derivative, never the junk value), and for `i < K` the row of `Q_i(U)` is
the row of `q(Ū^{i+1}(U)) ∘ Q_{i+1}(U)`. Nothing is assumed off the cone (the global form is
`exists_towerAverageDeriv_eq_comp_uniform`). The radius depends on `A` only. -/
theorem exists_towerAverageDeriv_apply_eq_of_cone : ∃ r > 0, ∀ (N : ℕ) [NeZero N] {K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι)),
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1)) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1))
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ < r) →
    (∀ {i : ℕ}, i ≤ K → ∀ c ∈ S i, AnalyticAt ℝ (fun Y ↦ levelCoord U i Y c) 0) ∧
    ∀ {i : ℕ}, i < K → ∀ c ∈ S i, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U i Y c = stepAverageDeriv L (towerSize L N i)
        (levelFieldN A L N K U (i + 1)) (towerAverageDeriv U (i + 1) Y) c := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨r, hr, fun N _ {K} U S hS hU ↦ ?_⟩
  classical
  have hF : ∀ l, AnalyticAt ℝ (fun Y : FineField ι A L N K ↦ (twistField U Y l : A)) 0 :=
    fun l ↦ analyticAt_coe_twistField U l 0
  have hlev {i : ℕ} (hi : i ≤ K) : ∀ c ∈ S i,
      AnalyticAt ℝ (fun Y : FineField ι A L N K ↦ (levelFieldN A L N K (twistField U Y) i c : A))
        0 :=
    analyticAt_coe_levelFieldN_apply_of_cone (fun hf h₀ ↦ H hf h₀) hF hS
      (by simpa only [twistField_zero] using hU) hi
  have hrow {i : ℕ} (hi : i ≤ K) : ∀ c ∈ S i, AnalyticAt ℝ (fun Y ↦ levelCoord U i Y c) 0 :=
    fun c hc ↦ by
      refine AnalyticAt.of_coe_selfAdjoint ?_
      refine H (f := fun Y ↦ levelFieldN A L N K (twistField U Y) i c *
        (levelFieldN A L N K U i c)⁻¹) ?_ ?_
      · simp only [Submonoid.coe_mul]
        exact (hlev hi c hc).mul analyticAt_const
      · simp [twistField_zero, hr]
  refine ⟨fun hi ↦ hrow hi, fun {i} hi c hc Y ↦ ?_⟩
  set W := levelFieldN A L N K U (i + 1) with hW
  -- the cut to the cone of level `i + 1`
  let cut : (LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A) →L[ℝ]
      LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A :=
    ContinuousLinearMap.pi fun l ↦ if l ∈ S (i + 1) then ContinuousLinearMap.proj l else 0
  have hcut (X : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A) (l) :
      cut X l = if l ∈ S (i + 1) then X l else 0 := by
    simp only [cut, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  let Z : FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A :=
    fun Y ↦ cut (levelCoord U (i + 1) Y)
  have hZ : HasFDerivAt Z (cut.comp (towerAverageDeriv U (i + 1))) 0 := by
    refine (hasFDerivAt_pi' (𝕜 := ℝ)
      (F' := fun _ : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι ↦ selfAdjoint A)
      (Φ := Z) (Φ' := cut.comp (towerAverageDeriv U (i + 1))) (x := 0)).2 fun l ↦ ?_
    by_cases hl : l ∈ S (i + 1)
    · have he : (ContinuousLinearMap.proj l).comp (cut.comp (towerAverageDeriv U (i + 1))) =
          fderiv ℝ (fun Y ↦ levelCoord U (i + 1) Y l) 0 :=
        ContinuousLinearMap.ext fun X ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hcut, hl,
            ↓reduceIte, towerAverageDeriv_apply_eq_fderiv_apply]
      rw [he]
      simp only [Z, hcut, hl, ↓reduceIte]
      exact (hrow hi l hl).differentiableAt.hasFDerivAt
    · have he : (ContinuousLinearMap.proj l).comp (cut.comp (towerAverageDeriv U (i + 1))) = 0 :=
        ContinuousLinearMap.ext fun X ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hcut, hl,
            ↓reduceIte, zero_apply]
      rw [he]
      simp only [Z, hcut, hl, ↓reduceIte]
      exact hasFDerivAt_const _ _
  -- the row of the step reads only the cone
  let g : (LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A) → selfAdjoint A :=
    fun X ↦ stepCoord L (towerSize L N i) W X c
  have h0 : twistField W (0 : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A) =
      W := twistField_zero W
  have hgcut (X : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A) :
      g (cut X) = g X := by
    have hpt : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι, l ∈ S (i + 1) →
        twistField W (cut X) l = twistField W X l := fun l hlS ↦ by
      change selfAdjoint.expUnitary (cut X l) * W l = selfAdjoint.expUnitary (X l) * W l
      rw [hcut, ite_eq_left hlS]
    have h : torusBlockAverageMap L (towerSize L N i) (twistField W (cut X)) c =
        torusBlockAverageMap L (towerSize L N i) (twistField W X) c :=
      torusBlockAverageMap_apply_congr fun l hl ↦ hpt l (hS i hi c hc l hl)
    exact congrArg (fun V ↦ Unitary.argSelfAdjoint
      (V * (torusBlockAverageMap L (towerSize L N i) W c)⁻¹)) h
  have hgan : AnalyticAt ℝ g 0 := by
    refine AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun X ↦ torusBlockAverageMap L (towerSize L N i) (twistField W X) c *
      (torusBlockAverageMap L (towerSize L N i) W c)⁻¹) ?_ ?_
    · simp only [Submonoid.coe_mul]
      refine AnalyticAt.mul ?_ analyticAt_const
      exact analyticAt_coe_blockAverage_of_arg (Pi.single · 1) (fun hf h₀ ↦ H hf h₀) L
        (fun l ↦ analyticAt_coe_twistField W l 0) _ _ fun t ht ↦ by
          rw [h0]
          exact hU i hi c hc t ht
    · change ‖((torusBlockAverageMap L (towerSize L N i) (twistField W 0) c *
        (torusBlockAverageMap L (towerSize L N i) W c)⁻¹ : unitary A) : A) - 1‖ < r
      have h0' : twistField (X := ι → ZMod (L * towerSize L N i)) W 0 = W := twistField_zero _
      rw [h0', mul_inv_cancel]
      simpa using hr
  have hg : HasFDerivAt g (fderiv ℝ g 0) 0 := hgan.differentiableAt.hasFDerivAt
  have hgc : (fderiv ℝ g 0).comp cut = fderiv ℝ g 0 := by
    have hg' : HasFDerivAt g (fderiv ℝ g 0) (cut 0) := by rw [map_zero]; exact hg
    have h := hg'.comp (𝕜 := ℝ)
      (E := LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A)
      (F := LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A)
      (G := selfAdjoint A) 0 cut.hasFDerivAt
    have hfun : g ∘ cut = g := funext hgcut
    rw [hfun] at h
    exact h.unique hg
  -- near `0` the row of level `i` is the row of the step at the cut coordinates
  have hl : ∀ l, ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K), l ∈ S (i + 1) →
      ‖((levelFieldN A L N K (twistField U Y) (i + 1) l * (W l)⁻¹ : unitary A) : A) - 1‖ < 2 :=
    fun l ↦ by
      by_cases hlS : l ∈ S (i + 1)
      · have hcont : ContinuousAt (fun Y : FineField ι A L N K ↦ ‖((levelFieldN A L N K
            (twistField U Y) (i + 1) l * (W l)⁻¹ : unitary A) : A) - 1‖) 0 := by
          simp only [Submonoid.coe_mul]
          exact ((((hlev hi l hlS).continuousAt).mul continuousAt_const).sub
            continuousAt_const).norm
        have h₀ : ‖((levelFieldN A L N K (twistField U 0) (i + 1) l * (W l)⁻¹ : unitary A) :
            A) - 1‖ = 0 := by
          rw [twistField_zero, hW, mul_inv_cancel]
          simp
        filter_upwards [hcont.eventually (gt_mem_nhds (lt_of_eq_of_lt h₀ two_pos))] with Y hY _
        exact hY
      · exact Eventually.of_forall fun _ h ↦ absurd h hlS
  have hev : (fun Y ↦ levelCoord U i Y c) =ᶠ[𝓝 0] g ∘ Z := by
    filter_upwards [eventually_all.2 hl] with Y hY
    have hpt : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι, l ∈ S (i + 1) →
        twistField W (Z Y) l = levelFieldN A L N K (twistField U Y) (i + 1) l := fun l hlS ↦ by
      change selfAdjoint.expUnitary (cut (levelCoord U (i + 1) Y) l) * W l = _
      rw [hcut, ite_eq_left hlS]
      change selfAdjoint.expUnitary (Unitary.argSelfAdjoint
        (levelFieldN A L N K (twistField U Y) (i + 1) l * (W l)⁻¹)) * W l = _
      rw [expUnitary_argSelfAdjoint (hY l hlS), inv_mul_cancel_right]
    have hM : torusBlockAverageMap L (towerSize L N i) (twistField W (Z Y)) c =
        torusBlockAverageMap L (towerSize L N i) (levelFieldN A L N K (twistField U Y) (i + 1)) c :=
      torusBlockAverageMap_apply_congr fun l hlr ↦ hpt l (hS i hi c hc l hlr)
    change Unitary.argSelfAdjoint (levelFieldN A L N K (twistField U Y) i c *
        (levelFieldN A L N K U i c)⁻¹) = Unitary.argSelfAdjoint
      (torusBlockAverageMap L (towerSize L N i) (twistField W (Z Y)) c *
        (torusBlockAverageMap L (towerSize L N i) W c)⁻¹)
    rw [hM, levelFieldN_succ _ hi, levelFieldN_succ _ hi]
  have hgZ : HasFDerivAt g (fderiv ℝ g 0) (Z 0) := by
    have hZ0 : Z 0 = 0 := by simp only [Z, levelCoord_zero, map_zero]
    rw [hZ0]
    exact hg
  have hc' := (hgZ.comp (𝕜 := ℝ) (E := FineField ι A L N K)
    (F := LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A)
    (G := selfAdjoint A) 0 hZ).congr_of_eventuallyEq hev
  rw [towerAverageDeriv_apply_eq_fderiv_apply, hc'.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (fderiv ℝ g 0) cut, hgc]
  exact rfl

omit [Nonempty ι] in
/-- **Locality of the rows of the tower on a read cone** (the locality of `q`,
`stepAverageDeriv_apply_eq_zero_of_readLinks`, along the row chain rule): for sets `S ℓ` of links
closed under reading, at a background whose rows on the cone satisfy the chain rule (`H`), the row
`c ∈ S i` of `Q_i(U) Y` vanishes if `Y` vanishes on the fine links with both end points in the
blocks of level `i` of the end points of `c`. -/
theorem towerAverageDeriv_apply_eq_zero_of_cone
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι)}
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    {i : ℕ} (hi : i ≤ K) {Y : FineField ι A L N K}
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hc : c ∈ S i)
    (hY : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → Y l = 0) :
    towerAverageDeriv U i Y c = 0 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerAverageDeriv_self, ContinuousLinearMap.id_apply]
    exact hY c (by simp) (by simp)
  | of_succ i hiK ih =>
    rw [H hiK c hc]
    refine stepAverageDeriv_apply_eq_zero_of_readLinks fun l' hl' ↦ ?_
    obtain ⟨h₁, h₂⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl'
    have h₁' : torusBlockIndex L (towerSize L N i) l'.site ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by simpa using h₁
    have h₂' : torusBlockIndex L (towerSize L N i) (l'.site + Pi.single l'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by simpa using h₂
    exact ih (hS i hiK c hc l' hl') fun l hl₁ hl₂ ↦
      hY l (towerIndex_mem_pair_of_succ hiK h₁' h₂' hl₁)
        (towerIndex_mem_pair_of_succ hiK h₁' h₂' hl₂)

/-- **`J_i` is a right inverse on the rows of a read cone** (RS18 (R5.20)–(R5.21) on one level,
row by row): for sets `S ℓ` of links closed under reading (`blockAverageReadLinks`), at a
background whose rows on the cone satisfy the chain rule `Q_ℓ(U)(c) = (q_ℓ ∘ Q_{ℓ+1}(U))(c)`,
`c ∈ S ℓ` (`H`, proved by `exists_towerAverageDeriv_apply_eq_of_cone`), with `D_c` invertible for
`c ∈ S ℓ`: `(Q_i(U) J_i B)(c) = B c` on the rows `c ∈ S i`, for `B` supported in `S i`. The face
links of a row are read by it (`mk_mem_blockAverageReadLinks_torusBlockIndex`), so `J_i B` stays in
the cone. Nothing is assumed on the rows outside the cone. -/
theorem towerAverageDeriv_towerFaceInverse_of_rows (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    (hU : ∀ ℓ < K, ∀ c ∈ S ℓ,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c))
    {i : ℕ} (hi : i ≤ K) (B : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    (hB : ∀ c ∉ S i, B c = 0) :
    ∀ c ∈ S i, towerAverageDeriv U i (towerFaceInverse L N K U i B) c = B c := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro c _
    rw [towerFaceInverse_self, towerAverageDeriv_self, ContinuousLinearMap.id_apply]
  | of_succ i hiK ih =>
    intro c hc
    obtain ⟨-, hN3⟩ := stepFrameRadius_lt_towerSize (ι := ι) hN i
    have hr := ih (stepFaceInverse L (towerSize L N i) (levelFieldN A L N K U (i + 1)) B)
      fun l hl ↦ stepFaceInverse_apply_eq_zero _ (hB _ fun h ↦ hl
        (hS i hiK _ h l (mk_mem_blockAverageReadLinks_torusBlockIndex l.site l.dir)))
    have hq := congrFun (stepAverageDeriv_stepFaceInverse_of_isUnit hN3 fun c' hc' ↦
      hU i hiK c' (by_contra fun h ↦ hc' (hB c' h))) c
    rw [towerFaceInverse_of_lt U hiK, H hiK c hc, ← hq]
    exact stepAverageDeriv_apply_congr_of_readLinks fun l hl ↦ hr l (hS i hiK c hc l hl)

/-- **(R5.19)–(R5.21) on a read cone, from the plaquettes of the boxes of its rows** (RS18 §19.3,
A1c (ii) at the tower level): on a tower with `2 R < L N`, for sets `S ℓ` of links closed under
reading, at a background whose rows on the cone satisfy the chain rule (`H`), with caps
`a_ℓ < stepCompareRadius`, `θ_ℓ = stepOntoConst · a_ℓ < 1`, if every row `c ∈ S ℓ` has the
plaquettes of `Ū^{ℓ+1}(U)` within `R` of the centre of its block within `a_ℓ` of `1` (the per-row
`θ_{ℓ,c} = stepOntoConst · a_{ℓ,c} ≤ θ_ℓ`), then for `B` supported in `S i`:
`(Q_i(U) J_i B)(c) = B c` on the rows `c ∈ S i` and `‖J_i B‖ ≤ ∏_{i ≤ ℓ < K} (1 - θ_ℓ)⁻¹ ‖B‖`.
Nothing is assumed on the field away from the boxes of the rows of the cone. -/
theorem towerAverageDeriv_towerFaceInverse_and_norm_le_of_near
    (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    {a : ℕ → ℝ} (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ < 1)
    (hW : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ)
    {i : ℕ} (hi : i ≤ K) (B : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    (hB : ∀ c ∉ S i, B c = 0) :
    (∀ c ∈ S i, towerAverageDeriv U i (towerFaceInverse L N K U i B) c = B c) ∧
      ‖towerFaceInverse L N K U i B‖ ≤
        (∏ ℓ ∈ Finset.Ico i K, (1 - stepOntoConst ι A L * a ℓ)⁻¹) * ‖B‖ := by
  have hD (ℓ : ℕ) (hℓ : ℓ < K) (c) (hc : c ∈ S ℓ) := by
    obtain ⟨hN', hN3⟩ := stepFrameRadius_lt_towerSize (ι := ι) hN ℓ
    exact isUnit_and_norm_ringInverse_stepFaceBlock_le hN' hN3 _ c (ha₀ ℓ hℓ) (haρ ℓ hℓ)
      (hW ℓ hℓ c hc) (hθ ℓ hℓ)
  exact ⟨towerAverageDeriv_towerFaceInverse_of_rows hN S hS H
      (fun ℓ hℓ c hc ↦ (hD ℓ hℓ c hc).1) hi B hB,
    norm_towerFaceInverse_apply_le_of_rows U S
      (fun ℓ hℓ l h ↦ hS ℓ hℓ _ h l (mk_mem_blockAverageReadLinks_torusBlockIndex l.site l.dir))
      (fun ℓ hℓ ↦ inv_nonneg.2 (by linarith [hθ ℓ hℓ])) (fun ℓ hℓ c hc ↦ (hD ℓ hℓ c hc).2) hi B
      hB⟩

/-- **(R5.19)–(R5.21) on a read cone, with the chain rule proved** (RS18 §19.3, A1c): there is
`r > 0` such that on every tower with `2 R < L N`, for sets `S ℓ` of links closed under reading
and a background whose loops on the links of `S ℓ`, `ℓ < K`, are within `r` of `1` and whose rows
of `S ℓ` have the plaquettes of the boxes of their frames within `a_ℓ` of `1`
(`a_ℓ < stepCompareRadius`, `θ_ℓ = stepOntoConst · a_ℓ < 1`): for `B` supported in `S i`,
`(Q_i(U) J_i B)(c) = B c` on the rows `c ∈ S i` and `‖J_i B‖ ≤ ∏_{i ≤ ℓ < K} (1 - θ_ℓ)⁻¹ ‖B‖`
(`towerAverageDeriv_towerFaceInverse_and_norm_le_of_near` with the row chain rule of
`exists_towerAverageDeriv_apply_eq_of_cone`), uniformly in the volume and the depth. Nothing is
assumed off the cone. -/
theorem exists_towerAverageDeriv_towerFaceInverse_of_cone : ∃ r > 0, ∀ (N : ℕ) [NeZero N] {K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι)),
    2 * stepFrameRadius ι L < L * N →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1)) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1))
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ < r) →
    ∀ a : ℕ → ℝ, (∀ ℓ < K, 0 ≤ a ℓ) → (∀ ℓ < K, a ℓ < stepCompareRadius ι A L) →
    (∀ ℓ < K, stepOntoConst ι A L * a ℓ < 1) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ) →
    ∀ i ≤ K, ∀ B : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A,
    (∀ c ∉ S i, B c = 0) →
    (∀ c ∈ S i, towerAverageDeriv U i (towerFaceInverse L N K U i B) c = B c) ∧
      ‖towerFaceInverse L N K U i B‖ ≤
        (∏ ℓ ∈ Finset.Ico i K, (1 - stepOntoConst ι A L * a ℓ)⁻¹) * ‖B‖ := by
  obtain ⟨r, hr, H⟩ := exists_towerAverageDeriv_apply_eq_of_cone (ι := ι) (A := A) (L := L)
  exact ⟨r, hr, fun N _ {K} U S hN hS hU _ ha₀ haρ hθ hW _ hi B hB ↦
    towerAverageDeriv_towerFaceInverse_and_norm_le_of_near hN S hS (H N U S hS hU).2 ha₀ haρ hθ
      hW hi B hB⟩

/-- **Witness of the hypotheses**: at the flat background with every link in the cone
(`S ℓ = univ`, `a = 0`), on every tower with `2 R < L N`, `Q_i(1) J_i = 1` and `‖J_i‖ ≤ 1` for
every `i ≤ K`. -/
theorem towerAverageDeriv_comp_towerFaceInverse_one (hN : 2 * stepFrameRadius ι L < L * N)
    {i : ℕ} (hi : i ≤ K) :
    (towerAverageDeriv (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i).comp
        (towerFaceInverse L N K 1 i) = ContinuousLinearMap.id ℝ _ ∧
      ‖towerFaceInverse L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i‖ ≤
        1 := by
  obtain ⟨r, hr, H⟩ := exists_towerAverageDeriv_towerFaceInverse_of_cone (ι := ι) (A := A)
    (L := L)
  have hW : ∀ ℓ < K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ (fun _ ↦ (0 : ℝ)) ℓ := fun ℓ _ p ↦ by
    simp [levelFieldN_one, plaquetteHolonomy, squareHolonomy]
  have h := fun B ↦ H N 1 (fun _ ↦ Set.univ) hN (fun _ _ _ _ _ _ ↦ Set.mem_univ _)
    (fun ℓ hℓ c _ t ht ↦ towerLoopsNear_one hr ℓ hℓ c t ht) _ (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ stepCompareRadius_pos L) (fun _ _ ↦ by simp) (fun ℓ hℓ _ _ p _ ↦ hW ℓ hℓ p) i hi
    B fun _ h ↦ absurd (Set.mem_univ _) h
  refine ⟨ContinuousLinearMap.ext fun B ↦ funext fun c ↦ (h B).1 c (Set.mem_univ c), ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
  simpa using (h B).2

end Cone

end LatticeGauge
