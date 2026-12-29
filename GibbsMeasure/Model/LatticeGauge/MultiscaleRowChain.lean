/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverage
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLoops
public import GibbsMeasure.Model.LatticeGauge.TowerFaceInverse

/-!
# The derivative of the new averages at a row, from the loops of its cone

Said first: about the carrier's new averages `towerNewAverage` / `towerNewCoord` and the block-sum
averages `towerBlockSumAverage` over the block average (0.4) of T. Bałaban, CMP 109 (1987), with
the contour family — a READING of CMP 99 (1985), 389, (3.13)–(3.15), which defines `Q_j(U, A)` and
`Q_j(U)` over CMP 98 (1985), 17, (42). These are row-local exact statements (the identification of
the linear part (3.14)–(3.15), extract A.md:123–129, at one row of level `j`): the hypothesis is on
the loops of the CONE of one row only, not the global `TowerLoopsNear`
(which layered backgrounds violate). The analyticity radius depends on the colour algebra ("of
`d` and `L` only" is PART); no separation of the layers is used. ALTERNATIVE PROOF (the random
walk expansions of §C replaced by a local weighted argument) of PART of CMP 99b Theorems 3.1–3.3 —
here only the identification of the linear part (3.14)–(3.15) at one row; not Theorems 3.4,
3.7–3.10, 3.14.

The CONE of a link `c` of level `i` at a level `t ≥ i`: the links of level `t` both end points of
which have their site of level `i` (`towerIndex`) among the end points of `c` (the read set of
`towerBlockSumAverage_apply_congr_of_towerIndex`). It is written out in every statement.

* `stepNewAverage_apply_congr`: the new average of one step on `c` reads only the links with both
  ends in the two blocks of `c`.
* `exists_hasFDerivAt_stepNewCoord_apply`: one step, one row: the coordinate of `c` of the new
  average has derivative the row `c` of `Q^B(V₀)` when the loops of `c` alone are small (the row
  form of `exists_hasFDerivAt_stepNewCoord`).
* `hasFDerivAt_of_argSelfAdjoint_congr`: the chain rule through one local step, for a family that
  is differentiable only on the links the step reads.
* `analyticAt_coe_towerNewAverage_apply_of_cone`: the new averages on the cone are analytic.
* `towerIndex_mem_of_mem_blockAverageReadLinks`: the cone of a row is closed under reading, so
  **the row-local chain rule** of the root averages is the carrier's
  `exists_towerAverageDeriv_apply_eq_of_cone` (TowerFaceInverse, on every read cone) at the cone:
  `exists_towerAverageDeriv_apply_eq_of_rowCone`.
* `exists_hasFDerivAt_towerNewCoord_apply_of_cone`: **the derivative identification at a row**:
  `Y ↦ Q_{K-i}(U, Y)(c)` has derivative `Y ↦ Q^B_i(U) Y (c)` at `0` when the loops of the cone of
  `c` are small (the row form of `exists_hasFDerivAt_towerNewCoord`).
* `Multiscale.exists_hasFDerivAt_towerNewCoord_apply_of_layer`: the same at a row of a layer,
  under the fine plaquette bound on a ball around the corner of the row (in the place of CMP 99
  (3.35)), uniformly in the volume and the depth.
-/

@[expose] public section

open Complex Filter Topology NormedSpace
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Step

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- Said first: about the carrier's one-step new average `stepNewAverage` over the block average
(0.4) of CMP 109 (a READING of CMP 98 (1985), 17, (89) over (42)); NO PRINTED COUNTERPART as
stated; no smallness is used.

**The new average of one step reads only the two blocks of a coarse link** (the support of CMP 98
(89) with (105)): for every choice of contours, two fields equal on the links with both ends in
the two blocks of `c` have the same new average on `c` (the contours of the correction at both end
points of `c` stay in their blocks; the root average, `torusBlockAverageMap_congr`). -/
theorem stepNewAverage_apply_congr {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    {V V' : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {c : LatticeLink (ι → ZMod M) ι}
    (h : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → V l = V' l) :
    stepNewAverage F L M V₀ V c = stepNewAverage F L M V₀ V' c := by
  have hθ (z : ι → ZMod M) (hz : z ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _)) :
      stepNewGauge F L M V₀ V z = stepNewGauge F L M V₀ V' z := by
    have hlog : relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) =
        relativeLogAverage F L (Pi.single · 1) V₀ V' (torusBlockCenter L M z) := by
      simp only [relativeLogAverage, contourAverage]
      refine Finset.sum_congr rfl fun n hn ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦
        congrArg _ ?_)
      obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 ((hF n).2 hΓ)
      have hP : pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) (axialWord o n) =
          pathHolonomy (Pi.single · 1) V' (torusBlockCenter L M z) (axialWord o n) :=
        pathHolonomy_congr fun l hl ↦ by
          obtain ⟨h1, h2⟩ :=
            torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
          exact h l (h1 ▸ hz) (h2 ▸ hz)
      rw [hP]
    unfold stepNewGauge
    rw [hlog]
  have hs : c.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) :=
    Finset.mem_insert_self _ _
  have ht : c.target (Pi.single · 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) :=
    Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 rfl))
  refine Subtype.ext ?_
  rw [coe_stepNewAverage_apply, coe_stepNewAverage_apply, hθ _ hs, hθ _ ht,
    torusBlockAverageMap_congr h]

/-- Said first: about the carrier's one-step new average over the block average (0.4) of CMP 109 (a
READING of CMP 98 (1985), 17, (89), (124) over (42)); `r` depends on the colour algebra; as stated
`r` is chosen after `L`. Stronger than the carrier's `exists_hasFDerivAt_stepNewCoord` in the
hypothesis: only the loops of the one coarse link `c` are assumed small.

**The linear part of the new average of one step, row by row** (T. Bałaban, CMP 98 (1985), (124);
CMP 99 (1985), 389, (3.15)): there is `r > 0` such that for every choice of contours, every
background `V₀` and every coarse link `c` whose loops of the double-contour average are within `r`
of `1`, the coordinate `Y ↦ arg (V̄(exp (i Y) V₀)_c M(V₀)_c⁻¹)` of `c` is differentiable at `0`
with derivative the row `c` of `Q^B(V₀) = q(V₀) - D(M(V₀)) Λ(V₀)`. -/
theorem exists_hasFDerivAt_stepNewCoord_apply : ∃ r > 0,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero L] [NeZero M]
    (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι),
    (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) →
    DifferentiableAt ℝ (fun Y ↦ stepNewCoord F L M V₀ Y c) 0 ∧
      ∀ Y, fderiv ℝ (fun Y ↦ stepNewCoord F L M V₀ Y c) 0 Y = stepBlockSumAverage F V₀ Y c := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨ℓ, r₂, C, hr₂, hℓ, hℓ1, harg⟩ := exists_log_fderiv (A := A)
  refine ⟨r, hr, fun F L M _ _ V₀ c hloops ↦ ?_⟩
  have hF : ∀ l, AnalyticAt ℝ (fun Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A ↦
      (twistField V₀ Y l : A)) 0 := fun l ↦ analyticAt_coe_twistField V₀ l 0
  have hM : AnalyticAt ℝ
      (fun Y ↦ (torusBlockAverageMap L M (twistField V₀ Y) c : A)) 0 :=
    analyticAt_coe_blockAverage_of_arg _ (fun hf h₀ ↦ H hf h₀) L hF _ _ fun t ht ↦ by
      rw [twistField_zero]
      exact hloops t ht
  have hΦ : AnalyticAt ℝ (fun Y ↦ stepNewCoord F L M V₀ Y c) 0 := by
    refine AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun Y ↦ stepNewAverage F L M V₀ (twistField V₀ Y) c *
      (torusBlockAverageMap L M V₀ c)⁻¹) ?_ ?_
    · simp only [Submonoid.coe_mul]
      exact (analyticAt_coe_stepNewAverage_of_arg F L M (fun hf h₀ ↦ H hf h₀) hF
        (twistField_zero V₀) c hloops).mul analyticAt_const
    · simp [twistField_zero, hr]
  have hq : DifferentiableAt ℝ (fun Y ↦ stepCoord L M V₀ Y c) 0 := by
    suffices hA : AnalyticAt ℝ (fun Y ↦ stepCoord L M V₀ Y c) 0 from hA.differentiableAt
    refine AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun Y ↦ torusBlockAverageMap L M (twistField V₀ Y) c *
      (torusBlockAverageMap L M V₀ c)⁻¹) ?_ ?_
    · simp only [Submonoid.coe_mul]
      exact hM.mul analyticAt_const
    · simp [twistField_zero, hr]
  refine ⟨hΦ.differentiableAt, fun Y ↦ Subtype.ext ?_⟩
  -- derivatives along `t ↦ t • Y`, in the coordinate of `c`
  have hline (g : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) → selfAdjoint A)
      (hg : DifferentiableAt ℝ g 0) :
      HasDerivAt (fun t : ℝ ↦ (g (t • Y) : A)) (fderiv ℝ g 0 Y : A) 0 := by
    have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (𝕜 := ℝ)
      (F := LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
      (E := selfAdjoint A) (0 : ℝ) hg.hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).smul_const Y) (by simp)
    have h₃ := (selfAdjoint.submodule ℝ A).subtypeL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₁
    simp only [one_smul] at h₃
    exact h₃
  set m : A := (torusBlockAverageMap L M V₀ c : A) with hm_def
  have hm : m * star m = 1 := Unitary.mul_star_self_of_mem (torusBlockAverageMap L M V₀ c).2
  have hθ0 (z : ι → ZMod M) :
      (stepNewGauge F L M V₀ (twistField V₀ ((0 : ℝ) • Y)) z : A) = 0 := by
    simp [twistField_zero]
  -- the root average along the line
  have hs0 : (stepCoord L M V₀ ((0 : ℝ) • Y) c : A) = 0 := by
    simp [stepCoord, twistField_zero, Unitary.argSelfAdjoint_one]
  have hMt : ContinuousAt (fun t : ℝ ↦
      ((torusBlockAverageMap L M (twistField V₀ (t • Y)) c *
        (torusBlockAverageMap L M V₀ c)⁻¹ : unitary A) : A)) 0 := by
    simp only [Submonoid.coe_mul]
    refine ContinuousAt.mul ?_ continuousAt_const
    exact hM.continuousAt.comp_of_eq (continuous_id.smul continuous_const).continuousAt
      (by simp)
  have hev : (fun t : ℝ ↦ (torusBlockAverageMap L M (twistField V₀ (t • Y)) c : A)) =ᶠ[𝓝 0]
      fun t ↦ NormedSpace.exp (I • (stepCoord L M V₀ (t • Y) c : A)) * m := by
    have h2 : ‖((torusBlockAverageMap L M (twistField V₀ ((0 : ℝ) • Y)) c *
        (torusBlockAverageMap L M V₀ c)⁻¹ : unitary A) : A) - 1‖ < 2 := by
      simp [twistField_zero]
    filter_upwards [(hMt.sub continuousAt_const).norm.eventually (gt_mem_nhds h2)] with t ht
    have he := expUnitary_argSelfAdjoint ht
    calc (torusBlockAverageMap L M (twistField V₀ (t • Y)) c : A)
        = ((torusBlockAverageMap L M (twistField V₀ (t • Y)) c *
            (torusBlockAverageMap L M V₀ c)⁻¹ * torusBlockAverageMap L M V₀ c :
              unitary A) : A) := by
          rw [inv_mul_cancel_right]
      _ = NormedSpace.exp (I • (stepCoord L M V₀ (t • Y) c : A)) * m := by
          rw [← he, Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
          rfl
  have hMc : HasDerivAt (fun t : ℝ ↦ (torusBlockAverageMap L M (twistField V₀ (t • Y)) c : A))
      ((I • (stepAverageDeriv L M V₀ Y c : A)) * m) 0 :=
    ((hasDerivAt_exp_I_smul_of_eq_zero (hasDerivAt_coe_stepCoord_smul V₀ c hq Y) hs0).mul_const
      m).congr_of_eventuallyEq hev
  -- the corrections along the line
  have hE₁ := hasDerivAt_exp_I_smul_of_eq_zero
    (hasDerivAt_coe_stepNewGauge_twistField F L M V₀ Y c.site).neg (by simp)
  have hE₂ := hasDerivAt_exp_I_smul_of_eq_zero
    (hasDerivAt_coe_stepNewGauge_twistField F L M V₀ Y (c.target (Pi.single · 1)))
    (hθ0 _)
  -- the relative new average along the line
  have hG : HasDerivAt (fun t : ℝ ↦ ((stepNewAverage F L M V₀ (twistField V₀ (t • Y)) c *
      (torusBlockAverageMap L M V₀ c)⁻¹ : unitary A) : A))
      (I • (stepBlockSumAverage F V₀ Y c : A)) 0 := by
    have h := ((hE₁.mul hMc).mul hE₂).mul_const (star m)
    have hfun : (fun t : ℝ ↦ ((stepNewAverage F L M V₀ (twistField V₀ (t • Y)) c *
        (torusBlockAverageMap L M V₀ c)⁻¹ : unitary A) : A)) = fun t ↦
          NormedSpace.exp (I • -(stepNewGauge F L M V₀ (twistField V₀ (t • Y)) c.site : A)) *
            (torusBlockAverageMap L M (twistField V₀ (t • Y)) c : A) *
            NormedSpace.exp (I • (stepNewGauge F L M V₀ (twistField V₀ (t • Y))
              (c.target (Pi.single · 1)) : A)) * star m := by
      funext t
      rw [Submonoid.coe_mul, coe_stepNewAverage_apply, ← Unitary.star_eq_inv, Unitary.coe_star]
    rw [hfun]
    refine h.congr_deriv ?_
    rw [stepBlockSumAverage_apply, Pi.sub_apply, AddSubgroupClass.coe_sub,
      coe_gaugeDirection_apply]
    simp only [Pi.neg_apply, Pi.mul_apply, zero_smul, twistField_zero, stepNewGauge_self,
      ZeroMemClass.coe_zero, neg_zero, smul_zero, NormedSpace.exp_zero, one_mul, mul_one]
    rw [← hm_def]
    simp only [add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, hm, mul_one, smul_sub,
      smul_neg, neg_mul]
    abel
  have hG0 : ((stepNewAverage F L M V₀ (twistField V₀ ((0 : ℝ) • Y)) c *
      (torusBlockAverageMap L M V₀ c)⁻¹ : unitary A) : A) = 1 := by
    simp [twistField_zero]
  have h₂ := hasDerivAt_argSelfAdjoint_comp hℓ harg
    (G := fun t : ℝ ↦ stepNewAverage F L M V₀ (twistField V₀ (t • Y)) c *
      (torusBlockAverageMap L M V₀ c)⁻¹) hG (by rw [hG0, sub_self, norm_zero]; exact hr₂)
  rw [hG0, hℓ1, ContinuousLinearMap.id_apply, smul_smul, I_mul_I, neg_one_smul, neg_neg] at h₂
  exact (hline _ hΦ.differentiableAt).unique h₂

end Step

/-! ### The chain rule through one local step -/

section Chain

/-- Said first: an abstract chain rule (no averaging object, no printed counterpart).

**The chain rule through a local step.** Let `Φ` be a map of unitary fields on a finite set of
links `X` that reads only the links where `P` holds, `W` a field, `m` a unitary, and `𝒰` a family
of fields through `W` at `0` whose values are continuous, and whose coordinates
`ζ = arg (𝒰 · W⁻¹)` are differentiable, at `0` on the links where `P` holds (nothing is assumed
elsewhere). If the coordinate `φ = arg (Φ (exp (i ·) W) m⁻¹)` of the step is differentiable at
`0`, then `ψ = arg (Φ (𝒰 ·) m⁻¹)` has derivative `φ'(0) ∘ (P ζ'(0))` at `0`, `P ζ'(0)` the
derivatives of the coordinates on the links where `P` holds and `0` elsewhere. -/
theorem hasFDerivAt_of_argSelfAdjoint_congr {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite X] (P : X → Prop) [DecidablePred P]
    {Φ : (X → unitary A) → unitary A}
    (hΦ : ∀ V V' : X → unitary A, (∀ l, P l → V l = V' l) → Φ V = Φ V')
    {W : X → unitary A} {m : unitary A} {𝒰 : E → X → unitary A} (h₀ : 𝒰 0 = W)
    {ζ : E → X → selfAdjoint A} (hζ : ∀ Y l, ζ Y l = Unitary.argSelfAdjoint (𝒰 Y l * (W l)⁻¹))
    {φ : (X → selfAdjoint A) → selfAdjoint A}
    (hφ : ∀ Z, φ Z = Unitary.argSelfAdjoint
      (Φ (fun l ↦ selfAdjoint.expUnitary (Z l) * W l) * m⁻¹))
    {ψ : E → selfAdjoint A} (hψ : ∀ Y, ψ Y = Unitary.argSelfAdjoint (Φ (𝒰 Y) * m⁻¹))
    (hc : ∀ l, P l → ContinuousAt (fun Y ↦ (𝒰 Y l : A)) 0)
    (hd : ∀ l, P l → DifferentiableAt ℝ (fun Y ↦ ζ Y l) 0) (hφd : DifferentiableAt ℝ φ 0) :
    HasFDerivAt ψ ((fderiv ℝ φ 0).comp (ContinuousLinearMap.pi fun l ↦
      if P l then fderiv ℝ (fun Y ↦ ζ Y l) 0 else 0)) 0 := by
  have := Fintype.ofFinite X
  obtain ⟨Z, hZ⟩ : ∃ Z : E → X → selfAdjoint A, Z = fun Y l ↦ if P l then ζ Y l else 0 :=
    ⟨_, rfl⟩
  have hZd : HasFDerivAt Z (ContinuousLinearMap.pi fun l ↦
      if P l then fderiv ℝ (fun Y ↦ ζ Y l) 0 else 0) 0 := by
    refine (hasFDerivAt_pi' (𝕜 := ℝ) (F' := fun _ : X ↦ selfAdjoint A) (Φ := Z)
      (Φ' := ContinuousLinearMap.pi fun l ↦ if P l then fderiv ℝ (fun Y ↦ ζ Y l) 0 else 0)
      (x := 0)).2 fun l ↦ ?_
    rw [ContinuousLinearMap.proj_pi]
    by_cases hl : P l
    · simp only [hZ, hl, ↓reduceIte]
      exact (hd l hl).hasFDerivAt
    · simp only [hZ, hl, ↓reduceIte]
      exact hasFDerivAt_const 0 0
  have hZ0 : Z 0 = 0 := by
    funext l
    simp only [hZ, hζ, h₀, mul_inv_cancel, Unitary.argSelfAdjoint_one, ite_self, Pi.zero_apply]
  have hev : ∀ᶠ Y in 𝓝 (0 : E), ∀ l, P l → ‖((𝒰 Y l * (W l)⁻¹ : unitary A) : A) - 1‖ < 2 := by
    refine Filter.eventually_all.2 fun l ↦ ?_
    by_cases hl : P l
    · have hcl : ContinuousAt (fun Y ↦ ‖((𝒰 Y l * (W l)⁻¹ : unitary A) : A) - 1‖) 0 := by
        simp only [Submonoid.coe_mul]
        exact (((hc l hl).mul continuousAt_const).sub continuousAt_const).norm
      have h0 : ‖((𝒰 0 l * (W l)⁻¹ : unitary A) : A) - 1‖ = 0 := by
        rw [h₀, mul_inv_cancel]
        simp
      filter_upwards [hcl.eventually (gt_mem_nhds (lt_of_eq_of_lt h0 two_pos))] with Y hY _
      exact hY
    · exact Filter.Eventually.of_forall fun Y h ↦ absurd h hl
  have heq : ψ =ᶠ[𝓝 0] φ ∘ Z := by
    filter_upwards [hev] with Y hY
    have h : Φ (𝒰 Y) = Φ (fun l ↦ selfAdjoint.expUnitary (Z Y l) * W l) := hΦ _ _ fun l hl ↦ by
      have e : Z Y l = Unitary.argSelfAdjoint (𝒰 Y l * (W l)⁻¹) := by
        simp only [hZ, hl, ↓reduceIte, hζ]
      rw [e, expUnitary_argSelfAdjoint (hY l hl), inv_mul_cancel_right]
    rw [Function.comp_apply, hψ, hφ, h]
  have hφ' : HasFDerivAt φ (fderiv ℝ φ 0) (Z 0) := by
    rw [hZ0]
    exact hφd.hasFDerivAt
  exact (HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := X → selfAdjoint A) (G := selfAdjoint A)
    (0 : E) hφ' hZd).congr_of_eventuallyEq heq

end Chain

/-! ### Along the tower, on the cone of a row -/

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- Said first: about the carrier's new averages `towerNewAverage` over the block average (0.4) of
CMP 109 (a READING of CMP 98 (1985), 17, (90)–(91) over (42)); NO PRINTED COUNTERPART as stated.
Stronger than `analyticAt_coe_towerNewAverage_of_arg` in the hypothesis: only the loops of the
cone of the row `c` are assumed within `r`.

**The new averages on the cone of a row are analytic**: if the loops of every link of the cone of
`c` (every level `t`, `i ≤ t < K`) are within the radius `r` of analyticity of the argument, then
for every level `t`, `i ≤ t ≤ K`, and every link `c'` of the cone at level `t`, the new average of
the twisted field `exp (i Y) U` on `c'` is analytic in `Y` at `0`. -/
theorem analyticAt_coe_towerNewAverage_apply_of_cone {r : ℝ}
    (harg : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hU : ∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
        (torusBlockCenter L (towerSize L N t) c'.site)
        (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r) :
    ∀ t, t ≤ K → i ≤ t → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      AnalyticAt ℝ
        (fun Y : FineField ι A L N K ↦ (towerNewAverage F U (twistField U Y) t c' : A)) 0 := by
  classical
  intro t htK
  induction htK using Nat.decreasingInduction with
  | self =>
    intro _ c' _ _
    simp only [towerNewAverage_of_le F U _ le_rfl, levelFieldN_self]
    exact analyticAt_coe_twistField U c' 0
  | of_succ t htK ih =>
    intro hit c' h1 h2
    have step (y : ι → ZMod (towerSize L N (t + 1)))
        (hy : torusBlockIndex L (towerSize L N t) y ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) :
        towerIndex L N (t + 1) i y ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
      rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hit y]
      rcases Finset.mem_insert.1 hy with hy | hy
      · rw [hy]
        exact h1
      · rw [Finset.mem_singleton.1 hy]
        exact h2
    obtain ⟨G, hG⟩ : ∃ G : FineField ι A L N K →
        LatticeLink (ι → ZMod (L * towerSize L N t)) ι → unitary A, G = fun Y l ↦
          if torusBlockIndex L (towerSize L N t) l.site ∈
              ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
            torusBlockIndex L (towerSize L N t) (l.site + Pi.single l.dir 1) ∈
              ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)
          then towerNewAverage F U (twistField U Y) (t + 1) l
          else levelFieldN A L N K U (t + 1) l := ⟨_, rfl⟩
    have hGe (Y : FineField ι A L N K) : towerNewAverage F U (twistField U Y) t c' =
        stepNewAverage F L (towerSize L N t) (levelFieldN A L N K U (t + 1)) (G Y) c' := by
      rw [towerNewAverage_of_lt F U _ htK]
      refine stepNewAverage_apply_congr hF _ fun l hl1 hl2 ↦ ?_
      rw [hG]
      exact (ite_eq_left (And.intro hl1 hl2)).symm
    simp only [hGe]
    refine analyticAt_coe_stepNewAverage_of_arg F L (towerSize L N t) harg (G := G)
      (fun l ↦ ?_) ?_ c' (hU t hit htK c' h1 h2)
    · by_cases hl : torusBlockIndex L (towerSize L N t) l.site ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
        torusBlockIndex L (towerSize L N t) (l.site + Pi.single l.dir 1) ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)
      · exact (ih (by omega) l (step _ hl.1) (step _ hl.2)).congr
          (Filter.Eventually.of_forall fun p ↦ by
            rw [hG]
            exact congrArg Subtype.val (ite_eq_left hl).symm)
      · exact analyticAt_const.congr (Filter.Eventually.of_forall fun p ↦ by
          rw [hG]
          exact congrArg Subtype.val (ite_eq_right hl).symm)
    · funext l
      simp only [hG, twistField_zero, towerNewAverage_self, ite_self]

/-- Said first: about the carrier's new averages and block-sum averages over the block average (0.4)
of CMP 109 — a READING of Bałaban's `Q_j(U, A)` of CMP 99 (1985), 389, (3.13) and `Q_j(U)` of
(3.14)–(3.15), which the print defines over CMP 98 (1985), 17, (42); on Hermitian fields; the
complex extension (CMP 99 A.md:131) is not stated at a row; `r` depends on the colour algebra; as
stated `r` is chosen after `L` ("of `d` and `L` only" is PART). Stronger than the carrier's
`exists_hasFDerivAt_towerNewCoord` in the hypothesis: only the loops of the cone of the row `c` are
assumed within `r` (no global `TowerLoopsNear`); weaker in the conclusion: one row.

**The derivative identification at a row** (CMP 99 (3.13)–(3.15) at the row `c`; the local form
of `exists_hasFDerivAt_towerNewCoord`): there is `r > 0` such that on every tower, for every
background `U`, every choice of contours, every level `i ≤ K` and every link `c` of level `i`
whose cone has its loops within `r` of `1` (every link `c'` of every level `t`, `i ≤ t < K`, both
end points of which have their site of level `i` among the end points of `c`), the coordinate
`Y ↦ Q_{K-i}(U, Y)(c) = arg (Ū^{K-i}(exp (i Y) U)(c) Ū^{K-i}(U)(c)⁻¹)` has derivative the row
`c` of the block-sum average `Q^B_i(U)` at `Y = 0`. -/
theorem exists_hasFDerivAt_towerNewCoord_apply_of_cone : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    (∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
        (torusBlockCenter L (towerSize L N t) c'.site)
        (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r) →
    ∃ f : FineField ι A L N K →L[ℝ] selfAdjoint A,
      HasFDerivAt (fun Y ↦ towerNewCoord F U i Y c) f 0 ∧
        ∀ Y, f Y = towerBlockSumAverage F U i Y c := by
  obtain ⟨r₁, hr₁, H₁⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨r₂, hr₂, H₂⟩ := exists_hasFDerivAt_stepNewCoord_apply (ι := ι) (A := A)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ U F hF i hiK c hU ↦ ?_⟩
  classical
  have hA := analyticAt_coe_towerNewAverage_apply_of_cone (fun hf h₀ ↦ H₁ hf h₀) hF U c
    fun t ht htK c' h1 h2 τ hτ ↦ (hU t ht htK c' h1 h2 τ hτ).trans_le (min_le_left _ _)
  have key : ∀ t, t ≤ K → i ≤ t → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      DifferentiableAt ℝ (fun Y ↦ towerNewCoord F U t Y c') 0 ∧
        ∀ Y, fderiv ℝ (fun Y ↦ towerNewCoord F U t Y c') 0 Y =
          towerBlockSumAverage F U t Y c' := by
    intro t htK
    induction htK using Nat.decreasingInduction with
    | self =>
      intro _ c' _ _
      have hev : (fun Y : FineField ι A L N K ↦ towerNewCoord F U K Y c') =ᶠ[𝓝 0]
          ⇑(ContinuousLinearMap.proj c' : FineField ι A L N K →L[ℝ] selfAdjoint A) := by
        filter_upwards [Metric.ball_mem_nhds (0 : FineField ι A L N K) Real.pi_pos] with Y hY
        have hl : ‖Y c'‖ < Real.pi :=
          (norm_le_pi_norm Y c').trans_lt (by simpa [dist_zero_right] using hY)
        simp only [towerNewCoord, towerNewAverage_of_le F U _ le_rfl, levelFieldN_self,
          twistField, mul_inv_cancel_right, ContinuousLinearMap.proj_apply]
        exact argSelfAdjoint_expUnitary hl
      have hd : HasFDerivAt (fun Y : FineField ι A L N K ↦ towerNewCoord F U K Y c')
          (ContinuousLinearMap.proj c' : FineField ι A L N K →L[ℝ] selfAdjoint A) 0 :=
        (ContinuousLinearMap.proj c' :
          FineField ι A L N K →L[ℝ] selfAdjoint A).hasFDerivAt.congr_of_eventuallyEq hev
      refine ⟨hd.differentiableAt, fun Y ↦ ?_⟩
      rw [hd.fderiv, towerBlockSumAverage_self, ContinuousLinearMap.proj_apply,
        LinearMap.id_apply]
    | of_succ t htK ih =>
      intro hit c' h1 h2
      have step (y : ι → ZMod (towerSize L N (t + 1)))
          (hy : torusBlockIndex L (towerSize L N t) y ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) :
          towerIndex L N (t + 1) i y ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
        rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hit y]
        rcases Finset.mem_insert.1 hy with hy | hy
        · rw [hy]
          exact h1
        · rw [Finset.mem_singleton.1 hy]
          exact h2
      obtain ⟨hd₁, hd₂⟩ := H₂ F (levelFieldN A L N K U (t + 1)) c'
        fun τ hτ ↦ (hU t hit htK c' h1 h2 τ hτ).trans_le (min_le_right _ _)
      have hgen := hasFDerivAt_of_argSelfAdjoint_congr (E := FineField ι A L N K)
        (fun l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι ↦
          torusBlockIndex L (towerSize L N t) l.site ∈
              ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
            torusBlockIndex L (towerSize L N t) (l.site + Pi.single l.dir 1) ∈
              ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _))
        (Φ := fun V ↦ stepNewAverage F L (towerSize L N t) (levelFieldN A L N K U (t + 1)) V c')
        (fun V V' hV ↦ stepNewAverage_apply_congr hF _ fun l hl1 hl2 ↦ hV l ⟨hl1, hl2⟩)
        (m := torusBlockAverageMap L (towerSize L N t) (levelFieldN A L N K U (t + 1)) c')
        (𝒰 := fun Y ↦ towerNewAverage F U (twistField U Y) (t + 1))
        (by simp only [twistField_zero, towerNewAverage_self]; rfl)
        (ζ := towerNewCoord F U (t + 1)) (fun _ _ ↦ rfl)
        (φ := fun Z ↦ stepNewCoord F L (towerSize L N t) (levelFieldN A L N K U (t + 1)) Z c')
        (fun _ ↦ rfl) (ψ := fun Y ↦ towerNewCoord F U t Y c')
        (fun Y ↦ by
          simp only [towerNewCoord]
          rw [towerNewAverage_of_lt F U _ htK, levelFieldN_succ U htK])
        (fun l hl ↦ (hA (t + 1) htK (by omega) l (step _ hl.1) (step _ hl.2)).continuousAt)
        (fun l hl ↦ (ih (by omega) l (step _ hl.1) (step _ hl.2)).1) hd₁
      refine ⟨hgen.differentiableAt, fun Y ↦ ?_⟩
      rw [hgen.fderiv, ContinuousLinearMap.comp_apply, hd₂,
        towerBlockSumAverage_apply_of_lt F U htK]
      refine stepBlockSumAverage_congr hF fun l hl1 hl2 ↦ ?_
      rw [ContinuousLinearMap.pi_apply]
      exact (congrArg (fun f : FineField ι A L N K →L[ℝ] selfAdjoint A ↦ f Y)
        (ite_eq_left (And.intro hl1 hl2))).trans
        ((ih (by omega) l (step _ hl1) (step _ hl2)).2 Y)
  obtain ⟨hd, hf⟩ := key i hiK le_rfl c (by rw [towerIndex_self]; simp)
    (by rw [towerIndex_self]; simp)
  exact ⟨fderiv ℝ (fun Y ↦ towerNewCoord F U i Y c) 0, hd.hasFDerivAt, hf⟩

/-- Said first: geometry of the carrier's tower and of the links read by its block average (0.4)
of CMP 109 (no printed counterpart).

**The cone of a row is closed under reading**: every link read by the block average on a link `c'`
of the cone of `c` at level `t` (`blockAverageReadLinks`: the straight transport and the loops,
which stay in the two blocks of `c'`) lies in the cone of `c` at level `t + 1`. Hence the
carrier's statements on read cones (`exists_towerAverageDeriv_apply_eq_of_cone`, the chain rule
of the tower on a read cone; `analyticAt_coe_levelFieldN_apply_of_cone`) apply to the cone of a
row. -/
theorem towerIndex_mem_of_mem_blockAverageReadLinks {i t : ℕ} (hit : i ≤ t)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    {c' : LatticeLink (ι → ZMod (towerSize L N t)) ι}
    (h1 : towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _))
    (h2 : towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset _))
    {l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι}
    (hl : l ∈ blockAverageReadLinks L (towerSize L N t) c') :
    towerIndex L N (t + 1) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      towerIndex L N (t + 1) i (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
  have step (y : ι → ZMod (towerSize L N (t + 1)))
      (hy : torusBlockIndex L (towerSize L N t) y ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) :
      towerIndex L N (t + 1) i y ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
    rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hit y]
    rcases Finset.mem_insert.1 hy with hy | hy
    · rw [hy]
      exact h1
    · rw [Finset.mem_singleton.1 hy]
      exact h2
  rcases hl with hl | ⟨τ, hτ, hl⟩
  · obtain ⟨g1, g2⟩ := torusBlockIndex_mem_of_mem_pathLinks_replicate c'.site c'.dir hl
    exact ⟨step _ g1, step _ g2⟩
  · obtain ⟨g1, g2⟩ := torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord hτ hl
    exact ⟨step _ g1, step _ g2⟩

/-- Said first: about the carrier's linearised averages `towerAverageDeriv`, `stepAverageDeriv` of
the block average (0.4) of CMP 109 (a READING over CMP 98 (1985), 17, (42)); NO PRINTED COUNTERPART;
`r` depends on the colour algebra; as stated `r` is chosen after `L`. This is the carrier's
`exists_towerAverageDeriv_apply_eq_of_cone` (on every read cone) at the cone of a row
(`towerIndex_mem_of_mem_blockAverageReadLinks`); stated in the cone form of this file.

**The row-local chain rule** (the local form of `exists_towerAverageDeriv_eq_comp_uniform`): there
is `r > 0` such that on every tower, for every background `U` and every link `c` of level `i`
whose cone has its loops within `r` of `1`, for every level `t`, `i ≤ t < K`, and every link `c'`
of the cone at level `t`, `Q_t(U) Y (c') = q(Ū^{t+1}(U)) (Q_{t+1}(U) Y) (c')`. -/
theorem exists_towerAverageDeriv_apply_eq_of_rowCone : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
    (∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
        (torusBlockCenter L (towerSize L N t) c'.site)
        (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r) →
    ∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ Y : FineField ι A L N K, towerAverageDeriv U t Y c' = stepAverageDeriv L (towerSize L N t)
        (levelFieldN A L N K U (t + 1)) (towerAverageDeriv U (t + 1) Y) c' := by
  obtain ⟨r, hr, H⟩ := exists_towerAverageDeriv_apply_eq_of_cone (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun N K _ U i c hU t hit htK c' h1 h2 Y ↦ ?_⟩
  exact (H N U (fun ℓ ↦ {c'' | i ≤ ℓ ∧
      towerIndex L N ℓ i c''.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      towerIndex L N ℓ i (c''.site + Pi.single c''.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _)})
    (fun ℓ _ c'' hc'' l hl ↦ ⟨Nat.le_succ_of_le hc''.1,
      towerIndex_mem_of_mem_blockAverageReadLinks hc''.1 c hc''.2.1 hc''.2.2 hl⟩)
    (fun ℓ hℓ c'' hc'' τ hτ ↦ hU ℓ hc''.1 hℓ c'' hc''.2.1 hc''.2.2 τ hτ)).2 htK c'
      ⟨hit, h1, h2⟩ Y

/-- Said first: geometry of the carrier's tower of tori (no printed counterpart).

**The cone of a row lies near its corner**: a site of level `t ≥ i` whose site of level `i` is an
end point of the link `c` of level `i` is within `(d + 1) L^{t-i} - d` of the site of level `t`
of the fine corner of `c`. -/
theorem torusDist_towerIndex_towerCorner_le_of_mem {i t : ℕ} (hit : i ≤ t) (htK : t ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {x : ι → ZMod (towerSize L N t)}
    (hx : towerIndex L N t i x ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _)) :
    torusDist x (towerIndex L N K t (towerCorner L N K i c.site)) ≤
      (Fintype.card ι + 1) * (L : ℝ) ^ (t - i) - Fintype.card ι := by
  classical
  have h := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) hit x
    (towerIndex L N K t (towerCorner L N K i c.site))
  have hy : towerIndex L N t i (towerIndex L N K t (towerCorner L N K i c.site)) = c.site := by
    rw [LargeField.towerIndex_towerIndex hit htK, towerIndex_towerCorner (hit.trans htK)]
  have h1 : torusDist (towerIndex L N t i x)
      (towerIndex L N t i (towerIndex L N K t (towerCorner L N K i c.site))) ≤ 1 := by
    rw [hy]
    rcases Finset.mem_insert.1 hx with hx | hx
    · rw [hx, torusDist_self]
      exact zero_le_one
    · rw [Finset.mem_singleton.1 hx, torusDist_comm]
      exact torusDist_add_single_le c.site c.dir
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ (t - i) := by positivity
  have h2 := mul_le_of_le_one_right hL h1
  linarith

namespace Multiscale

/-- Said first: about the carrier's new averages and block-sum averages over the block average (0.4)
of CMP 109 (a READING of CMP 99 (1985), 389, (3.13)–(3.15) over CMP 98 (42)); the hypothesis is that
of `exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer` at the corner of the row
(the fine plaquette bound on a ball in the place of CMP 99 (3.35) on cubes; that (3.35) implies it
for large `M` is by hand, not compiled); on Hermitian fields; the complex extension (CMP 99
A.md:131) is not stated at a row; `r` depends on the colour algebra; as stated `r` is chosen after
`L`, the smallness `8 (d + 1)² ε₀ < r` on `d` and the algebra ("of `d` and `L` only" is PART); no
separation of the layers is used (one row).

**The derivative identification at a row of a layer, uniformly in the volume and the depth**: there
is `r > 0` such that on every tower, at every background whose fine plaquettes within
`(d + 1) (3 s + 5 L + 2) ℓ(z₀)` of the corner `z₀` of a link `c` of level `i` are within
`ε₀ ℓ(z₀)⁻²` of `1`, `s ≥ d + 1`, `8 (d + 1)² ε₀ < r`, with `K - j(z₀) ≤ i` (the level of `c` is
one of the levels of the layer of its corner), for every choice of contours,
`Y ↦ Q_{K-i}(U, Y)(c)` has derivative the row `c` of `Q^B_i(U)` at `0`. -/
theorem exists_hasFDerivAt_towerNewCoord_apply_of_layer (hL : 2 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i → ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∃ f : FineField ι A L N K →L[ℝ] selfAdjoint A,
      HasFDerivAt (fun Y ↦ towerNewCoord F U i Y c) f 0 ∧
        ∀ Y, f Y = towerBlockSumAverage F U i Y c := by
  obtain ⟨r, hr, H⟩ := exists_hasFDerivAt_towerNewCoord_apply_of_cone (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hεr F hF i hiK c hji s hs hU ↦
    H N K U hF hiK c fun t hit htK c' h1 _ τ hτ ↦ ?_⟩
  refine (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_layer hL hN hkK Ω U hε₀ hC
    (towerCorner L N K i c.site) hU (by omega) htK c' ?_ hτ).trans_lt hεr
  have hd := torusDist_towerIndex_towerCorner_le_of_mem hit htK.le c h1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have e1 : (L : ℝ) ^ (t - i) ≤ (L : ℝ) ^ (t - (K - layer k Ω (towerCorner L N K i c.site))) :=
    pow_le_pow_right₀ hL1 (by omega)
  have e2 : (Fintype.card ι : ℝ) + 1 ≤ s := by exact_mod_cast hs
  have e3 : ((Fintype.card ι : ℝ) + 1) * (L : ℝ) ^ (t - i) ≤
      s * (L : ℝ) ^ (t - (K - layer k Ω (towerCorner L N K i c.site))) :=
    mul_le_mul e2 e1 (by positivity) (by positivity)
  linarith

end Multiscale

end Tower

end LatticeGauge
