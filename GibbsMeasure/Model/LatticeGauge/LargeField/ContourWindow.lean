/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.JacobianAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexDomain
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesContraction

/-!
# The window of the complex contour means and the holomorphy of the gauge potential

YM3_main.tex @5d883a6: the complex Lie mean (I-3-28, L1060–1099) of a family whose relative
diameter is less than `1/40` exists and is holomorphic in the family
(`NormedSpace.analyticAt_lieExpMean_top_units`); a field of units within `δ` of `1`, perturbed by
`e^{iZ}` with `‖Z‖ ≤ ρ`, has contour families of a block offset of relative diameter at most
`(e^ρ (1 + δ))^{2dL} - 1` (`norm_coe_expField_mul_sub_one_le`,
`norm_coe_pathHolonomy_units_mul_inv_sub_one_le`, `length_le_of_mem_contourFamily_blockOffsets`).

* `analyticAt_complexContourMean_expField_mul_of_window`: the complex contour mean is
  holomorphic in the perturbation wherever its contour family has relative diameter `< 1/40`
  (the window of I-3-28; no nondegeneracy premise);
* `norm_pathHolonomy_mul_inv_sub_one_lt_of_norm_le`: the window holds for every block offset as
  soon as `(e^ρ (1 + δ))^{2dL} < 41/40`;
* `analyticAt_contourRatio_of_window`, `analyticAt_gaugeActionOn_of_norm_le`,
  `analyticOnNhd_gaugePotential_of_norm_le`: the relative contour, the gauge action and the
  actual gauge potential are holomorphic on every set of scalar coordinates whose eliminated
  fluctuation `g 𝖢_V B` has sup norm at most `ρ`, at a step block field within `δ` of `1`;
* `analyticOnNhd_interactionPotentialAt_succ_of_norm_le`: the reduction of the holomorphy clause
  of II-41-79 (L39103–39125) for `𝕍^int` at positive height with the contour-mean premise (G) of
  `analyticOnNhd_interactionPotentialAt_succ` replaced by these explicit smallness conditions.

Owed (YM3-STEP-PROGRAMME): that the step block field of the admitted triples is within `δ` of `1`
and that the cutoff polydisc `𝔻^f_t(Y)` of II-41-79 lies in the `ρ`-set, at constants with
`(e^ρ (1 + δ))^{2dL} < 41/40`; the premises (J) and (A) of the reduction.
-/

@[expose] public section

noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Window

variable {X ι A : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] [Nontrivial A]

/-- **The contour mean in its window is holomorphic** (I-3-28 for the averaged contour variable
I-3-48): if the contour family of `e^{iZ} V` at `y` has relative diameter `< 1/40` about one of
its members, the contour mean is holomorphic in the perturbation at `Z`. -/
theorem analyticAt_complexContourMean_expField_mul_of_window (e : ι → X)
    (V : LatticeLink X ι → Aˣ) (y : X) (m : ι → ℤ) (Z : LatticeLink X ι → A)
    (Γ₀ : contourFamily m)
    (h : ∀ Γ : contourFamily m, ‖((pathHolonomy e (expField Z * V) y Γ : Aˣ) : A) *
      ↑(pathHolonomy e (expField Z * V) y Γ₀)⁻¹ - 1‖ < 1 / 40) :
    AnalyticAt ℂ (fun Z ↦ complexContourMean e (expField Z * V) y m) Z := by
  have : Nonempty (contourFamily m) := ⟨Γ₀⟩
  unfold complexContourMean
  refine analyticAt_lieExpMean_top_units
    (fun Z (Γ : contourFamily m) ↦ pathHolonomy e (expField Z * V) y Γ) Γ₀ (fun Γ ↦ ?_) h
  simpa only [show (MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘ V = V from
    funext fun l ↦ Units.ext (by simp [Units.smul_def])] using
      analyticAt_coe_pathHolonomy_expField_mul e V y Γ Z

omit [Fintype X] [Nontrivial A] in
/-- **The window from field smallness**: if the links of `V` and their inverses are within `δ`
of `1`, `‖Z‖ ≤ ρ`, and `(e^ρ (1 + δ))^{2dL} < 41/40`, then for every block offset `m` the contour
family of `e^{iZ} V` has relative diameter `< 1/40`. -/
theorem norm_pathHolonomy_mul_inv_sub_one_lt_of_norm_le (e : ι → X)
    {V : LatticeLink X ι → Aˣ} {Z : LatticeLink X ι → A} {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hV : ∀ l, ‖(V l : A) - 1‖ ≤ δ ∧ ‖(↑(V l)⁻¹ : A) - 1‖ ≤ δ) (hZ : ∀ l, ‖Z l‖ ≤ ρ)
    {L : ℕ} (hδρ : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * L)) < 41 / 40)
    {m : ι → ℤ} (hm : m ∈ blockOffsets L) (y : X) (Γ Γ₀ : contourFamily m) :
    ‖((pathHolonomy e (expField Z * V) y Γ : Aˣ) : A) *
      ↑(pathHolonomy e (expField Z * V) y Γ₀)⁻¹ - 1‖ < 1 / 40 := by
  have hU := norm_coe_expField_mul_sub_one_le hV hZ
  have h := norm_coe_pathHolonomy_units_mul_inv_sub_one_le e (expField Z * V) hU y Γ Γ₀
  rw [Units.val_mul] at h
  have hbase : 1 ≤ 1 + (Real.exp ρ * (1 + δ) - 1) := by
    have := Real.one_le_exp hρ
    nlinarith
  have hlen : (Γ : List (ι × Bool)).length + (Γ₀ : List (ι × Bool)).length ≤
      2 * (Fintype.card ι * L) := by
    have h1 := length_le_of_mem_contourFamily_blockOffsets hm Γ.2
    have h2 := length_le_of_mem_contourFamily_blockOffsets hm Γ₀.2
    omega
  have hpow := pow_le_pow_right₀ hbase hlen
  rw [add_sub_cancel] at hpow h
  linarith

end Window

end LatticeGauge

namespace LatticeGauge.LargeField

section Gauge

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The relative contour in its window is holomorphic**: if the contour family of
`e^{i𝒜} V` at the block center of `y` has relative diameter `< 1/40` about one of its members, the
relative contour is holomorphic in `𝒜` at `𝒜`. -/
theorem analyticAt_contourRatio_of_window
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (A : Form ι n (ι → ZMod (L * N))) (y : ι → ZMod N) (m : ι → ℤ) (Γ₀ : contourFamily m)
    (h : ∀ Γ : contourFamily m, ‖((pathHolonomy (Pi.single · 1)
        (expField (fun l ↦ (A l : Matrix n n ℂ)) * V) (torusBlockCenter L N y) Γ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (((pathHolonomy (Pi.single · 1)
        (expField (fun l ↦ (A l : Matrix n n ℂ)) * V) (torusBlockCenter L N y) Γ₀)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) :
    AnalyticAt ℂ (fun A ↦ contourRatio L N V A y m) A := by
  have he : AnalyticAt ℂ (fun A : Form ι n (ι → ZMod (L * N)) ↦
      fun l ↦ (A l : Matrix n n ℂ)) A := by
    refine analyticAt_pi_iff.2 fun l ↦ ?_
    exact ((tracelessSubmodule n).subtypeL.analyticAt _).comp
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) l).analyticAt A)
  have hm := (@analyticAt_complexContourMean_expField_mul_of_window
    (ι → ZMod (L * N)) ι (Matrix n n ℂ) _ _ _ _ Matrix.instCStarAlgebra _
    (Pi.single · 1) V (torusBlockCenter L N y) m _ Γ₀ h).comp he
  exact hm.mul analyticAt_const

/-- **The gauge action on a field-smallness set** (II-41-79, holomorphy of `Ψ^G`): if the links of
the reference field `V` and their inverses are within `δ` of `1` and the eliminated fluctuation
`g 𝖢_V B` has sup norm at most `ρ`, with `(e^ρ (1 + δ))^{2dL} < 41/40`, the gauge action is
holomorphic at `B`. -/
theorem analyticAt_gaugeActionOn_of_norm_le
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hV : ∀ l, ‖(V l : Matrix n n ℂ) - 1‖ ≤ δ ∧ ‖(↑(V l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hδρ : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * L)) < 41 / 40)
    (t : ℝ) (S : Finset (ι → ZMod N)) (B : NonpivotField ι n L N)
    (hB : ∀ l, ‖((potentialCoupling t • pivotElimination L N V B) l : Matrix n n ℂ)‖ ≤ ρ) :
    AnalyticAt ℂ (gaugeActionOn L N V t S) B := by
  unfold gaugeActionOn
  refine Finset.analyticAt_fun_sum _ fun y hy ↦
    Finset.analyticAt_fun_sum _ fun m hm ↦ analyticAt_const.sub (analyticAt_const.mul ?_)
  apply (traceCLM n).analyticAt _ |>.comp
  have hm' : m ∈ blockOffsets L := (Finset.mem_erase.1 hm).2
  let Γ₀ : contourFamily m :=
    ⟨axialWord (Finset.univ : Finset ι).toList m, axialWord_mem_contourFamily m⟩
  have hlin : AnalyticAt ℂ (fun B : NonpivotField ι n L N ↦
      potentialCoupling t • pivotElimination L N V B) B :=
    (pivotElimination (ι := ι) (n := n) L N V).analyticAt B |>.fun_const_smul
  exact (analyticAt_contourRatio_of_window V _ y m Γ₀ fun Γ ↦
    norm_pathHolonomy_mul_inv_sub_one_lt_of_norm_le (Pi.single · 1) hδ hρ hV hB hδρ hm'
      (torusBlockCenter L N y) Γ Γ₀).comp
    (f := fun B : NonpivotField ι n L N ↦ potentialCoupling t • pivotElimination L N V B) hlin

variable [Fintype κ]

/-- **Holomorphy of the actual gauge potential on a field-smallness set** (II-41-79 for `𝕍^G`):
at a step block field within `δ` of `1`, the gauge potential is holomorphic on every set of scalar
coordinates containing `0` on which the eliminated fluctuation `g 𝖢_V B` has sup norm at most
`ρ`, `(e^ρ (1 + δ))^{2dL} < 41/40`. -/
theorem analyticOnNhd_gaugePotential_of_norm_le (D : ConstructionData ι n) [NeZero D.L]
    (N K k : ℕ) [NeZero N] (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hV : ∀ l, ‖(stepBlockField n D.L N K k P l : Matrix n n ℂ) - 1‖ ≤ δ ∧
      ‖(↑(stepBlockField n D.L N K k P l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hδρ : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * D.L)) < 41 / 40)
    {U : Set (NonpivotCoord κ D N K k Y → ℂ)} (h0 : 0 ∈ U)
    (hU : ∀ B ∈ U, ∀ l, ‖((potentialCoupling t • pivotElimination D.L _
      (stepBlockField n D.L N K k P) (coordinateField D N K k b Y B)) l : Matrix n n ℂ)‖ ≤ ρ) :
    AnalyticOnNhd ℂ (gaugePotential D N K k t b Y P) U := by
  have hf : AnalyticOnNhd ℂ (fun B ↦ gaugeActionOn D.L _
      (stepBlockField n D.L N K k P) t (coarseSitesOf D.L N K D.M k Y)
      (coordinateField D N K k b Y B)) U := fun B hB ↦
    (analyticAt_gaugeActionOn_of_norm_le _ hδ hρ hV hδρ t _ _ (hU B hB)).comp
      ((coordinateField D N K k b Y).analyticAt B)
  change AnalyticOnNhd ℂ (fun B ↦ gaugePotential D N K k t b Y P B) U
  simp_rw [gaugePotential_eq]
  exact fun B hB ↦ analyticAt_const.mul (analyticAt_taylorRemainderThree (hf 0 h0) (hf B hB))

/-- **Reduction of the holomorphy clause of II-41-79 at positive height** (L39103–39125) with the
contour-mean premise discharged by explicit smallness: if the Jacobian potential is holomorphic on
`U` (premise (J)), the step block field at `P` is within `δ` of `1`, the eliminated fluctuation is
at most `ρ` on `U` with `(e^ρ (1 + δ))^{2dL} < 41/40`, and the constructed shift is holomorphic at
its Boolean reads on `U` (premise (A)), then `𝕍^int = 𝕍^J + 𝕍^G + τ 𝕍^A` is holomorphic on `U`. -/
theorem analyticOnNhd_interactionPotentialAt_succ_of_norm_le (D : ConstructionData ι n)
    [NeZero D.L] (N K k : ℕ) [NeZero N] (t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M (k + 1))
    (P : Triple ι n (BareSite ι D.L N K))
    {U : Set (NonpivotCoord κ D N K (k + 1) Y → ℂ)} (h0 : 0 ∈ U)
    (hJac : AnalyticOnNhd ℂ (jacobianPotential D N K (k + 1) t b Y P) U)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hV : ∀ l, ‖(stepBlockField n D.L N K (k + 1) P l : Matrix n n ℂ) - 1‖ ≤ δ ∧
      ‖(↑(stepBlockField n D.L N K (k + 1) P l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hδρ : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * D.L)) < 41 / 40)
    (hU : ∀ B ∈ U, ∀ l, ‖((potentialCoupling t • pivotElimination D.L _
      (stepBlockField n D.L N K (k + 1) P) (coordinateField D N K (k + 1) b Y B)) l :
        Matrix n n ℂ)‖ ≤ ρ)
    (hshift : ∀ W ⊆ Y, AnalyticOnNhd ℂ (fun B ↦
      (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B)
        (Set.indicator (↑W) 1)).1) U) :
    AnalyticOnNhd ℂ (interactionPotentialAt D N K (k + 1) t τ b
      (actualShift D N K (k + 1)) Y P) U := fun B hB ↦
  ((hJac B hB).add (analyticOnNhd_gaugePotential_of_norm_le D N K (k + 1) t b Y P hδ hρ hV hδρ
    h0 hU B hB)).add
    (analyticAt_const.mul
      (analyticOnNhd_actionPotentialAt_succ_of_actualShift D N K k t b Y P h0 hshift B hB))

end Gauge

end LatticeGauge.LargeField
