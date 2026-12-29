/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ActionAnalytic
public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit

/-!
# Holomorphy of the Jacobian potential

YM3_main.tex @5d883a6, II-41-79 (L39103–39136) and its proof (L39138–39221): "All displayed
functions are jointly holomorphic on the larger ball". For the Jacobian potential `𝕍^J`
(II-41-37, L39059–39066) the displayed functions are the pivot data `β_c(P, 𝒜)`, `𝖩𝖻_c(P, 𝒜)`
(II-41-33/34), the entire function `σ₁` and the series logarithms at `1`.

* `analyticAt_sigmaOne`: `σ₁(w) = (∑_n (-w)^n/(2n+1)!)²` is entire (L39041–39043).
* `analyticAt_pivotJacobianCorrection`: where the pivot correction `𝖣_V` (II-41-53) is analytic,
  so is `𝖭_V(B₀) = H_V ∂_{B₀(b₀(c))} 𝖣_V(B₀)` (II-41-54): the partial derivative is
  `proj_c ∘ D𝖣_V(B₀) ∘ ι_{b₀(c)}`.
* `analyticAt_pivotValue`, `analyticAt_pivotJacobian`: the pivot value and Jacobian of
  II-41-33/34 are analytic in `𝒜` wherever `𝖣_V` is analytic at `𝖢_V 𝒜_c`.
* `analyticAt_jacobianPotentialOn`, `analyticOnNhd_jacobianPotential`: `𝕍^J` is analytic at every
  field at which `𝖣_V` is analytic at the reads `𝖢_V 𝒜_c` and the three logarithms are in their
  series discs (`‖𝖩𝖻_c‖ < 1`, `|σ₁ - 1| < 1`).
* `analyticOnNhd_interactionPotentialAt_succ`: the holomorphy clause of II-41-79 at positive
  height for `𝕍^int = 𝕍^J + 𝕍^G + τ 𝕍^A` at the constructed shift, reduced to the three premises
  (Jacobian reads, gauge contour nondegeneracy, shift holomorphy at the Boolean reads).

Not proved here (YM3-STEP-PROGRAMME): the holomorphy of `𝖣_V` on the source domain (the
contraction II-41-43 with the pivot estimates II-41-53/54) and the log-disc bounds
(eq:potential-pivot-bounds, L39150–39158) on the cutoff polydisc.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open NormedSpace

namespace LatticeGauge.LargeField

/-- **`σ₁` is entire** (L39041–39043): the series `∑_n (-w)^n/(2n+1)!` is dominated on the ball
of radius `R` by `∑_n Rⁿ/n!`, so it is analytic there (`analyticOnNhd_tsum_of_summable`). -/
theorem analyticAt_sigmaOne (w : ℂ) : AnalyticAt ℂ sigmaOne w := by
  have hS : AnalyticOnNhd ℂ (fun u : ℂ ↦ ∑' q : ℕ, sigmaOneSeries u q)
      (Metric.ball 0 (‖w‖ + 1)) := by
    refine analyticOnNhd_tsum_of_summable (b := fun q ↦ (‖w‖ + 1) ^ q / q.factorial)
      Metric.isOpen_ball (fun q u _ ↦ ?_) (Real.summable_pow_div_factorial _) (fun q u hu ↦ ?_)
    · change AnalyticAt ℂ (fun u : ℂ ↦ (-u) ^ q / ((2 * q + 1).factorial : ℂ)) u
      exact (analyticAt_id.neg.pow q).div_const
    · rw [mem_ball_zero_iff] at hu
      simp only [sigmaOneSeries, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hu.le q)
        (by exact_mod_cast Nat.factorial_pos q)
        (by exact_mod_cast Nat.factorial_le (by omega))
  change AnalyticAt ℂ (fun w ↦ (∑' q : ℕ, sigmaOneSeries w q) ^ 2) w
  exact (hS w (by simp)).pow 2

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The pivot Jacobian correction is analytic where the pivot correction is** (II-41-54,
L38899–38901): near `B₀` the partial derivative of `X ↦ 𝖣_V(B₀[b₀(c) ↦ X])(c)` at `B₀(b₀(c))` is
`proj_c ∘ D𝖣_V(B₀) ∘ ι_{b₀(c)}`, and `B₀ ↦ D𝖣_V(B₀)` is analytic. -/
theorem analyticAt_pivotJacobianCorrection
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (c : LatticeLink (ι → ZMod N) ι)
    {B₀ : Form ι n (ι → ZMod (L * N))} (h : AnalyticAt ℂ (pivotCorrection L N V) B₀) :
    AnalyticAt ℂ (fun B ↦ pivotJacobianCorrection L N V B c) B₀ := by
  have hA := (((ContinuousLinearMap.compL ℂ (tracelessSubmodule n) (Form ι n (ι → ZMod N))
      (tracelessSubmodule n) ((pivotInverse L N V c).comp (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) c))).comp
      (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ)
        (Form ι n (ι → ZMod N)) (ContinuousLinearMap.pi (Pi.single (pivotLink L N c)
          (ContinuousLinearMap.id ℂ (tracelessSubmodule n)))))).analyticAt (𝕜 := ℂ)
            (E := Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N))
            (F := tracelessSubmodule n →L[ℂ] tracelessSubmodule n)
            (fderiv ℂ (pivotCorrection L N V) B₀)).comp h.fderiv
  refine hA.congr ?_
  filter_upwards [h.eventually_analyticAt] with B hB
  have h1 := hasFDerivAt_update (𝕜 := ℂ) B (i := pivotLink L N c) (B (pivotLink L N c))
  have h2 : HasFDerivAt (pivotCorrection L N V) (fderiv ℂ (pivotCorrection L N V) B)
      (Function.update B (pivotLink L N c) (B (pivotLink L N c))) := by
    rw [Function.update_eq_self]
    exact hB.differentiableAt.hasFDerivAt
  have hu := (hasFDerivAt_apply (𝕜 := ℂ) c _).comp (B (pivotLink L N c))
    (h2.comp (B (pivotLink L N c)) h1)
  have hu' : HasFDerivAt (fun X ↦ pivotCorrection L N V
      (Function.update B (pivotLink L N c) X) c) _ (B (pivotLink L N c)) := hu
  simp only [pivotJacobianCorrection]
  rw [hu'.fderiv]
  rfl

/-- The pivot value `β_c(P, 𝒜)` (II-41-33/34) is analytic at `𝒜` when the pivot correction is
analytic at the read `𝖢_V 𝒜_c`. -/
theorem analyticAt_pivotValue (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) {𝒜 : NonpivotField ι n L N}
    (h : AnalyticAt ℂ (pivotCorrection L N V)
      (pivotElimination L N V (restrictDoubleBlock L N c 𝒜))) :
    AnalyticAt ℂ (fun 𝒜 ↦ pivotValue L N V 𝒜 c) 𝒜 := by
  set E := (pivotElimination L N V).comp (restrictDoubleBlock L N c) with hE
  have hD : AnalyticAt ℂ (fun 𝒜 ↦ pivotCorrection L N V (E 𝒜)) 𝒜 :=
    AnalyticAt.comp (g := pivotCorrection L N V) (f := E) h (E.analyticAt 𝒜)
  have hC : AnalyticAt ℂ (fun 𝒜 ↦ E 𝒜 - pivotRightInverse L N V
      (pivotCorrection L N V (E 𝒜))) 𝒜 :=
    (E.analyticAt 𝒜).sub ((pivotRightInverse L N V).analyticAt _ |>.comp hD)
  exact (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n)
      (pivotLink L N c)).analyticAt _ |>.comp hC

/-- The pivot Jacobian `𝖩𝖻_c(P, 𝒜)` (II-41-33/34) is analytic at `𝒜` when the pivot correction
is analytic at the read `𝖢_V 𝒜_c`. -/
theorem analyticAt_pivotJacobian (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) {𝒜 : NonpivotField ι n L N}
    (h : AnalyticAt ℂ (pivotCorrection L N V)
      (pivotElimination L N V (restrictDoubleBlock L N c 𝒜))) :
    AnalyticAt ℂ (fun 𝒜 ↦ pivotJacobian L N V 𝒜 c) 𝒜 :=
  AnalyticAt.comp (g := fun B ↦ pivotJacobianCorrection L N V B c)
    (f := (pivotElimination L N V).comp (restrictDoubleBlock L N c))
    (analyticAt_pivotJacobianCorrection V c h)
    (((pivotElimination L N V).comp (restrictDoubleBlock L N c)).analyticAt 𝒜)

/-- **`𝕍^J` is analytic where its displayed functions are** (II-41-37; the holomorphy clause of
II-41-79 for the Jacobian potential, L39213–39214): at a nonpivot field `B` at which the pivot
correction `𝖣_V` is analytic at every read `𝖢_V (gB)_c`, `c ∈ Γ`, and the logarithms are in their
series discs (`‖𝖩𝖻_c‖ < 1`, `|σ₁(⟨β_c, β_c⟩) - 1| < 1`, `|σ₁(⟨gB(b), gB(b)⟩) - 1| < 1`), the
Jacobian potential `jacobianPotentialOn` is analytic. -/
theorem analyticAt_jacobianPotentialOn
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (t : ℝ)
    (Γ : Finset (LatticeLink (ι → ZMod N) ι))
    (X : Finset {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N})
    (B : NonpivotField ι n L N)
    (hD : ∀ c ∈ Γ, AnalyticAt ℂ (pivotCorrection L N V)
      (pivotElimination L N V (restrictDoubleBlock L N c (potentialCoupling t • B))))
    (hJ : ∀ c ∈ Γ, ‖pivotJacobian L N V (potentialCoupling t • B) c‖ < 1)
    (hβ : ∀ c ∈ Γ, ‖sigmaOne (colourPairing n
      (pivotValue L N V (potentialCoupling t • B) c : Matrix n n ℂ)
      (pivotValue L N V (potentialCoupling t • B) c : Matrix n n ℂ)) - 1‖ < 1)
    (hb : ∀ b ∈ X, ‖sigmaOne (colourPairing n (potentialCoupling t • (B b : Matrix n n ℂ))
      (potentialCoupling t • (B b : Matrix n n ℂ))) - 1‖ < 1) :
    AnalyticAt ℂ (jacobianPotentialOn L N V t Γ X) B := by
  have hg : AnalyticAt ℂ (fun B : NonpivotField ι n L N ↦ potentialCoupling t • B) B :=
    (analyticAt_id : AnalyticAt ℂ (fun B : NonpivotField ι n L N ↦ B) B).fun_const_smul
  have hpair : ∀ f : NonpivotField ι n L N → Matrix n n ℂ, AnalyticAt ℂ f B →
      AnalyticAt ℂ (fun B ↦ colourPairing n (f B) (f B)) B := fun f hf ↦ by
    simp only [colourPairing_apply]
    exact analyticAt_const.mul ((traceCLM n).analyticAt _ |>.comp (hf.mul hf))
  have hlogσ : ∀ f : NonpivotField ι n L N → Matrix n n ℂ, AnalyticAt ℂ f B →
      ‖sigmaOne (colourPairing n (f B) (f B)) - 1‖ < 1 →
      AnalyticAt ℂ (fun B ↦ seriesLog ℂ (sigmaOne (colourPairing n (f B) (f B)))) B :=
    fun f hf h1 ↦ by
      have hl := analyticOnNhd_seriesLog ℂ (𝔸 := ℂ) _
        (by rw [Metric.mem_ball, dist_eq_norm]; exact h1)
      exact AnalyticAt.comp (g := seriesLog ℂ)
        (f := fun B ↦ sigmaOne (colourPairing n (f B) (f B))) hl
        (AnalyticAt.comp (g := sigmaOne) (f := fun B ↦ colourPairing n (f B) (f B))
          (analyticAt_sigmaOne _) (hpair f hf))
  unfold jacobianPotentialOn
  refine (Finset.analyticAt_fun_sum _ fun c hc ↦ ?_).add
    (Finset.analyticAt_fun_sum _ fun b' hb' ↦ ?_)
  · refine AnalyticAt.add ?_ ?_
    · have hJac : AnalyticAt ℂ (fun B ↦ pivotJacobian L N V (potentialCoupling t • B) c) B :=
        AnalyticAt.comp (g := fun 𝒜 ↦ pivotJacobian L N V 𝒜 c)
          (f := fun B ↦ potentialCoupling t • B) (analyticAt_pivotJacobian V c (hD c hc)) hg
      have hlog : AnalyticAt ℂ (fun B ↦ seriesLog ℂ
          (1 - pivotJacobian L N V (potentialCoupling t • B) c)) B :=
        AnalyticAt.comp (g := seriesLog ℂ)
          (f := fun B ↦ 1 - pivotJacobian L N V (potentialCoupling t • B) c)
          (analyticOnNhd_seriesLog ℂ _ (by
            rw [Metric.mem_ball, dist_eq_norm]
            have he : (1 - pivotJacobian L N V (potentialCoupling t • B) c) - 1 =
                -pivotJacobian L N V (potentialCoupling t • B) c := by abel
            rw [he]
            exact (ContinuousLinearMap.opNorm_neg _).trans_lt
              (hJ c hc))) (analyticAt_const.sub hJac)
      exact (LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (tracelessSubmodule n)).comp
        (ContinuousLinearMap.coeLM ℂ))).analyticAt _ |>.comp hlog
    · exact hlogσ _ (((tracelessSubmodule n).subtypeL.analyticAt _).comp
        (AnalyticAt.comp (g := fun 𝒜 ↦ pivotValue L N V 𝒜 c)
          (f := fun B ↦ potentialCoupling t • B) (analyticAt_pivotValue V c (hD c hc)) hg))
        (hβ c hc)
  · have hB : AnalyticAt ℂ (fun B : NonpivotField ι n L N ↦ (B b' : Matrix n n ℂ)) B :=
      ((tracelessSubmodule n).subtypeL.analyticAt _).comp
        ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N} ↦
            tracelessSubmodule n) b').analyticAt B)
    exact hlogσ _ hB.fun_const_smul (hb b' hb')

section Step

open Finset

variable {κ : Type*} [Fintype κ]

/-- **`𝕍^J(Y; P, ·)` at the step** (II-41-37 at the tower step `k → k + 1`): analytic on every set
`U` of scalar coordinates on which the pivot correction of the step block field is analytic at
the reads and the logarithms of II-41-37 stay in their series discs. -/
theorem analyticOnNhd_jacobianPotential (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    {U : Set (NonpivotCoord κ D N K k Y → ℂ)}
    (hD : ∀ B ∈ U, ∀ c ∈ univ.filter fun c ↦ coarseLinkCubes D.L N K D.M k c = Y,
      AnalyticAt ℂ (pivotCorrection D.L _ (stepBlockField n D.L N K k P))
        (pivotElimination D.L _ (stepBlockField n D.L N K k P) (restrictDoubleBlock D.L _ c
          (potentialCoupling t • coordinateField D N K k b Y B))))
    (hJ : ∀ B ∈ U, ∀ c ∈ univ.filter fun c ↦ coarseLinkCubes D.L N K D.M k c = Y,
      ‖pivotJacobian D.L _ (stepBlockField n D.L N K k P)
        (potentialCoupling t • coordinateField D N K k b Y B) c‖ < 1)
    (hβ : ∀ B ∈ U, ∀ c ∈ univ.filter fun c ↦ coarseLinkCubes D.L N K D.M k c = Y,
      ‖sigmaOne (colourPairing n
        (pivotValue D.L _ (stepBlockField n D.L N K k P)
          (potentialCoupling t • coordinateField D N K k b Y B) c : Matrix n n ℂ)
        (pivotValue D.L _ (stepBlockField n D.L N K k P)
          (potentialCoupling t • coordinateField D N K k b Y B) c : Matrix n n ℂ)) - 1‖ < 1)
    (hb : ∀ B ∈ U, ∀ l ∈ univ.filter fun l ↦ linkCubes D.L N K D.M k (castLink _ _ l.1) = Y,
      ‖sigmaOne (colourPairing n
        (potentialCoupling t • (coordinateField D N K k b Y B l : Matrix n n ℂ))
        (potentialCoupling t • (coordinateField D N K k b Y B l : Matrix n n ℂ))) - 1‖ < 1) :
    AnalyticOnNhd ℂ (jacobianPotential D N K k t b Y P) U := fun B hB ↦
  (analyticAt_jacobianPotentialOn _ t _ _ _ (hD B hB) (hJ B hB) (hβ B hB) (hb B hB)).comp
    ((coordinateField D N K k b Y).analyticAt B)

/-- **The holomorphy clause of II-41-79 at positive height, reduced** (L39125–39127, at the
constructed shift): the interaction potential `𝕍^int = 𝕍^J + 𝕍^G + τ 𝕍^A` (II-41-42) of the step
`k + 1 → k + 2` is analytic on every set `U ∋ 0` of scalar coordinates on which (J) the pivot
correction is analytic at the reads with the logarithms in their discs, (G) the contour families
of the gauge action are nondegenerate (`analyticOnNhd_gaugePotential`), and (A) the constructed
shift is analytic at its Boolean reads (`analyticOnNhd_actionPotentialAt_succ_of_actualShift`).
These three premises are the owed source estimates (II-41-43/53/54, the contour-mean domain,
I-88-110 holomorphy); the cutoff polydisc of II-41-79 is one such `U` once they are proved. -/
theorem analyticOnNhd_interactionPotentialAt_succ (D : ConstructionData ι n) [NeZero D.L]
    (N K k : ℕ) [NeZero N] (t : ℝ) (τ : ℂ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M (k + 1)) (P : Triple ι n (BareSite ι D.L N K))
    {U : Set (NonpivotCoord κ D N K (k + 1) Y → ℂ)} (h0 : 0 ∈ U)
    (hJac : AnalyticOnNhd ℂ (jacobianPotential D N K (k + 1) t b Y P) U)
    (hG : ∀ B ∈ U, ∀ y ∈ coarseSitesOf D.L N K D.M (k + 1) Y,
      ∀ m ∈ (blockOffsets D.L : Finset (ι → ℤ)).erase 0,
      ∃ (r : ℝ) (H : contourFamily m → Matrix n n ℂ) (W : Matrix n n ℂ),
        IsNondegenerateLieExpBarycenter ℂ (⊤ : Submodule ℂ (Matrix n n ℂ)) r
          (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1)
            (expField (fun l ↦ ((potentialCoupling t • pivotElimination D.L _
              (stepBlockField n D.L N K (k + 1) P) (coordinateField D N K (k + 1) b Y B)) l :
                Matrix n n ℂ)) * stepBlockField n D.L N K (k + 1) P)
                  (torusBlockCenter D.L _ y) Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) H W)
    (hshift : ∀ W ⊆ Y, AnalyticOnNhd ℂ (fun B ↦
      (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B)
        (Set.indicator (↑W) 1)).1) U) :
    AnalyticOnNhd ℂ (interactionPotentialAt D N K (k + 1) t τ b
      (actualShift D N K (k + 1)) Y P) U := fun B hB ↦
  ((hJac B hB).add (analyticOnNhd_gaugePotential D N K (k + 1) t b Y P h0 hG B hB)).add
    (analyticAt_const.mul
      (analyticOnNhd_actionPotentialAt_succ_of_actualShift D N K k t b Y P h0 hshift B hB))

end Step

end LatticeGauge.LargeField
