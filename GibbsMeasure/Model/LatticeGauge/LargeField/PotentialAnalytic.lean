/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ActionPotential
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexAnalytic
public import GibbsMeasure.Mathlib.Analysis.Analytic.TaylorRemainderRadius

/-!
# Analyticity and Taylor subtraction for the YM3 potentials

The radial Taylor subtraction in YM3_main.tex @5d883a6, L39041–39045, is the native
Fréchet Taylor polynomial. It preserves analyticity and removes degrees zero through two.
The estimates and source-domain admission of II-41-79 are separate from this identity.
-/

@[expose] public section

noncomputable section

open Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ}

/-- The radial subtraction of YM3 L39043–39045 is its Fréchet Taylor polynomial. -/
theorem taylorRemainderThree_eq_sub_sum (h0 : AnalyticAt ℂ f 0) (B : E) :
    taylorRemainderThree f B = f B - ∑ q ∈ range 3,
      ((q.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ q f 0 (fun _ ↦ B) := by
  obtain ⟨r, hr, hf⟩ := h0.exists_ball_analyticOnNhd
  simp only [taylorRemainderThree,
    iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball (Metric.mem_ball_self hr) hf]

/-- Taylor subtraction preserves analyticity wherever the original function is analytic.
Only the germ at zero is used to identify the subtracted polynomial. -/
theorem analyticAt_taylorRemainderThree (h0 : AnalyticAt ℂ f 0) {B : E}
    (hB : AnalyticAt ℂ f B) : AnalyticAt ℂ (taylorRemainderThree f) B := by
  have heq : taylorRemainderThree f = fun B ↦ f B - ∑ q ∈ range 3,
      ((q.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ q f 0 (fun _ ↦ B) :=
    funext (taylorRemainderThree_eq_sub_sum h0)
  rw [heq]
  refine hB.sub (Finset.analyticAt_fun_sum _ fun q _ ↦ analyticAt_const.mul ?_)
  exact (iteratedFDeriv ℂ q f 0).analyticAt.comp
    (analyticAt_pi_iff.2 fun _ ↦ analyticAt_id)

/-- On each complex ray, the subtraction is the usual one-variable Taylor polynomial. -/
theorem taylorRemainderThree_smul (h0 : AnalyticAt ℂ f 0) (B : E) (z : ℂ) :
    taylorRemainderThree f (z • B) = f (z • B) - ∑ q ∈ range 3,
      ((q.factorial : ℂ))⁻¹ * z ^ q * iteratedDeriv q (fun w : ℂ ↦ f (w • B)) 0 := by
  obtain ⟨r, hr, hf⟩ := h0.exists_ball_analyticOnNhd
  rw [taylorRemainderThree_eq_sub_sum h0]
  congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  rw [iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball
    (Metric.mem_ball_self hr) hf]
  rw [show (fun _ : Fin q ↦ z • B) = fun i ↦ z • (fun _ : Fin q ↦ B) i from rfl,
    ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- The third-order remainder has vanishing derivatives of orders zero, one and two
on every complex ray (YM3 L39093–39096). -/
theorem iteratedDeriv_taylorRemainderThree_smul_zero (h0 : AnalyticAt ℂ f 0)
    (B : E) {q : ℕ} (hq : q < 3) :
    iteratedDeriv q (fun z : ℂ ↦ taylorRemainderThree f (z • B)) 0 = 0 := by
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ f (z • B)) 0 := by
    exact h0.comp_of_eq ((ContinuousLinearMap.toSpanSingleton ℂ B).analyticAt 0)
      (zero_smul ℂ B)
  simp_rw [taylorRemainderThree_smul h0]
  rw [iteratedDeriv_fun_sub hf.contDiffAt (by fun_prop)]
  rw [iteratedDeriv_fun_sum (fun _ _ ↦ by fun_prop)]
  simp_rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero]
  rw [sum_eq_single q]
  · simp [Nat.factorial_ne_zero]
  · intro i _ hi
    simp [hi.symm]
  · exact fun h ↦ (h (mem_range.2 hq)).elim

/-- The existing Cauchy bound applies to the source's radial remainder, with its exact
geometric-tail factor and without a dimension-dependent constant. -/
theorem norm_taylorRemainderThree_le {R M ρ : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hM : ∀ z ∈ Metric.ball (0 : E) R, ‖f z‖ ≤ M) (hρR : ρ < R)
    {B : E} (hB : ‖B‖ < ρ) :
    ‖taylorRemainderThree f B‖ ≤ M * (‖B‖ / ρ) ^ 3 / (1 - ‖B‖ / ρ) := by
  have hR : 0 < R := (norm_nonneg B).trans_lt (hB.trans hρR)
  rw [taylorRemainderThree_eq_sub_sum (hf 0 (Metric.mem_ball_self hR))]
  exact norm_sub_sum_iteratedFDeriv_le_of_ball hf hM hρR hB 3

/-- The exact half-ball estimate used in the proof of II-41-79 (L39208–39214),
including equality at the half radius. The bound uses the open ball only. -/
theorem norm_taylorRemainderThree_le_of_half_ball {R M : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hM : ∀ z ∈ Metric.ball (0 : E) R, ‖f z‖ ≤ M) (hR : 0 < R)
    {B : E} (hB : ‖B‖ ≤ R / 2) :
    ‖taylorRemainderThree f B‖ ≤ 2 * M * (‖B‖ / R) ^ 3 := by
  rw [taylorRemainderThree_eq_sub_sum (hf 0 (Metric.mem_ball_self hR))]
  exact norm_sub_sum_iteratedFDeriv_le_of_half_ball hf hM hR hB 3

end Taylor

section Gauge

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- A relative contour is analytic at every fluctuation whose actual contour family
has a nondegenerate mean. The reference inverse is fixed, so no inverse-domain
premise is needed for this analyticity statement. -/
theorem analyticAt_contourRatio
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (A : Form ι n (ι → ZMod (L * N))) (y : ι → ZMod N) (m : ι → ℤ)
    {r : ℝ} {H : contourFamily m → Matrix n n ℂ} {W : Matrix n n ℂ}
    (h : IsNondegenerateLieExpBarycenter ℂ (⊤ : Submodule ℂ (Matrix n n ℂ)) r
      (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1)
        (expField (fun l ↦ (A l : Matrix n n ℂ)) * V)
        (torusBlockCenter L N y) Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) H W) :
    AnalyticAt ℂ (fun A ↦ contourRatio L N V A y m) A := by
  have he : AnalyticAt ℂ (fun A : Form ι n (ι → ZMod (L * N)) ↦
      fun l ↦ (A l : Matrix n n ℂ)) A := by
    refine analyticAt_pi_iff.2 fun l ↦ ?_
    exact ((tracelessSubmodule n).subtypeL.analyticAt _).comp
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) l).analyticAt A)
  have hm := (@analyticAt_complexContourMean_expField_mul
    (ι → ZMod (L * N)) ι (Matrix n n ℂ) _ _ _ _ Matrix.instCStarAlgebra _
    (Pi.single · 1) V (torusBlockCenter L N y) m _ (r := r) (H := H) (W := W) h).comp he
  exact hm.mul analyticAt_const

/-- The gauge action is analytic when the finitely many contour means it reads
are nondegenerate, at arbitrary complex reference fields and fluctuations. This
does not assert that the source's whole cutoff polydisc satisfies that premise. -/
theorem analyticAt_gaugeActionOn
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (t : ℝ) (S : Finset (ι → ZMod N)) (B : NonpivotField ι n L N)
    (h : ∀ y ∈ S, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)).erase 0,
      ∃ (r : ℝ) (H : contourFamily m → Matrix n n ℂ) (W : Matrix n n ℂ),
        IsNondegenerateLieExpBarycenter ℂ (⊤ : Submodule ℂ (Matrix n n ℂ)) r
          (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1)
            (expField (fun l ↦ ((potentialCoupling t • pivotElimination L N V B) l :
              Matrix n n ℂ)) * V) (torusBlockCenter L N y) Γ : (Matrix n n ℂ)ˣ) :
                Matrix n n ℂ)) H W) :
    AnalyticAt ℂ (gaugeActionOn L N V t S) B := by
  unfold gaugeActionOn
  refine Finset.analyticAt_fun_sum _ fun y hy ↦
    Finset.analyticAt_fun_sum _ fun m hm ↦ analyticAt_const.sub (analyticAt_const.mul ?_)
  apply (traceCLM n).analyticAt _ |>.comp
  obtain ⟨r, H, W, hmean⟩ := h y hy m hm
  have hlin : AnalyticAt ℂ (fun B : NonpivotField ι n L N ↦
      potentialCoupling t • pivotElimination L N V B) B :=
    (pivotElimination (ι := ι) (n := n) L N V).analyticAt B |>.fun_const_smul
  exact (analyticAt_contourRatio V _ y m hmean).comp
    (f := fun B : NonpivotField ι n L N ↦ potentialCoupling t • pivotElimination L N V B) hlin

/-- The relative contour is analytic at zero fluctuation at the vacuum background.
The mean is admitted by constant-family nondegeneracy, not by totality. -/
theorem analyticAt_contourRatio_vacuum_zero (y : ι → ZMod N) (m : ι → ℤ) :
    AnalyticAt ℂ (fun A : Form ι n (ι → ZMod (L * N)) ↦
      contourRatio L N 1 A y m) 0 := by
  have he : AnalyticAt ℂ (fun A : Form ι n (ι → ZMod (L * N)) ↦
      fun l ↦ (A l : Matrix n n ℂ)) 0 := by
    refine analyticAt_pi_iff.2 fun l ↦ ?_
    exact ((tracelessSubmodule n).subtypeL.analyticAt _).comp
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) l).analyticAt 0)
  have hm := (@analyticAt_complexContourMean_expField_zero
    (ι → ZMod (L * N)) ι (Matrix n n ℂ) _ _ _ _ Matrix.instCStarAlgebra _ _
    (Pi.single · 1) (torusBlockCenter L N y) m).comp_of_eq he (by ext; simp)
  convert hm using 1
  funext A
  simp only [contourRatio, Pi.one_apply, mul_one, complexContourMean_one,
    Ring.inverse_one, Function.comp_apply]
  rfl

/-- The actual gauge action is analytic at zero at the vacuum, at every torus size. -/
theorem analyticAt_gaugeActionOn_vacuum_zero (t : ℝ) (S : Finset (ι → ZMod N)) :
    AnalyticAt ℂ (gaugeActionOn L N (1 : LatticeLink (ι → ZMod (L * N)) ι →
      (Matrix n n ℂ)ˣ) t S) 0 := by
  unfold gaugeActionOn
  refine Finset.analyticAt_fun_sum _ fun y _ ↦
    Finset.analyticAt_fun_sum _ fun m _ ↦ analyticAt_const.sub (analyticAt_const.mul ?_)
  apply (traceCLM n).analyticAt _ |>.comp
  have hlin : AnalyticAt ℂ (fun B : NonpivotField ι n L N ↦
      potentialCoupling t • pivotElimination L N 1 B) 0 :=
    (pivotElimination (ι := ι) (n := n) L N 1).analyticAt 0 |>.fun_const_smul
  exact (analyticAt_contourRatio_vacuum_zero (n := n) y m).comp_of_eq hlin (by simp)

/-- Taylor subtraction preserves the proved vacuum germ of the gauge potential. -/
theorem analyticAt_gaugePotentialOn_vacuum_zero (t : ℝ) (S : Finset (ι → ZMod N)) :
    AnalyticAt ℂ (gaugePotentialOn L N (1 : LatticeLink (ι → ZMod (L * N)) ι →
      (Matrix n n ℂ)ˣ) t S) 0 := by
  exact analyticAt_const.mul (analyticAt_taylorRemainderThree
    (analyticAt_gaugeActionOn_vacuum_zero t S) (analyticAt_gaugeActionOn_vacuum_zero t S))

variable [Fintype κ]

/-- Nondegeneracy at every contour read gives holomorphy of the actual gauge
potential on the whole indicated set of scalar coordinates, at every height.
Admission of the source cutoff polydisc into this set is a separate estimate. -/
theorem analyticOnNhd_gaugePotential (D : ConstructionData ι n) [NeZero D.L]
    (N K k : ℕ) [NeZero N] (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    {U : Set (NonpivotCoord κ D N K k Y → ℂ)} (h0 : 0 ∈ U)
    (h : ∀ B ∈ U, ∀ y ∈ coarseSitesOf D.L N K D.M k Y,
      ∀ m ∈ (blockOffsets D.L : Finset (ι → ℤ)).erase 0,
      ∃ (r : ℝ) (H : contourFamily m → Matrix n n ℂ) (W : Matrix n n ℂ),
        IsNondegenerateLieExpBarycenter ℂ (⊤ : Submodule ℂ (Matrix n n ℂ)) r
          (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1)
            (expField (fun l ↦ ((potentialCoupling t • pivotElimination D.L _
              (stepBlockField n D.L N K k P) (coordinateField D N K k b Y B)) l :
                Matrix n n ℂ)) * stepBlockField n D.L N K k P)
                  (torusBlockCenter D.L _ y) Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) H W) :
    AnalyticOnNhd ℂ (gaugePotential D N K k t b Y P) U := by
  have hf : AnalyticOnNhd ℂ (fun B ↦ gaugeActionOn D.L _
      (stepBlockField n D.L N K k P) t (coarseSitesOf D.L N K D.M k Y)
      (coordinateField D N K k b Y B)) U := fun B hB ↦
    (analyticAt_gaugeActionOn _ t _ _ (h B hB)).comp
      ((coordinateField D N K k b Y).analyticAt B)
  change AnalyticOnNhd ℂ (fun B ↦ gaugePotential D N K k t b Y P B) U
  simp_rw [gaugePotential_eq]
  exact fun B hB ↦ analyticAt_const.mul (analyticAt_taylorRemainderThree (hf 0 h0) (hf B hB))

/-- On the constructed tower at the vacuum triple the actual gauge potential is analytic
near zero, at every height. This germ does not assert II-41-79's full cutoff domain. -/
theorem analyticAt_gaugePotential_vacuum_zero (D : ConstructionData ι n) [NeZero D.L]
    (N K k : ℕ) [NeZero N] (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k) :
    AnalyticAt ℂ (gaugePotential D N K k t b Y (1, 0, 0)) 0 := by
  have hV : stepBlockField (ι := ι) n D.L N K k (1, 0, 0) = 1 := by
    rw [stepBlockField, levelBlockField_vacuum]
    rfl
  change AnalyticAt ℂ (fun B ↦ gaugePotentialOn D.L _ (stepBlockField n D.L N K k (1, 0, 0))
    t (coarseSitesOf D.L N K D.M k Y) (coordinateField D N K k b Y B)) 0
  rw [hV]
  exact (analyticAt_gaugePotentialOn_vacuum_zero t _).comp_of_eq
    ((coordinateField D N K k b Y).analyticAt 0) (by simp)

/-- At the actual vacuum, the gauge potential vanishes through degree two along
every complex fluctuation ray, for every height (the vanishing clause of II-41-79
at this background). No response or pivot-contraction premise is used. -/
theorem iteratedDeriv_gaugePotential_vacuum_smul_zero
    (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N] (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (B : NonpivotCoord κ D N K k Y → ℂ) {q : ℕ} (hq : q < 3) :
    iteratedDeriv q (fun z : ℂ ↦ gaugePotential D N K k t b Y (1, 0, 0) (z • B)) 0 = 0 := by
  have hV : stepBlockField (ι := ι) n D.L N K k (1, 0, 0) = 1 := by
    rw [stepBlockField, levelBlockField_vacuum]
    rfl
  have hf : AnalyticAt ℂ (fun B' ↦ gaugeActionOn D.L _
      (1 : LatticeLink (ι → ZMod (D.L * towerSize D.L N (K - (k + 1)))) ι →
        (Matrix n n ℂ)ˣ) t (coarseSitesOf D.L N K D.M k Y)
      (coordinateField D N K k b Y B')) 0 :=
    (analyticAt_gaugeActionOn_vacuum_zero t _).comp_of_eq
      ((coordinateField D N K k b Y).analyticAt 0) (by simp)
  simp_rw [gaugePotential_eq, hV]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_taylorRemainderThree_smul_zero hf B hq,
    mul_zero]

end Gauge

end LatticeGauge.LargeField
