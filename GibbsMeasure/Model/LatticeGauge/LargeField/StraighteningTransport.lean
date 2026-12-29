/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageOf
public import GibbsMeasure.Model.LatticeGauge.LargeField.Straightening
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingAnalytic

/-!
# Straightening over the averaged contour transport

This file identifies the endpoint correction and the one-step double-bar average over
`complexContourTransport` with the existing straightening formulas. CMP 98 (89) and CMP 99b
(3.113) use one contour transport per block offset. At CMP 109 (0.12) that transport is the
averaged contour variable (0.11), so the logarithm follows the contour mean. These are exact
identities with the series logarithm, including both endpoint factors.
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- The logarithmic average over the complex contour transport is the offset sum of
logarithms of relative contour means. The logarithm is outside the contour mean. -/
theorem relativeLogAverageOf_complexContourTransport
    (U V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (z : ι → ZMod N) (log : A → A) :
    relativeLogAverageOf L (MonoidHom.id Aˣ) (complexContourTransport L) U V z log =
      ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        log (complexContourMean (Pi.single · 1) V (torusBlockCenter L N z) q *
          Ring.inverse (complexContourMean (Pi.single · 1) U (torusBlockCenter L N z) q)) := by
  rw [relativeLogAverageOf_eq_sum]
  refine sum_congr rfl fun q hq ↦ congrArg _ (congrArg log ?_)
  simp only [MonoidHom.id_apply, Units.val_mul, ← Ring.inverse_unit]
  rw [coe_complexContourTransport_torusBlockCenter_add L V z hq,
    coe_complexContourTransport_torusBlockCenter_add L U z hq]

namespace LargeField

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponential of the transport logarithmic average is the existing straightening
vertex. This identifies the correction at the source's averaged contour transport exactly. -/
theorem expUnit_relativeLogAverageOf_eq_straighteningVertex
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (L * N))) (y : ι → ZMod N) :
    expUnit (relativeLogAverageOf L (MonoidHom.id (Matrix n n ℂ)ˣ)
      (complexContourTransport L) W (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) y
      (seriesLog ℂ)) = straighteningVertex L N W a y := by
  rw [relativeLogAverageOf_complexContourTransport]
  unfold straighteningVertex straighteningAngle
  congr 1
  simp only [Finset.smul_sum, smul_comm Complex.I, smul_smul]
  simp

/-- The existing one-step straightening is the coordinate of the generic double-bar
average at the averaged contour transport and the complex root average (0.12). -/
theorem straighteningStep_eq_stepNewAverageOf
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (L * N))) (c : LatticeLink (ι → ZMod N) ι) :
    straighteningStep L N W a c =
      toTraceless n ((-Complex.I) • seriesLog ℂ
        ((stepNewAverageOf L (MonoidHom.id (Matrix n n ℂ)ˣ) (complexContourTransport L)
          (complexBlockAverage L N) W (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (seriesLog ℂ)
          (fun _ ↦ [complexContourTransport L]) c *
          (complexBlockAverage L N W c)⁻¹ : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ)) := by
  simp only [stepNewAverageOf, expUnit_relativeLogAverageOf_eq_straighteningVertex,
    straighteningStep, LatticeLink.target]

/-- The source's straightened step is the transported coordinate at its averaged
contour variable, with the existing traceless chart. -/
theorem stepNewCoordOf_complexContourTransport
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    stepNewCoordOf L N (fun x : tracelessSubmodule n ↦ (x : Matrix n n ℂ))
        (toTraceless n) (seriesLog ℂ) (complexBlockAverage L N)
        (fun _ ↦ [complexContourTransport L]) W = straighteningStep L N W := by
  funext a c
  simpa only [stepNewCoordOf, stepNewAverageOf, relativeLogAverageOf,
    Function.comp_def] using
    (straighteningStep_eq_stepNewAverageOf W a c).symm

/-- CMP 98 (90)-(91) at the averaged contour transport, in the existing tower's recursion.
Each corrected step is taken at the next plain background, with both endpoint factors. -/
theorem straightenedIterate_succ_eq_stepNewAverageOf (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + (k + 1))))) :
    straightenedIterate L N m (k + 1) U a =
      straightenedIterate L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
        (fun c ↦ toTraceless n ((-Complex.I) • seriesLog ℂ
          ((stepNewAverageOf L (MonoidHom.id (Matrix n n ℂ)ˣ) (complexContourTransport L)
            (complexBlockAverage L (towerSize L N (m + k))) U
            (expField (fun l ↦ (a l : Matrix n n ℂ)) * U) (seriesLog ℂ)
          (fun _ ↦ [complexContourTransport L]) c *
              (complexBlockAverage L (towerSize L N (m + k)) U c)⁻¹ :
                (Matrix n n ℂ)ˣ) : Matrix n n ℂ))) := by
  change straightenedIterate L N m k _ (straighteningStep L _ U a) = _
  congr 1
  funext c
  exact straighteningStep_eq_stepNewAverageOf U a c

omit [NeZero L] [NeZero N] in
/-- At zero perturbation, the corrected step has precisely the domain of the plain
complex average. The relative contour ratios and the relative corrected bond are `1`. -/
theorem straighteningStepDefined_zero_iff
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) :
    straighteningStepDefined L N W 0 c ↔ W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c := by
  refine ⟨And.left, fun hW ↦ ?_⟩
  have hv (y : ι → ZMod N) : straighteningVertex L N W 0 y = 1 :=
    straighteningVertex_zero_of_isUnit L W y fun q _ ↦
      isUnit_complexContourMean_of_units _ _ _ _
  refine ⟨hW, ?_, ?_, ?_⟩
  · simpa only [expField_zero_form_mul] using hW
  · intro y _ q _
    rw [expField_zero_form_mul,
      Ring.mul_inverse_cancel _ (isUnit_complexContourMean_of_units _ _ _ _)]
    norm_num
  · simp only [hv, expField_zero_form_mul, inv_one, one_mul, mul_one, mul_inv_cancel,
      Units.val_one, sub_self, norm_zero]
    norm_num

omit [NeZero L] [NeZero N] in
/-- At zero perturbation the domain of the existing straightened iterate is exactly
the domain of the existing plain complex iterate, at each determining link. -/
theorem straightenedIterateDefined_zero_iff (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
    straightenedIterateDefined L N m k U 0 c ↔
      complexLevelAverageDefined (Matrix n n ℂ) L N m k U c
  | 0, _, _ => Iff.rfl
  | k + 1, U, c => by
    have h0 : straighteningStep L (towerSize L N (m + k)) U 0 = 0 :=
      funext fun l ↦ straighteningStep_zero L U l
    change ((∀ l ∈ determiningLinks L N m k c,
      straighteningStepDefined L (towerSize L N (m + k)) U 0 l) ∧
        straightenedIterateDefined L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
          (straighteningStep L (towerSize L N (m + k)) U 0) c) ↔ _
    rw [h0, straightenedIterateDefined_zero_iff m k]
    change ((_ ∧ _) ↔ ((∀ l ∈ determiningLinks L N m k c,
      U ∈ complexBlockAverageDomain (Matrix n n ℂ) L (towerSize L N (m + k)) l) ∧ _))
    constructor
    · rintro ⟨hs, hi⟩
      exact ⟨fun l hl ↦ (straighteningStepDefined_zero_iff U l).1 (hs l hl), hi⟩
    · rintro ⟨hs, hi⟩
      exact ⟨fun l hl ↦ (straighteningStepDefined_zero_iff U l).2 (hs l hl), hi⟩

/-- CMP 99b (3.14) at the averaged contour transport. The factor `L^j` divides the
linearisation; the input and output factors of the nonzero perturbation scale cancel.
The domain premise is the existing domain of the plain complex iterate. -/
theorem hasFDerivAt_straightenedIterate_normalized (m j : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ)
    (hU : ∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N m j U c)
    {η : ℝ} (hη : η ≠ 0) :
    HasFDerivAt (fun a : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      (((L : ℝ) ^ j * η)⁻¹ • straightenedIterate L N m j U (η • a)))
      (((L : ℝ) ^ j)⁻¹ • straightenedLinearization L N m j U) 0 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have hf : (fun a : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
        (((L : ℝ) ^ j * η)⁻¹ • straightenedIterate L N m j U (η • a))) = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    have hQ : ((L : ℝ) ^ j)⁻¹ • straightenedLinearization L N m j U = 0 :=
      Subsingleton.elim _ _
    rw [hf, hQ]
    exact hasFDerivAt_const _ _
  have hi := (hasFDerivAt_id (𝕜 := ℂ)
    (0 : Form ι n (ι → ZMod (towerSize L N (m + j))))).fun_const_smul η
  have hdef c : straightenedIterateDefined L N m j U 0 c :=
    (straightenedIterateDefined_zero_iff m j U c).2 (hU c)
  have hs : HasFDerivAt (straightenedIterate L N m j U)
      (straightenedLinearization L N m j U)
      (η • (0 : Form ι n (ι → ZMod (towerSize L N (m + j))))) := by
    simpa using hasFDerivAt_straightenedIterate m j U hdef
  have ho := (hs.comp 0 hi).fun_const_smul (((L : ℝ) ^ j * η)⁻¹)
  have he : (((L : ℝ) ^ j * η)⁻¹ •
      (straightenedLinearization L N m j U).comp
        (η • ContinuousLinearMap.id ℂ (Form ι n (ι → ZMod (towerSize L N (m + j)))))) =
      ((L : ℝ) ^ j)⁻¹ • straightenedLinearization L N m j U := by
    apply ContinuousLinearMap.ext
    intro a
    change (((L : ℝ) ^ j * η)⁻¹ • straightenedLinearization L N m j U (η • a)) =
      ((L : ℝ) ^ j)⁻¹ • straightenedLinearization L N m j U a
    rw [LinearMapClass.map_smul_of_tower, smul_smul]
    congr 1
    field_simp
  rw [he] at ho
  exact ho

omit [NeZero L] [NeZero N] in
/-- CMP 99b (3.15): the `L^{-j}` normalised linearisation composes from the normalised
factors, in the same order as the nonlinear straightened iterate. On the plain tower's
domain these products are derivatives by `hasFDerivAt_straightenedIterate_normalized`. -/
theorem straightenedLinearization_normalized_succ (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ) :
    ((L : ℝ) ^ (k + 1))⁻¹ • straightenedLinearization L N m (k + 1) U =
      (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (complexBlockAverage L (towerSize L N (m + k)) U)).comp
          ((L : ℝ)⁻¹ • fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0) := by
  apply ContinuousLinearMap.ext
  intro a
  change ((L : ℝ) ^ (k + 1))⁻¹ •
      straightenedLinearization L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
        (fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0 a) =
    ((L : ℝ) ^ k)⁻¹ •
      straightenedLinearization L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
        ((L : ℝ)⁻¹ • fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0 a)
  rw [LinearMapClass.map_smul_of_tower, smul_smul, pow_succ, mul_inv]

end LargeField

end LatticeGauge
