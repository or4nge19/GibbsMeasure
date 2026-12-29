/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeDifferential
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningLinearization
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningCovariance
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingTransport

/-!
# Gauge directions of the straightened average

The contour derivative uses the actual averaged contour variable. Its value on a gauge
direction is the endpoint difference transported by that variable, on its printed domain.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- The averaged-contour derivative sends a gauge direction to its transported endpoint
value. The only domain premise is the strict diameter of the actual contour family. -/
theorem contourDerivative_gaugeDirection
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (lam : (ι → ZMod (L * N)) → tracelessSubmodule n)
    (y : ι → ZMod N) (q : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) :
    contourDerivative L N W y q
        (fun b ↦ lam b.site - tracelessConj n (W b : Matrix n n ℂ)
          (lam (b.site + Pi.single b.dir 1))) =
      (lam (torusBlockCenter L N y) : Matrix n n ℂ) -
        complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) q *
          (lam (torusBlockCenter L N y +
            ∑ ν, q ν • (Pi.single ν 1 : ι → ZMod (L * N))) : Matrix n n ℂ) *
          Ring.inverse (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) q) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  let embed : Form ι n (ι → ZMod (L * N)) →L[ℂ]
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ :=
    ContinuousLinearMap.pi fun b ↦ (tracelessSubmodule n).subtypeL.comp
      (ContinuousLinearMap.proj b)
  have hembed (a : Form ι n (ι → ZMod (L * N))) :
      embed a = fun b ↦ (a b : Matrix n n ℂ) := rfl
  let F := fun U : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ ↦
    (isUnit_complexContourMean_of_units (Pi.single · 1) U (torusBlockCenter L N y) q).unit
  let g := fun t : ℂ ↦ fun z ↦ expUnit (t • (Complex.I • (lam z : Matrix n n ℂ)))
  have hg (z : ι → ZMod (L * N)) :
      ContinuousAt (fun t ↦ (g t z : Matrix n n ℂ)) 0 := by
    change ContinuousAt (fun t : ℂ ↦ exp (t • (Complex.I • (lam z : Matrix n n ℂ)))) 0
    exact (hasDerivAt_exp_smul_const _ _).continuousAt
  have hgi (z : ι → ZMod (L * N)) :
      ContinuousAt (fun t ↦ (↑(g t z)⁻¹ : Matrix n n ℂ)) 0 := by
    simp only [g, coe_expUnit_inv, ← smul_neg]
    exact (hasDerivAt_exp_smul_const _ _).continuousAt
  have hg0 : g 0 = 1 := by
    ext z
    simp [g, expUnit_zero]
  have hcov := eventually_complexContourMean_gaugeTransform_units (Pi.single · 1)
    g W (torusBlockCenter L N y) q (hg _) (hgi _) (congrFun hg0 _) hd
  have hf : DifferentiableAt ℂ
      (fun a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
        (F (expField a * W) : Matrix n n ℂ)) 0 := by
    have ha := analyticAt_complexContourMean (Pi.single · 1)
      (fun a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ expField a * W)
      (fun b ↦ (analyticAt_coe_expField_of
        (fun (a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) b ↦ a b)
        (fun b ↦ (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ Matrix n n ℂ)
          b).analyticAt 0) b).mul analyticAt_const)
      (torusBlockCenter L N y) q (by simpa only [expField_zero, one_mul] using hd)
    simpa only [F, IsUnit.unit_spec] using ha.differentiableAt
  have h := fderiv_relativeLog_gaugeTransform (Pi.single · 1) W F
    (torusBlockCenter L N y)
    (torusBlockCenter L N y + ∑ ν, q ν • (Pi.single ν 1 : ι → ZMod (L * N)))
    embed (ContinuousLinearMap.id ℂ _) (fun z ↦ (lam z : Matrix n n ℂ))
    (fun b ↦ lam b.site - tracelessConj n (W b : Matrix n n ℂ)
      (lam (b.site + Pi.single b.dir 1)))
    (fun b ↦ by
      simp only [embed, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply, Submodule.coe_sub,
        coe_tracelessConj_apply, Ring.inverse_unit]
      exact congrArg ((lam b.site : Matrix n n ℂ) - ·)
        (mul_assoc _ _ _).symm) hf (by
        filter_upwards [hcov] with t ht
        apply Units.ext
        simpa only [F, IsUnit.unit_spec, Units.val_mul, g] using ht)
  simpa only [contourDerivative, contourLog, contourRatio, F, Units.val_mul,
    ← Ring.inverse_unit, IsUnit.unit_spec, hembed, expField, Pi.mul_def,
    ContinuousLinearMap.id_apply] using h

/-- The plain block derivative transports gauge directions from its two root sites.
This holds at each coarse bond on its existing plain-average domain. -/
theorem oneStepDerivative_gaugeDirection
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (lam : (ι → ZMod (L * N)) → tracelessSubmodule n)
    (c : LatticeLink (ι → ZMod N) ι)
    (hW : W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    oneStepDerivative L N W
        (fun b ↦ lam b.site - tracelessConj n (W b : Matrix n n ℂ)
          (lam (b.site + Pi.single b.dir 1))) c =
      lam (torusBlockCenter L N c.site) -
        tracelessConj n (complexBlockAverage L N W c : Matrix n n ℂ)
          (lam (torusBlockCenter L N c.site +
            L • (Pi.single c.dir 1 : ι → ZMod (L * N)))) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  let embed : Form ι n (ι → ZMod (L * N)) →L[ℂ]
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ :=
    ContinuousLinearMap.pi fun b ↦ (tracelessSubmodule n).subtypeL.comp
      (ContinuousLinearMap.proj b)
  have hembed (a : Form ι n (ι → ZMod (L * N))) :
      embed a = fun b ↦ (a b : Matrix n n ℂ) := rfl
  let g := fun t : ℂ ↦ fun z ↦ expUnit (t • (Complex.I • (lam z : Matrix n n ℂ)))
  have hg (z : ι → ZMod (L * N)) :
      ContinuousAt (fun t ↦ (g t z : Matrix n n ℂ)) 0 := by
    change ContinuousAt (fun t : ℂ ↦ exp (t • (Complex.I • (lam z : Matrix n n ℂ)))) 0
    exact (hasDerivAt_exp_smul_const _ _).continuousAt
  have hgi (z : ι → ZMod (L * N)) :
      ContinuousAt (fun t ↦ (↑(g t z)⁻¹ : Matrix n n ℂ)) 0 := by
    simp only [g, coe_expUnit_inv, ← smul_neg]
    exact (hasDerivAt_exp_smul_const _ _).continuousAt
  have hg0 : g 0 = 1 := by
    ext z
    simp [g, expUnit_zero]
  have hcov := eventually_complexBlockAverage_gaugeTransform_units g W c hg hgi hg0 hW
  have hf : DifferentiableAt ℂ
      (fun a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
        (complexBlockAverage L N (expField a * W) c : Matrix n n ℂ)) 0 := by
    exact (analyticAt_coe_complexBlockAverage
      (fun a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ expField a * W)
      (fun b ↦ (analyticAt_coe_expField_of
        (fun (a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) b ↦ a b)
        (fun b ↦ (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ Matrix n n ℂ)
          b).analyticAt 0) b).mul analyticAt_const)
      (by simpa only [expField_zero, one_mul] using hW)).differentiableAt
  have h := fderiv_relativeLog_gaugeTransform (Pi.single · 1) W
    (fun U ↦ complexBlockAverage L N U c) (torusBlockCenter L N c.site)
    (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N)))
    embed (toTraceless n) (fun z ↦ (lam z : Matrix n n ℂ))
    (fun b ↦ lam b.site - tracelessConj n (W b : Matrix n n ℂ)
      (lam (b.site + Pi.single b.dir 1)))
    (fun b ↦ by
      simp only [embed, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply, Submodule.coe_sub,
        coe_tracelessConj_apply, Ring.inverse_unit]
      exact congrArg ((lam b.site : Matrix n n ℂ) - ·)
        (mul_assoc _ _ _).symm) hf hcov
  have hread : toTraceless n ((lam (torusBlockCenter L N c.site) : Matrix n n ℂ) -
      (complexBlockAverage L N W c : Matrix n n ℂ) *
        (lam (torusBlockCenter L N c.site +
          L • (Pi.single c.dir 1 : ι → ZMod (L * N)))) *
        (↑(complexBlockAverage L N W c)⁻¹ : Matrix n n ℂ)) =
      lam (torusBlockCenter L N c.site) -
        tracelessConj n (complexBlockAverage L N W c : Matrix n n ℂ)
          (lam (torusBlockCenter L N c.site +
            L • (Pi.single c.dir 1 : ι → ZMod (L * N)))) := by
    rw [map_sub, toTraceless_coe, toTraceless_units_conj, toTraceless_coe]
  rw [hread] at h
  simpa only [oneStepDerivative_apply, oneStepConstraint, hembed, expField,
    Pi.mul_def] using h

/-- The averaged contour potential on a gauge direction is the root value minus the
existing averaged-transport scalar mean, with the printed counting normalization. -/
theorem average_contourDerivative_gaugeDirection
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (lam : (ι → ZMod (L * N)) → tracelessSubmodule n) (y : ι → ZMod N)
    (hd : ∀ q ∈ (blockOffsets L : Finset (ι → ℤ)),
      ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
        ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
          (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) :
    ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)),
      contourDerivative L N W y q
        (fun b ↦ lam b.site - tracelessConj n (W b : Matrix n n ℂ)
          (lam (b.site + Pi.single b.dir 1))) =
      (lam (torusBlockCenter L N y) : Matrix n n ℂ) -
        (scalarMeanStep L N W lam y : Matrix n n ℂ) := by
  rw [sum_congr rfl fun q hq ↦ contourDerivative_gaugeDirection W lam y q (hd q hq),
    sum_sub_distrib, smul_sub]
  have hconst : ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ _q ∈ (blockOffsets L : Finset (ι → ℤ)),
        (lam (torusBlockCenter L N y) : Matrix n n ℂ) = lam (torusBlockCenter L N y) := by
    rw [sum_const, card_blockOffsets, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))), one_smul]
  rw [hconst, scalarMeanStep_eq_sum_offsets]
  simp only [Submodule.coe_smul, Submodule.coe_sum, coe_tracelessConj_apply,
    Complex.coe_smul, mul_assoc]

/-- The one-step form of CMP 99b (3.115), with the actual averaged-contour scalar mean.
The endpoint difference is written in the native traceless colour space. -/
theorem fderiv_straighteningStep_gaugeDirection
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hW : ∀ c, W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (lam : (ι → ZMod (L * N)) → tracelessSubmodule n) :
    fderiv ℂ (straighteningStep L N W) 0
        (fun b ↦ lam b.site - tracelessConj n (W b : Matrix n n ℂ)
          (lam (b.site + Pi.single b.dir 1))) =
      fun c ↦ scalarMeanStep L N W lam c.site -
        tracelessConj n (complexBlockAverage L N W c : Matrix n n ℂ)
          (scalarMeanStep L N W lam (c.site + Pi.single c.dir 1)) := by
  ext c
  have hΛ (y : ι → ZMod N) : ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), contourDerivative L N W y q
        (fun b ↦ lam b.site - tracelessConj n (W b : Matrix n n ℂ)
          (lam (b.site + Pi.single b.dir 1))) =
      (lam (torusBlockCenter L N y) : Matrix n n ℂ) -
        (scalarMeanStep L N W lam y : Matrix n n ℂ) :=
    average_contourDerivative_gaugeDirection W lam y (fun q hq ↦ (hW ⟨y, c.dir⟩ q hq).1)
  rw [fderiv_straighteningStep_eq_sub W hW, oneStepDerivative_gaugeDirection W lam c (hW c)]
  dsimp only
  rw [hΛ c.site, hΛ (c.site + Pi.single c.dir 1)]
  simp only [map_sub, toTraceless_coe, toTraceless_units_conj, ← torusBlockCenter_add_single]
  abel_nf

/-- CMP 99b (3.115) at arbitrary depth, with `Q'` equal to the existing ordered product
of the averaged-contour scalar means, on the full plain tower domain. -/
theorem straightenedLinearization_gaugeDirection (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ),
    (∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N m k U c) →
    ∀ lam : (ι → ZMod (towerSize L N (m + k))) → tracelessSubmodule n,
      straightenedLinearization L N m k U
          (fun b ↦ lam b.site - tracelessConj n (U b : Matrix n n ℂ)
            (lam (b.site + Pi.single b.dir 1))) =
        fun c ↦ orderedScalarProduct L N m k U lam c.site -
          tracelessConj n (complexLevelAverage L N m k U c : Matrix n n ℂ)
            (orderedScalarProduct L N m k U lam (c.site + Pi.single c.dir 1))
  | 0, _, _, _ => rfl
  | k + 1, U, hU, lam => by
    have hfirst (b : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
        U ∈ complexBlockAverageDomain (Matrix n n ℂ) L (towerSize L N (m + k)) b :=
      ((complexLevelAverageDefined_succ m k _ _).1
        (hU ⟨towerIndex L N (m + k) m b.site, b.dir⟩)).1 b
          (mem_determiningLinks_towerIndex m k b)
    exact (congrArg (straightenedLinearization L N m k
      (complexBlockAverage L (towerSize L N (m + k)) U))
        (fderiv_straighteningStep_gaugeDirection U hfirst lam)).trans
      (straightenedLinearization_gaugeDirection m k _
        (fun c ↦ ((complexLevelAverageDefined_succ m k _ _).1 (hU c)).2)
        (scalarMeanStep L (towerSize L N (m + k)) U lam))

/-- The kernel `N(Q')` in CMP 99b (3.115) gives invariant gauge directions for the actual
straightened tower derivative. No arithmetic scalar average replaces `Q'`. -/
theorem straightenedLinearization_gaugeDirection_eq_zero_of_mem_ker (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (hU : ∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N m k U c)
    (lam : (ι → ZMod (towerSize L N (m + k))) → tracelessSubmodule n)
    (hlam : lam ∈ LinearMap.ker (orderedScalarProduct L N m k U)) :
    straightenedLinearization L N m k U
        (fun b ↦ lam b.site - tracelessConj n (U b : Matrix n n ℂ)
          (lam (b.site + Pi.single b.dir 1))) = 0 := by
  rw [straightenedLinearization_gaugeDirection m k U hU lam, LinearMap.mem_ker.mp hlam]
  simp only [Pi.zero_apply, map_zero, sub_zero, Pi.zero_def]

/-- The normalized source identity, in the sign convention
`D λ(b) = Ad(U(b)) λ(b₊) - λ(b₋)`, with fine spacing `L⁻ᵏ` and coarse spacing `1`.
The normalized derivative is the one in `hasFDerivAt_straightenedIterate_normalized`. -/
theorem straightenedLinearization_normalized_gaugeDirection (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (hU : ∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N m k U c)
    (lam : (ι → ZMod (towerSize L N (m + k))) → tracelessSubmodule n) :
    (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k U)
        ((L : ℝ) ^ k • (fun b ↦ tracelessConj n (U b : Matrix n n ℂ)
          (lam (b.site + Pi.single b.dir 1)) - lam b.site)) =
      fun c ↦ tracelessConj n (complexLevelAverage L N m k U c : Matrix n n ℂ)
        (orderedScalarProduct L N m k U lam (c.site + Pi.single c.dir 1)) -
          orderedScalarProduct L N m k U lam c.site := by
  have hdir : (fun b ↦ tracelessConj n (U b : Matrix n n ℂ)
      (lam (b.site + Pi.single b.dir 1)) - lam b.site) =
      -(fun b ↦ lam b.site - tracelessConj n (U b : Matrix n n ℂ)
        (lam (b.site + Pi.single b.dir 1))) := by
    ext b
    exact (neg_sub _ _).symm
  rw [hdir, smul_apply, LinearMapClass.map_smul_of_tower, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))), one_smul,
    map_neg, straightenedLinearization_gaugeDirection m k U hU lam]
  ext c
  exact neg_sub _ _

end LatticeGauge.LargeField
