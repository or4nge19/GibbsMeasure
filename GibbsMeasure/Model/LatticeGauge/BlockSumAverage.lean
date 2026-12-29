/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionKernel
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare

/-!
# The block-sum average and its averaged gauge covariance

Bałaban's linear average of the fields (T. Bałaban, CMP 99 (1985), 389, (3.13)–(3.15)) at a
background `U` on the tower of tori, assembled from the linearised pieces of the "new" average of
CMP 98 (1985), 17, (88)–(92): the operator `Q_j(U)` of `Δ_a(U)`, `G(U)`, `H(U)` (CMP 99 (3.16),
(3.26), (3.109)). The pieces are derivatives (`stepAverageDeriv` of the root average,
`pathHolonomyDeriv` of the transports). **Source identification** (`NewAverage`): `Q^B_i(U)` is
the derivative at `A = 0` of the nonlinear new average, `Q^B_i(U) = D[(1/i) log Ū^j(e^{iA} U)]`
(CMP 99 (3.13)), one step `exists_hasFDerivAt_stepNewCoord`, along the tower
`exists_hasFDerivAt_towerNewCoord` (backgrounds with loops of every level within a fixed `r` of
`1`, uniformly in the volume and the depth).

* **Linearised transport.** `h_w(Y)` (`pathHolonomyDeriv`, the derivative of `pathHolonomy` of
  `exp (i t Y) W` at `t = 0`) is the covariant path sum of `Y` along `w`: self-adjoint, additive
  and homogeneous, and on a gauge direction it telescopes, `h_w(D(W) ω) = ω(x) - Ad(W(w)) ω(x_w)`
  (`pathHolonomyDeriv_gaugeDirection`, from `pathHolonomyDeriv_gaugeGenerator`).
* **One step** at a background `V`, for a choice of contours `F` (`IsContourChoice`: one axial word,
  CMP 98, the display before (77); or the whole family, CMP 109 (0.4)): the contour potential
  `Λ(V)` (`stepContourPotential`, CMP 98 (111)–(112)), the average of gauge functions `Q'(V)`
  (`stepGaugeAverage`, CMP 99 (3.18); the real form of `gaugeAverageLinear`, CMP 98 (211),
  `coe_stepGaugeAverage`) and the block-sum average `Q^B(V) = q(V) - D(V̄) Λ(V)`
  (`stepBlockSumAverage`), `q(V)` the root-covariant `stepAverageDeriv`. Then (L1)
  `Λ(V) D(V) ω = ω ∘ centre - Q'(V) ω`, root covariance `q(V) D(V) ω = D(V̄)(ω ∘ centre)` and
  (L2) `Q^B(V) D(V) = D(V̄) Q'(V)` (CMP 99 (3.114)).
* **Along the tower** (the steps at the averaged fields `levelFieldN`): `Q^B_i(U)`
  (`towerBlockSumAverage`, CMP 99 (3.15)), `Q'_i(U)` (`towerGaugeAverage`, CMP 99 (3.19); at level
  `0` it is `iterGaugeAverageLinear`, CMP 98 (212), `coe_towerGaugeAverage_zero`) and `Λ_i(U)`
  (`towerContourPotential`, `Λ_i = ρ Λ_{i+1} + Λ(Ū^{i+1}) Q^B_{i+1}`). **(L2)**
  `Q^B_i(U) D(U) = D(Ū^i) Q'_i(U)` (CMP 99 (3.115), `towerBlockSumAverage_gaugeDirection`),
  `Λ_i(U) D(U) ω = ω ∘ ρ_i - Q'_i(U) ω` and **(L3)** `Q^B_i(U) = Q_i(U) - D(Ū^i) Λ_i(U)`
  (`towerBlockSumAverage_eq_sub`, the form of the linearisation of CMP 98 (88); `Q^R + D̄ Λ` in
  Bałaban's sign),
  exactly, at every background whose loops are within a volume-uniform `r` of `1`
  (`exists_towerBlockSumAverage_gaugeDirection`, `exists_towerBlockSumAverage_eq_sub`).

The sign of `D` is that of the carrier's `gaugeDirection`, `D(W) ω = ω(x) - Ad(W) ω(x′)`, opposite
to Bałaban's, for which (L1) reads `Λ D = Q' - ρ` and (L3) `Q^B = Q^R + D̄ Λ`.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddGroup X] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- **The linearised transport is self-adjoint**: a sum of conjugates of self-adjoint elements. -/
theorem isSelfAdjoint_pathHolonomyDeriv (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) : IsSelfAdjoint (pathHolonomyDeriv W e Y x w) := by
  induction w generalizing x with
  | nil =>
    rw [pathHolonomyDeriv]
    exact IsSelfAdjoint.zero A
  | cons s w ih =>
    refine IsSelfAdjoint.add ?_ (isSelfAdjoint_unitaryConj _ (ih _))
    unfold stepTransportDeriv
    split_ifs
    · exact (Y _).2
    · exact (isSelfAdjoint_unitaryConj _ (Y _).2).neg

/-- **The linearised transport of a gauge direction telescopes**:
`h_w(D(W) ω) = ω(x) - Ad(W(w)) ω(x_w)`, `x_w` the end of the path
(`pathHolonomyDeriv_gaugeGenerator` through `gaugeDirection_apply`). -/
theorem pathHolonomyDeriv_gaugeDirection (ω : X → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    pathHolonomyDeriv W e (gaugeDirection e W ω) x w =
      (ω x : A) - unitaryConj (pathHolonomy e W x w) (ω (pathEnd e x w)) := by
  rw [gaugeDirection_apply, pathHolonomyDeriv_gaugeGenerator]

/-- The linearised step transport is additive in the field. -/
theorem stepTransportDeriv_add (Y Y' : LatticeLink X ι → selfAdjoint A) (x : X)
    (s : ι × Bool) :
    stepTransportDeriv W e (Y + Y') x s =
      stepTransportDeriv W e Y x s + stepTransportDeriv W e Y' x s := by
  unfold stepTransportDeriv
  split_ifs <;> simp only [Pi.add_apply, AddMemClass.coe_add, map_add, neg_add]

/-- The linearised step transport is homogeneous in the field. -/
theorem stepTransportDeriv_smul (r : ℝ) (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (s : ι × Bool) :
    stepTransportDeriv W e (r • Y) x s = r • stepTransportDeriv W e Y x s := by
  unfold stepTransportDeriv
  split_ifs <;> simp only [Pi.smul_apply, selfAdjoint.val_smul, map_smul, smul_neg]

/-- **The linearised transport is additive** in the field. -/
theorem pathHolonomyDeriv_add (Y Y' : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    pathHolonomyDeriv W e (Y + Y') x w =
      pathHolonomyDeriv W e Y x w + pathHolonomyDeriv W e Y' x w := by
  induction w generalizing x with
  | nil => simp [pathHolonomyDeriv]
  | cons s w ih =>
    simp only [pathHolonomyDeriv]
    rw [ih, stepTransportDeriv_add, map_add]
    abel

/-- **The linearised transport is homogeneous** in the field. -/
theorem pathHolonomyDeriv_smul (r : ℝ) (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    pathHolonomyDeriv W e (r • Y) x w = r • pathHolonomyDeriv W e Y x w := by
  induction w generalizing x with
  | nil => simp [pathHolonomyDeriv]
  | cons s w ih =>
    simp only [pathHolonomyDeriv]
    rw [ih, stepTransportDeriv_smul, map_smul, smul_add]

/-- **Gauge covariance of the linearised step transport**: for the gauge transform `u · W`,
`k_s^{u·W}(Y) = Ad(u(x)) k_s^W(Ad(u⁻¹) Y)`, `Ad(u⁻¹) Y = frameConjInv u Y`. -/
theorem stepTransportDeriv_gaugeTransform (u : X → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (s : ι × Bool) :
    stepTransportDeriv (gaugeTransform LatticeLink.site (LatticeLink.target e) u W) e Y x s =
      unitaryConj (u x) (stepTransportDeriv W e (frameConjInv u Y) x s) := by
  have hF (l : LatticeLink X ι) : (frameConjInv u Y l : A) = unitaryConj (u l.site)⁻¹ (Y l) := by
    rw [coe_frameConjInv_apply, unitaryConj_apply]
  obtain ⟨μ, _ | _⟩ := s
  · simp only [stepTransportDeriv, Bool.false_eq_true, ↓reduceIte, hF, map_neg, gaugeTransform,
      LatticeLink.target_mk, sub_add_cancel, mul_inv_rev, inv_inv, unitaryConj_mul_apply]
  · simp only [stepTransportDeriv, ↓reduceIte, hF]
    rw [← unitaryConj_mul_apply, mul_inv_cancel, unitaryConj_apply]
    simp

/-- **Gauge covariance of the linearised transport** (the linear part of
`pathHolonomy_gaugeTransform`): `h_w^{u·W}(Y)(x) = Ad(u(x)) h_w^W(Ad(u⁻¹) Y)(x)`, i.e.
`h^{u·W}(Ad(u) Y) = Ad(u(x)) h^W(Y)`. -/
theorem pathHolonomyDeriv_gaugeTransform (u : X → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    pathHolonomyDeriv (gaugeTransform LatticeLink.site (LatticeLink.target e) u W) e Y x w =
      unitaryConj (u x) (pathHolonomyDeriv W e (frameConjInv u Y) x w) := by
  induction w generalizing x with
  | nil => simp [pathHolonomyDeriv]
  | cons s w ih =>
    simp only [pathHolonomyDeriv]
    rw [ih, stepTransportDeriv_gaugeTransform, stepTransport_gaugeTransform, map_add,
      ← unitaryConj_mul_apply, ← unitaryConj_mul_apply, inv_mul_cancel_right]

/-- An average over the contours of self-adjoint elements is self-adjoint. -/
theorem contourAverage_mem_selfAdjoint [Fintype ι] [LinearOrder ι]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} {L : ℕ}
    {f : (ι → ℤ) → List (ι × Bool) → A} (hf : ∀ n Γ, f n Γ ∈ selfAdjoint A) :
    contourAverage F L f ∈ selfAdjoint A := by
  have hsmul (r : ℝ) {x : A} (hx : x ∈ selfAdjoint A) : r • x ∈ selfAdjoint A :=
    (IsSelfAdjoint.all r).smul hx
  exact sum_mem fun n _ ↦ hsmul _ (sum_mem fun Γ _ ↦ hsmul _ (hf n Γ))

/-- An average over the contours is homogeneous. -/
theorem contourAverage_smul [Fintype ι] [LinearOrder ι]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} {L : ℕ} (r : ℝ)
    (f : (ι → ℤ) → List (ι × Bool) → A) :
    contourAverage F L (fun n Γ ↦ r • f n Γ) = r • contourAverage F L f := by
  simp only [contourAverage, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [smul_comm r, smul_comm r]

/-! ### One step of the block-sum average -/

section Step

variable [Fintype ι] [LinearOrder ι] (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)
  (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)

/-- **The contour potential of the blocks** at the background `V` (T. Bałaban, CMP 98 (1985), 17,
(111)–(112)): the average over the sites of the block of `z` and the chosen contours from its centre
of the linearised transport of `Y`, `Λ(V) Y (z) = ∑_n L^{-d} ∑_{Γ ∈ F_n} |F_n|⁻¹ h_Γ(Y)`. -/
noncomputable def stepContourPotential :
    (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) →ₗ[ℝ] (ι → ZMod M) → selfAdjoint A where
  toFun Y z :=
    ⟨contourAverage F L fun _ Γ ↦ pathHolonomyDeriv V (Pi.single · 1) Y (torusBlockCenter L M z) Γ,
      contourAverage_mem_selfAdjoint fun _ _ ↦ isSelfAdjoint_pathHolonomyDeriv _ _ _ _ _⟩
  map_add' Y Y' := by
    funext z
    ext
    simp only [pathHolonomyDeriv_add, contourAverage_add, Pi.add_apply, AddMemClass.coe_add]
  map_smul' r Y := by
    funext z
    ext
    simp only [pathHolonomyDeriv_smul, contourAverage_smul, Pi.smul_apply, selfAdjoint.val_smul,
      RingHom.id_apply]

/-- **The linear average of gauge functions at the background `V`** (the linear part of the
average of gauge transformations `gaugeTransformAverage`, CMP 98 (78); CMP 99 (3.18)):
`Q'(V) ω (z) = ∑_n L^{-d} ∑_{Γ ∈ F_n} |F_n|⁻¹ Ad(V(Γ)) ω(y + n)`, `y` the centre of the block. -/
noncomputable def stepGaugeAverage :
    ((ι → ZMod (L * M)) → selfAdjoint A) →ₗ[ℝ] (ι → ZMod M) → selfAdjoint A where
  toFun ω z :=
    ⟨contourAverage F L fun _ Γ ↦
      unitaryConj (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ)
        (ω (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)),
      contourAverage_mem_selfAdjoint fun _ _ ↦ isSelfAdjoint_unitaryConj _ (ω _).2⟩
  map_add' ω ω' := by
    funext z
    ext
    simp only [Pi.add_apply, AddMemClass.coe_add, map_add, contourAverage_add]
  map_smul' r ω := by
    funext z
    ext
    simp only [Pi.smul_apply, selfAdjoint.val_smul, map_smul, contourAverage_smul,
      RingHom.id_apply]

/-- **(L1) The contour potential of a gauge direction** is the value at the centre minus the
average: `Λ(V) D(V) ω = ω ∘ centre - Q'(V) ω`. -/
theorem stepContourPotential_gaugeDirection [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (ω : (ι → ZMod (L * M)) → selfAdjoint A) :
    stepContourPotential F L M V (gaugeDirection (Pi.single · 1) V ω) =
      ω ∘ torusBlockCenter L M - stepGaugeAverage F L M V ω := by
  funext z
  ext
  simp only [stepContourPotential, stepGaugeAverage, LinearMap.coe_mk, AddHom.coe_mk,
    pathHolonomyDeriv_gaugeDirection, Pi.sub_apply, Function.comp_apply, AddSubgroupClass.coe_sub]
  rw [contourAverage_sub, contourAverage_const hF]

end Step

/-! ### Root covariance of one step -/

section Root

open Filter Topology

variable [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L] [NeZero M]

/-- **Root covariance of the one-step linearised average** (the linear part of the gauge law of the
block average, `torusBlockAverageMap_gaugeTransform`, CMP 98 (11)): at a background `V` where the
one-step coordinate is differentiable, `q(V) D(V) ω = D(V̄) (ω ∘ centre)`, `V̄` the averaged
field. -/
theorem stepAverageDeriv_gaugeDirection (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (hV : DifferentiableAt ℝ (stepCoord L M V) 0) (ω : (ι → ZMod (L * M)) → selfAdjoint A) :
    stepAverageDeriv L M V (gaugeDirection (Pi.single · 1) V ω) =
      gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V)
        (ω ∘ torusBlockCenter L M) := by
  have hD := hasDerivAt_gaugeCoord (Pi.single · (1 : ZMod (L * M))) V ω
  have hγ0 : gaugeCoord (Pi.single · (1 : ZMod (L * M))) V ((0 : ℝ) • ω) = 0 := by
    rw [zero_smul, gaugeCoord_zero]
  have hQ : HasFDerivAt (stepCoord L M V) (stepAverageDeriv L M V)
      (gaugeCoord (Pi.single · (1 : ZMod (L * M))) V ((0 : ℝ) • ω)) := by
    rw [hγ0]
    exact hasFDerivAt_stepCoord hV
  have hcomp := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
    (F := LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
    (E := LatticeLink (ι → ZMod M) ι → selfAdjoint A) (0 : ℝ) hQ hD
  have h₂ := hasDerivAt_gaugeCoord (Pi.single · (1 : ZMod M)) (torusBlockAverageMap L M V)
    (ω ∘ torusBlockCenter L M)
  refine hcomp.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_twistField_gaugeCoord (Pi.single · 1) V ω] with t ht
  funext c
  simp only [Function.comp_apply, stepCoord]
  rw [ht, torusBlockAverageMap_gaugeTransform]
  rfl

variable (F : (ι → ℤ) → Finset (List (ι × Bool))) in
/-- **One step of the block-sum average** at the background `V` (the one-step operator of CMP 99
(3.15): the linear part of the new average of CMP 98 (89), `exists_hasFDerivAt_stepNewCoord` in
`NewAverage`): the root-covariant
linearised average corrected by the coarse gauge direction of the contour potential,
`Q^B(V) = q(V) - D(V̄) Λ(V)` (in the carrier's sign of `D`; `Q^R + D̄ Λ` with Bałaban's). -/
noncomputable def stepBlockSumAverage (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) :
    (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) →ₗ[ℝ]
      LatticeLink (ι → ZMod M) ι → selfAdjoint A :=
  (stepAverageDeriv L M V).toLinearMap -
    (gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V)).toLinearMap ∘ₗ
      stepContourPotential F L M V

omit [NeZero L] [NeZero M] in
theorem stepBlockSumAverage_apply (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    stepBlockSumAverage F V Y = stepAverageDeriv L M V Y -
      gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V)
        (stepContourPotential F L M V Y) :=
  rfl

/-- **(L2) for one step: the block-sum average is covariant under the averaged gauge
transformations** (CMP 99 (3.114)–(3.115)): `Q^B(V) D(V) ω = D(V̄) Q'(V) ω`. -/
theorem stepBlockSumAverage_gaugeDirection {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (hV : DifferentiableAt ℝ (stepCoord L M V) 0) (ω : (ι → ZMod (L * M)) → selfAdjoint A) :
    stepBlockSumAverage F V (gaugeDirection (Pi.single · 1) V ω) =
      gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V) (stepGaugeAverage F L M V ω) := by
  rw [stepBlockSumAverage_apply, stepAverageDeriv_gaugeDirection V hV ω,
    stepContourPotential_gaugeDirection L M V hF ω, map_sub, sub_sub_cancel]

end Root

/-! ### The block-sum average along the tower -/

section Tower

variable [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

omit [Fintype ι] [LinearOrder ι] in
/-- The sites of the finest level embed identically. -/
theorem levelEmbedN_self_eq_id : levelEmbedN (ι := ι) L N K K = id := by
  funext z
  rw [levelEmbedN, dite_eq_left (Nat.lt_succ_self K)]
  exact levelEmbed_last_apply K z

/-- **The block-sum average of level `i`** at the background `U` (T. Bałaban, CMP 99 (1985), 389,
(3.15): the linear part of the composed new average of CMP 98 (1985), 17, (88)–(92),
`exists_hasFDerivAt_towerNewCoord` in `NewAverage`):
`Q^B_i(U) = Q^B(Ū^{i+1}(U)) ∘ Q^B_{i+1}(U)` for `i < K`, each step at the averaged field
`Ū^{i+1}(U)` of the level above (`levelFieldN`); the identity `Q_K(U)` on the finest level
(`towerBlockSumAverage_self`). -/
noncomputable def towerBlockSumAverage (i : ℕ) :
    FineField ι A L N K →ₗ[ℝ] LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A :=
  if i < K then
    stepBlockSumAverage (L := L) (M := towerSize L N i) F (levelFieldN A L N K U (i + 1)) ∘ₗ
      towerBlockSumAverage (i + 1)
  else (towerAverageDeriv U i).toLinearMap
termination_by K - i

/-- **The average of gauge functions of level `i`** at the background `U` (CMP 99 (3.19),
`Q'_i(U) = Q'(Ū^{i+1}(U)) ∘ Q'_{i+1}(U)`, the linear part of the iterated average of gauge
transformations, CMP 98 (78)–(80)); the restriction to the sites of level `K` (the identity) at
the finest level. -/
noncomputable def towerGaugeAverage (i : ℕ) :
    ((ι → ZMod (towerSize L N K)) → selfAdjoint A) →ₗ[ℝ]
      (ι → ZMod (towerSize L N i)) → selfAdjoint A :=
  if i < K then
    stepGaugeAverage F L (towerSize L N i) (levelFieldN A L N K U (i + 1)) ∘ₗ
      towerGaugeAverage (i + 1)
  else LinearMap.funLeft ℝ (selfAdjoint A) (levelEmbedN L N K i)
termination_by K - i

/-- **The contour potential of level `i`** at the background `U` (the linear part of the gauge
change from the axial to the averaged gauge conditions, CMP 98 (82)–(87), (97), (99)):
`Λ_i = ρ ∘ Λ_{i+1} + Λ(Ū^{i+1}(U)) ∘ Q^B_{i+1}(U)` for `i < K`, `ρ` the restriction to the
block centres; `0` on the finest level. -/
noncomputable def towerContourPotential (i : ℕ) :
    FineField ι A L N K →ₗ[ℝ] (ι → ZMod (towerSize L N i)) → selfAdjoint A :=
  if i < K then
    LinearMap.funLeft ℝ (selfAdjoint A) (torusBlockCenter L (towerSize L N i)) ∘ₗ
        towerContourPotential (i + 1) +
      stepContourPotential F L (towerSize L N i) (levelFieldN A L N K U (i + 1)) ∘ₗ
        towerBlockSumAverage F U (i + 1)
  else 0
termination_by K - i

/-- **Bałaban's normalisation of the block-sum average** (CMP 99 (1985), 389, (3.13)–(3.15)):
Bałaban's `Q_j(U) A` is the linear part of `(L^j η)⁻¹ Q_j(U, η A)`, `j = K - i` blockings: this
is `L^{-j}` times `Q^B_i(U)` (`η` cancels by linearity; `towerBlockSumAverageNormalized_eq_smul`;
the derivative is `exists_hasFDerivAt_towerNewCoord_smul` in `NewAverage`). At `U = 1` it is
CMP 95 (1.11) iterated (`map_towerBlockSumAverageNormalized_one`). -/
noncomputable def towerBlockSumAverageNormalized (i : ℕ) :
    FineField ι A L N K →ₗ[ℝ] LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A :=
  ((L : ℝ) ^ (K - i))⁻¹ • towerBlockSumAverage F U i

theorem towerBlockSumAverageNormalized_eq_smul (i : ℕ) :
    towerBlockSumAverageNormalized F U i = ((L : ℝ) ^ (K - i))⁻¹ • towerBlockSumAverage F U i :=
  rfl

theorem towerBlockSumAverage_of_lt {i : ℕ} (hi : i < K) :
    towerBlockSumAverage F U i =
      stepBlockSumAverage (L := L) (M := towerSize L N i) F (levelFieldN A L N K U (i + 1)) ∘ₗ
        towerBlockSumAverage F U (i + 1) := by
  rw [towerBlockSumAverage, ite_eq_left hi]

theorem towerBlockSumAverage_of_le {i : ℕ} (hi : K ≤ i) :
    towerBlockSumAverage F U i = (towerAverageDeriv U i).toLinearMap := by
  rw [towerBlockSumAverage, ite_eq_right (not_lt.2 hi)]

theorem towerGaugeAverage_of_lt {i : ℕ} (hi : i < K) :
    towerGaugeAverage F U i =
      stepGaugeAverage F L (towerSize L N i) (levelFieldN A L N K U (i + 1)) ∘ₗ
        towerGaugeAverage F U (i + 1) := by
  rw [towerGaugeAverage, ite_eq_left hi]

theorem towerGaugeAverage_of_le {i : ℕ} (hi : K ≤ i) :
    towerGaugeAverage F U i = LinearMap.funLeft ℝ (selfAdjoint A) (levelEmbedN L N K i) := by
  rw [towerGaugeAverage, ite_eq_right (not_lt.2 hi)]

/-- The average of gauge functions of the finest level is the identity. -/
theorem towerGaugeAverage_self : towerGaugeAverage F U K = LinearMap.id := by
  rw [towerGaugeAverage_of_le F U le_rfl, levelEmbedN_self_eq_id]
  rfl

theorem towerContourPotential_of_lt {i : ℕ} (hi : i < K) :
    towerContourPotential F U i =
      LinearMap.funLeft ℝ (selfAdjoint A) (torusBlockCenter L (towerSize L N i)) ∘ₗ
          towerContourPotential F U (i + 1) +
        stepContourPotential F L (towerSize L N i) (levelFieldN A L N K U (i + 1)) ∘ₗ
          towerBlockSumAverage F U (i + 1) := by
  rw [towerContourPotential, ite_eq_left hi]

/-- The contour potential of the finest level vanishes. -/
theorem towerContourPotential_self : towerContourPotential F U K = 0 := by
  rw [towerContourPotential, ite_eq_right (lt_irrefl K)]

theorem towerBlockSumAverage_apply_of_lt {i : ℕ} (hi : i < K) (Y : FineField ι A L N K) :
    towerBlockSumAverage F U i Y =
      stepBlockSumAverage (L := L) (M := towerSize L N i) F (levelFieldN A L N K U (i + 1))
        (towerBlockSumAverage F U (i + 1) Y) := by
  rw [towerBlockSumAverage_of_lt F U hi]
  rfl

theorem towerGaugeAverage_apply_of_lt {i : ℕ} (hi : i < K)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) :
    towerGaugeAverage F U i ω =
      stepGaugeAverage F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (towerGaugeAverage F U (i + 1) ω) := by
  rw [towerGaugeAverage_of_lt F U hi]
  rfl

theorem towerContourPotential_apply_of_lt {i : ℕ} (hi : i < K) (Y : FineField ι A L N K) :
    towerContourPotential F U i Y =
      towerContourPotential F U (i + 1) Y ∘ torusBlockCenter L (towerSize L N i) +
        stepContourPotential F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
          (towerBlockSumAverage F U (i + 1) Y) := by
  rw [towerContourPotential_of_lt F U hi]
  rfl

/-- One step of the block-sum average at the averaged field of level `i + 1`. -/
theorem stepBlockSumAverage_levelFieldN_apply {i : ℕ}
    (Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A) :
    stepBlockSumAverage (L := L) (M := towerSize L N i) F (levelFieldN A L N K U (i + 1)) Y =
      stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1)) Y -
        gaugeDirection (Pi.single · 1)
          (torusBlockAverageMap L (towerSize L N i) (levelFieldN A L N K U (i + 1)))
          (stepContourPotential F L (towerSize L N i) (levelFieldN A L N K U (i + 1)) Y) :=
  rfl

/-- The one-step linearised average at the averaged field of level `i + 1` is additive. -/
theorem stepAverageDeriv_levelFieldN_sub {i : ℕ}
    (Y Y' : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A) :
    stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1)) (Y - Y') =
      stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1)) Y -
        stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1)) Y' :=
  map_sub _ Y Y'

variable [NeZero L] [NeZero N]

/-- The block-sum average of the finest level is the identity. -/
theorem towerBlockSumAverage_self : towerBlockSumAverage F U K = LinearMap.id := by
  rw [towerBlockSumAverage_of_le F U le_rfl, towerAverageDeriv_self, ContinuousLinearMap.coe_id]

/-- The actual normalized corrected average at zero steps is the identity. -/
theorem towerBlockSumAverageNormalized_self :
    towerBlockSumAverageNormalized F U K = LinearMap.id := by
  rw [towerBlockSumAverageNormalized, towerBlockSumAverage_self, Nat.sub_self,
    pow_zero, inv_one, one_smul]

omit [NeZero N] in
variable {F} in
/-- (L1) at the averaged field of level `i + 1`. -/
theorem stepContourPotential_levelFieldN_gaugeDirection (hF : IsContourChoice F) {i : ℕ}
    (ω : (ι → ZMod (towerSize L N (i + 1))) → selfAdjoint A) :
    stepContourPotential F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (i + 1)) ω) =
      ω ∘ torusBlockCenter L (towerSize L N i) -
        stepGaugeAverage F L (towerSize L N i) (levelFieldN A L N K U (i + 1)) ω :=
  stepContourPotential_gaugeDirection L (towerSize L N i) _ hF ω

/-- Root covariance at the averaged field of level `i + 1`. -/
theorem stepAverageDeriv_levelFieldN_gaugeDirection {i : ℕ} (hi : i < K)
    (hV : DifferentiableAt ℝ (stepCoord L (towerSize L N i) (levelFieldN A L N K U (i + 1))) 0)
    (ω : (ι → ZMod (towerSize L N (i + 1))) → selfAdjoint A) :
    stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (i + 1)) ω) =
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i)
        (ω ∘ torusBlockCenter L (towerSize L N i)) := by
  rw [levelFieldN_succ U hi]
  exact stepAverageDeriv_gaugeDirection _ hV ω

variable {F} in
/-- (L2) for one step at the averaged field of level `i + 1`. -/
theorem stepBlockSumAverage_levelFieldN_gaugeDirection (hF : IsContourChoice F) {i : ℕ}
    (hi : i < K)
    (hV : DifferentiableAt ℝ (stepCoord L (towerSize L N i) (levelFieldN A L N K U (i + 1))) 0)
    (ω : (ι → ZMod (towerSize L N (i + 1))) → selfAdjoint A) :
    stepBlockSumAverage (L := L) (M := towerSize L N i) F (levelFieldN A L N K U (i + 1))
        (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (i + 1)) ω) =
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i)
        (stepGaugeAverage F L (towerSize L N i) (levelFieldN A L N K U (i + 1)) ω) := by
  rw [levelFieldN_succ U hi]
  exact stepBlockSumAverage_gaugeDirection hF _ hV ω

variable {F} in
/-- **(L2) The block-sum average is covariant under the averaged gauge transformations**
(T. Bałaban, CMP 99 (1985), 389, (3.115)): at a background `U` where the one-step coordinates of
the averaged fields are differentiable (`exists_differentiableAt_stepCoord_levelFieldN`), for
every level `i ≤ K`, `Q^B_i(U) D(U) ω = D(Ū^i(U)) Q'_i(U) ω`. -/
theorem towerBlockSumAverage_gaugeDirection (hF : IsContourChoice F)
    (hV : ∀ i < K,
      DifferentiableAt ℝ (stepCoord L (towerSize L N i) (levelFieldN A L N K U (i + 1))) 0)
    {i : ℕ} (hi : i ≤ K) (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) :
    towerBlockSumAverage F U i (gaugeDirection (Pi.single · 1) U ω) =
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i) (towerGaugeAverage F U i ω) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerBlockSumAverage_self, towerGaugeAverage_self, levelFieldN_self]
    rfl
  | of_succ i hi ih =>
    rw [towerBlockSumAverage_apply_of_lt F U hi, ih,
      stepBlockSumAverage_levelFieldN_gaugeDirection U hF hi (hV i hi),
      towerGaugeAverage_apply_of_lt F U hi]

variable {F} in
/-- **The contour potential of a gauge direction** (CMP 98 (1985), 17, (99); the induction of
(L1) along the tower): `Λ_i(U) D(U) ω = ω ∘ ρ_i - Q'_i(U) ω`, `ρ_i` the embedding of the sites of
level `i` (Bałaban's sign: `Λ_i D = Q'_i - ρ_i`). -/
theorem towerContourPotential_gaugeDirection (hF : IsContourChoice F)
    (hV : ∀ i < K,
      DifferentiableAt ℝ (stepCoord L (towerSize L N i) (levelFieldN A L N K U (i + 1))) 0)
    {i : ℕ} (hi : i ≤ K) (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) :
    towerContourPotential F U i (gaugeDirection (Pi.single · 1) U ω) =
      ω ∘ levelEmbedN L N K i - towerGaugeAverage F U i ω := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerContourPotential_self, towerGaugeAverage_of_le F U le_rfl, LinearMap.zero_apply]
    exact (sub_self _).symm
  | of_succ i hi ih =>
    rw [towerContourPotential_apply_of_lt F U hi, ih,
      towerBlockSumAverage_gaugeDirection U hF hV (Nat.succ_le_of_lt hi),
      stepContourPotential_levelFieldN_gaugeDirection U hF, towerGaugeAverage_apply_of_lt F U hi]
    funext z
    change ω (levelEmbedN L N K (i + 1) (torusBlockCenter L (towerSize L N i) z)) -
        towerGaugeAverage F U (i + 1) ω (torusBlockCenter L (towerSize L N i) z) +
        (towerGaugeAverage F U (i + 1) ω (torusBlockCenter L (towerSize L N i) z) -
          stepGaugeAverage F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
            (towerGaugeAverage F U (i + 1) ω) z) =
      ω (levelEmbedN L N K i z) - stepGaugeAverage F L (towerSize L N i)
        (levelFieldN A L N K U (i + 1)) (towerGaugeAverage F U (i + 1) ω) z
    rw [levelEmbedN_succ_torusBlockCenter hi]
    abel

/-- **(L3) The block-sum average is the root-covariant average plus the coarse gauge direction of
the contour potential** (the form of the linearisation of CMP 98 (1985), 17, (88)): at a
background `U` where
the tower obeys the chain rule (`exists_towerAverageDeriv_eq_comp_uniform`) and the one-step
coordinates are differentiable, for every level `i ≤ K`,
`Q^B_i(U) = Q_i(U) - D(Ū^i(U)) Λ_i(U)` (`Q^R + D̄ Λ` in Bałaban's sign of `D`). -/
theorem towerBlockSumAverage_eq_sub
    (hchain : ∀ i < K, towerAverageDeriv U i =
      (stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1))).comp
        (towerAverageDeriv U (i + 1)))
    (hV : ∀ i < K,
      DifferentiableAt ℝ (stepCoord L (towerSize L N i) (levelFieldN A L N K U (i + 1))) 0)
    {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K) :
    towerBlockSumAverage F U i Y = towerAverageDeriv U i Y -
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i) (towerContourPotential F U i Y) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerBlockSumAverage_of_le F U le_rfl, towerContourPotential_self, LinearMap.zero_apply,
      map_zero, sub_zero, ContinuousLinearMap.coe_coe]
  | of_succ i hi ih =>
    have hc : towerAverageDeriv U i Y = stepAverageDeriv L (towerSize L N i)
        (levelFieldN A L N K U (i + 1)) (towerAverageDeriv U (i + 1) Y) := by
      rw [hchain i hi]
      rfl
    have h₁ : stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (towerBlockSumAverage F U (i + 1) Y) = towerAverageDeriv U i Y -
          gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i)
            (towerContourPotential F U (i + 1) Y ∘ torusBlockCenter L (towerSize L N i)) := by
      rw [ih, stepAverageDeriv_levelFieldN_sub,
        stepAverageDeriv_levelFieldN_gaugeDirection U hi (hV i hi), hc]
    rw [towerBlockSumAverage_apply_of_lt F U hi, stepBlockSumAverage_levelFieldN_apply, h₁,
      towerContourPotential_apply_of_lt F U hi, map_add, ← levelFieldN_succ U hi, sub_sub]

end Tower

/-! ### The averages of gauge functions are those of CMP 98 (211)–(212) -/

section Identify

variable [Fintype ι] [LinearOrder ι] (F : (ι → ℤ) → Finset (List (ι × Bool)))

/-- **The linear average of gauge functions is the real form of `gaugeAverageLinear`**
(CMP 98 (1985), 17, (211)) on self-adjoint gauge functions. -/
theorem coe_stepGaugeAverage {L M : ℕ} [NeZero L] [NeZero M]
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (ω : (ι → ZMod (L * M)) → selfAdjoint A)
    (z : ι → ZMod M) :
    (stepGaugeAverage F L M V ω z : A) =
      gaugeAverageLinear F L M (Unitary.toUnits ∘ V) (fun x ↦ (ω x : A)) z := by
  rw [gaugeAverageLinear_apply]
  refine congrArg (contourAverage F L) (funext fun n ↦ funext fun Γ ↦ ?_)
  rw [unitaryConj_apply, ← map_pathHolonomy, ← map_inv, Unitary.val_toUnits_apply,
    Unitary.val_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- **Re-rooting the averages of gauge functions**: on the tower of height `K + 1`, the average
of gauge functions of every level `i ≤ K` is that of the tower of height `K` of the averaged
field `Ū`, after one average `Q'(U)`. -/
theorem towerGaugeAverage_succ_eq {L N : ℕ} (K : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (ω : (ι → ZMod (towerSize L N (K + 1))) → selfAdjoint A) :
    towerGaugeAverage F U i ω =
      towerGaugeAverage F (torusBlockAverageMap L (towerSize L N K) U) i
        (stepGaugeAverage F L (towerSize L N K) U ω) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerGaugeAverage_apply_of_lt F U (Nat.lt_succ_self K), towerGaugeAverage_self,
      towerGaugeAverage_self, levelFieldN_self, LinearMap.id_apply, LinearMap.id_apply]
  | of_succ i hi ih =>
    rw [towerGaugeAverage_apply_of_lt F U (by omega), ih, levelFieldN_succ_of_le K U (by omega),
      towerGaugeAverage_apply_of_lt F _ hi]

/-- **The average of gauge functions of level `0` is Bałaban's `Q′_K(U)`** (CMP 98 (1985), 17,
(212); `iterGaugeAverageLinear`, the linear part of the tower of averages of gauge
transformations) on self-adjoint gauge functions. -/
theorem coe_towerGaugeAverage_zero {L N : ℕ} [NeZero L] [NeZero N] (K : ℕ) :
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (z : ι → ZMod N),
      (towerGaugeAverage F U 0 ω z : A) =
        iterGaugeAverageLinear A F L N K U (fun x ↦ (ω x : A)) z := by
  induction K with
  | zero =>
    intro U ω z
    rw [towerGaugeAverage_self]
    rfl
  | succ K ih =>
    intro U ω z
    rw [towerGaugeAverage_succ_eq F K U (Nat.zero_le K), ih]
    change iterGaugeAverageLinear A F L N K (torusBlockAverageMap L (towerSize L N K) U) _ z =
      iterGaugeAverageLinear A F L N K (torusBlockAverageMap L (towerSize L N K) U)
        (gaugeAverageLinear F L (towerSize L N K) (Unitary.toUnits ∘ U) (fun x ↦ (ω x : A))) z
    exact congrFun (congrArg _ (funext fun y ↦ coe_stepGaugeAverage F U ω y)) z

end Identify

/-! ### Gauge covariance of the block-sum average (CMP 99 (3.32), (3.34)) -/

section Covariance

variable [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- **Gauge covariance of the gauge directions**: if `ω = Ad(g) ω'` on the sites, then
`D(g · W) ω (l) = Ad(g(x)) D(W) ω' (l)`, `x` the site of `l`. -/
theorem coe_gaugeDirection_gaugeTransform {X : Type*} [AddGroup X] (e : ι → X)
    (g : X → unitary A) (W : LatticeLink X ι → unitary A) {ω ω' : X → selfAdjoint A}
    (h : ∀ x, (ω x : A) = unitaryConj (g x) (ω' x)) (l : LatticeLink X ι) :
    (gaugeDirection e (gaugeTransform LatticeLink.site (LatticeLink.target e) g W) ω l : A) =
      unitaryConj (g l.site) (gaugeDirection e W ω' l) := by
  have hl : gaugeTransform LatticeLink.site (LatticeLink.target e) g W l =
      g l.site * W l * (g (l.target e))⁻¹ := rfl
  rw [coe_gaugeDirection_apply, coe_gaugeDirection_apply, h, h, hl, ← unitaryConj_apply,
    ← unitaryConj_apply, ← unitaryConj_mul_apply, inv_mul_cancel_right, unitaryConj_mul_apply,
    map_sub]

/-- **Gauge covariance of the contour potential**:
`Λ(u · V) Y (z) = Ad(u(y)) Λ(V) (Ad(u⁻¹) Y) (z)`, `y` the centre of the block of `z`. -/
theorem coe_stepContourPotential_gaugeTransform
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} (u : (ι → ZMod (L * M)) → unitary A)
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (z : ι → ZMod M) :
    (stepContourPotential F L M
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) Y z : A) =
      unitaryConj (u (torusBlockCenter L M z))
        (stepContourPotential F L M V (frameConjInv u Y) z) := by
  simp only [stepContourPotential, LinearMap.coe_mk, AddHom.coe_mk,
    pathHolonomyDeriv_gaugeTransform, contourAverage, map_sum, map_smul]

/-- **Gauge covariance of one step of the block-sum average** (CMP 99 (3.32) for `Q(V)`): at
backgrounds `V` and `V' = u · V` where the one-step coordinates are differentiable,
`Q^B(V') Y (c) = Ad(u(y)) Q^B(V) (Ad(u⁻¹) Y) (c)`, `y` the centre of the block of the site of
`c`. -/
theorem coe_stepBlockSumAverage_gaugeTransform
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero L] [NeZero M]
    (u : (ι → ZMod (L * M)) → unitary A) {V V' : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    (hV' : V' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V)
    (hdV : DifferentiableAt ℝ (stepCoord L M V) 0)
    (hdV' : DifferentiableAt ℝ (stepCoord L M V') 0)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    (stepBlockSumAverage F V' Y c : A) =
      unitaryConj (u (torusBlockCenter L M c.site))
        (stepBlockSumAverage F V (frameConjInv u Y) c) := by
  subst hV'
  rw [stepBlockSumAverage_apply, stepBlockSumAverage_apply, Pi.sub_apply, Pi.sub_apply,
    AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, map_sub,
    coe_stepAverageDeriv_gaugeTransform u V c (differentiableAt_stepCoord_apply hdV c)
      (differentiableAt_stepCoord_apply hdV' c) Y, ← unitaryConj_apply,
    torusBlockAverageMap_gaugeTransform, coe_gaugeDirection_gaugeTransform (Pi.single · 1)
      (u ∘ torusBlockCenter L M) _ (fun z ↦ coe_stepContourPotential_gaugeTransform F u V Y z) c]
  rfl

variable {L N K : ℕ} [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool)))

/-- **Gauge covariance of the block-sum average** (T. Bałaban, CMP 99 (1985), 389, (3.32) for
`Q_j(U)`, used for (3.34)): at backgrounds `U` and `u · U` where the one-step coordinates of the
averaged fields are differentiable, for every level `i ≤ K`,
`Q^B_i(u · U) Y (c) = Ad(u_i(z)) Q^B_i(U) (Ad(u⁻¹) Y) (c)`, `u_i = levelGaugeN u i` the gauge
transformation at the sites of level `i`, `z` the site of `c`; i.e.
`Q_j(U^u) R(u) A = R(u) Q_j(U) A`. -/
theorem coe_towerBlockSumAverage_gaugeTransform (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hdV : ∀ i < K,
      DifferentiableAt ℝ (stepCoord L (towerSize L N i) (levelFieldN A L N K U (i + 1))) 0)
    (hdV' : ∀ i < K, DifferentiableAt ℝ (stepCoord L (towerSize L N i) (levelFieldN A L N K
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) (i + 1))) 0)
    {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (towerBlockSumAverage F
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i Y c : A) =
      unitaryConj (levelGaugeN A L N K u i c.site)
        (towerBlockSumAverage F U i (frameConjInv u Y) c) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerBlockSumAverage_self, towerBlockSumAverage_self, LinearMap.id_apply,
      LinearMap.id_apply, levelGaugeN_self, coe_frameConjInv_apply, ← unitaryConj_apply,
      ← unitaryConj_mul_apply, mul_inv_cancel, unitaryConj_apply]
    simp
  | of_succ i hi ih =>
    set Z := towerBlockSumAverage F
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) (i + 1) Y
    have hZ : frameConjInv (levelGaugeN A L N K u (i + 1)) Z =
        towerBlockSumAverage F U (i + 1) (frameConjInv u Y) := by
      funext l
      ext
      rw [coe_frameConjInv_apply, ih, ← unitaryConj_apply, unitaryConj_inv_unitaryConj]
    have hstep := coe_stepBlockSumAverage_gaugeTransform F (L := L) (M := towerSize L N i)
      (levelGaugeN A L N K u (i + 1)) (V := levelFieldN A L N K U (i + 1))
      (levelFieldN_gaugeTransform u U (Nat.succ_le_of_lt hi)) (hdV i hi) (hdV' i hi) Z c
    rw [towerBlockSumAverage_apply_of_lt _ _ hi, towerBlockSumAverage_apply_of_lt _ _ hi]
    refine hstep.trans ?_
    rw [levelGaugeN_succ u hi c.site]
    exact congrArg (unitaryConj _) (congrArg Subtype.val (congrFun (congrArg
      (stepBlockSumAverage (L := L) (M := towerSize L N i) F (levelFieldN A L N K U (i + 1)))
      hZ) c))

end Covariance

/-! ### The witnesses: backgrounds near `1` -/

section Uniform

variable [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The one-step coordinates of the averaged fields are differentiable**, uniformly in the
volume: there is `r > 0` such that on every tower, at every background whose loops of every level
are within `r` of `1`, the one-step coordinate of every averaged field `Ū^{i+1}(U)`, `i < K`, is
differentiable at `0` (the hypothesis `hV` of `towerBlockSumAverage_gaugeDirection`). -/
theorem exists_differentiableAt_stepCoord_levelFieldN : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {i : ℕ}, i < K →
        DifferentiableAt ℝ (stepCoord L (towerSize L N i) (levelFieldN A L N K U (i + 1))) 0 := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨r, hr, fun N K _ U hU i hi ↦ ?_⟩
  set W : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → unitary A :=
    levelFieldN A L N K U (i + 1) with hW
  suffices hA : AnalyticAt ℝ (stepCoord L (towerSize L N i) W) 0 from hA.differentiableAt
  change AnalyticAt ℝ (fun Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A ↦
    fun c ↦ Unitary.argSelfAdjoint (torusBlockAverageMap L (towerSize L N i) (twistField W Y) c *
      (torusBlockAverageMap L (towerSize L N i) W c)⁻¹)) 0
  refine analyticAt_pi_iff.2 fun c ↦ AnalyticAt.of_coe_selfAdjoint ?_
  refine H (f := fun Y ↦ torusBlockAverageMap L (towerSize L N i) (twistField W Y) c *
    (torusBlockAverageMap L (towerSize L N i) W c)⁻¹) ?_ ?_
  · simp only [Submonoid.coe_mul]
    refine AnalyticAt.mul ?_ analyticAt_const
    exact analyticAt_coe_blockAverage_of_arg (Pi.single · 1) (fun hf h₀ ↦ H hf h₀) L
      (fun l ↦ analyticAt_coe_twistField W l 0) _ _ (fun t ht ↦ by
        rw [twistField_zero]
        exact hU i hi c t ht)
  · change ‖((torusBlockAverageMap L (towerSize L N i) (twistField W 0) c *
      (torusBlockAverageMap L (towerSize L N i) W c)⁻¹ : unitary A) : A) - 1‖ < r
    rw [twistField_zero, mul_inv_cancel]
    simpa using hr

/-- **(L2) and the contour potential of gauge directions, uniformly in the volume**: there is
`r > 0` such that on every tower, at every background whose loops of every level are within `r`
of `1`, for every choice of contours and every level `i ≤ K`,
`Q^B_i(U) D(U) ω = D(Ū^i(U)) Q'_i(U) ω` and `Λ_i(U) D(U) ω = ω ∘ ρ_i - Q'_i(U) ω`. -/
theorem exists_towerBlockSumAverage_gaugeDirection : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {i : ℕ}, i ≤ K →
        ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
          towerBlockSumAverage F U i (gaugeDirection (Pi.single · 1) U ω) =
              gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i)
                (towerGaugeAverage F U i ω) ∧
            towerContourPotential F U i (gaugeDirection (Pi.single · 1) U ω) =
              ω ∘ levelEmbedN L N K i - towerGaugeAverage F U i ω := by
  obtain ⟨r, hr, H⟩ := exists_differentiableAt_stepCoord_levelFieldN (ι := ι) (A := A) (L := L)
  exact ⟨r, hr, fun N K _ U hU F hF i hi ω ↦
    ⟨towerBlockSumAverage_gaugeDirection U hF (fun _ hj ↦ H N K U hU hj) hi ω,
      towerContourPotential_gaugeDirection U hF (fun _ hj ↦ H N K U hU hj) hi ω⟩⟩

/-- **(L3) uniformly in the volume**: there is `r > 0` such that on every tower, at every
background whose loops of every level are within `r` of `1`, for every choice of contours and
every level `i ≤ K`, `Q^B_i(U) = Q_i(U) - D(Ū^i(U)) Λ_i(U)`. -/
theorem exists_towerBlockSumAverage_eq_sub : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}, i ≤ K → ∀ Y : FineField ι A L N K,
        towerBlockSumAverage F U i Y = towerAverageDeriv U i Y -
          gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i)
            (towerContourPotential F U i Y) := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerAverageDeriv_eq_comp_uniform (ι := ι) (A := A) (L := L)
  obtain ⟨r₂, hr₂, H₂⟩ := exists_differentiableAt_stepCoord_levelFieldN (ι := ι) (A := A) (L := L)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ U hU F i hi Y ↦ ?_⟩
  have h₁ : TowerLoopsNear A L N K r₁ U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_left _ _)
  have h₂ : TowerLoopsNear A L N K r₂ U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_right _ _)
  exact towerBlockSumAverage_eq_sub F U (fun _ hj ↦ H₁ N K U h₁ hj) (fun _ hj ↦ H₂ N K U h₂ hj)
    hi Y

/-- **The smallness of the loops of the tower is gauge invariant**: the loops of the averaged
fields close at the block centres, and a conjugated loop is as near `1` as the loop. -/
theorem towerLoopsNear_gaugeTransform {N K : ℕ} [NeZero N] {r : ℝ}
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hU : TowerLoopsNear A L N K r U) :
    TowerLoopsNear A L N K r
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) := by
  intro i hi c t ht
  obtain ⟨-, h1, h2⟩ := mem_loopIndex.1 ht
  set g := levelGaugeN A L N K u (i + 1) (torusBlockCenter L (towerSize L N i) c.site)
  set T := pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
    (torusBlockCenter L (towerSize L N i) c.site) (blockLoopWord L c.dir t.2.1 t.2.2)
  have hT : pathHolonomy (Pi.single · 1) (levelFieldN A L N K
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) (i + 1))
      (torusBlockCenter L (towerSize L N i) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) =
        g * T * g⁻¹ := by
    have h := pathHolonomy_gaugeTransform
      (e := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N (i + 1))))
      (U := levelFieldN A L N K U (i + 1)) (levelGaugeN A L N K u (i + 1))
      (torusBlockCenter L (towerSize L N i) c.site) (blockLoopWord L c.dir t.2.1 t.2.2)
    rw [pathEnd_blockLoopWord (e := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N (i + 1))))
      h1 h2 (torusBlockCenter L (towerSize L N i) c.site)] at h
    rw [levelFieldN_gaugeTransform u U (Nat.succ_le_of_lt hi)]
    exact h
  have hg : (g : A) * ((g⁻¹ : unitary A) : A) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
  have e : ((g * T * g⁻¹ : unitary A) : A) - 1 =
      (g : A) * ((T : A) - 1) * ((g⁻¹ : unitary A) : A) := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_sub, sub_mul, mul_one, hg]
  rw [hT, e, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  exact hU i hi c t ht

/-- **Gauge covariance of the block-sum average, uniformly in the volume** (CMP 99 (3.32) for
`Q_j(U)`): there is `r > 0` such that on every tower, at every background whose loops of every
level are within `r` of `1`, for every gauge transformation `u`, every choice of contours and
every level `i ≤ K`, `Q^B_i(u · U) Y (c) = Ad(u_i(z)) Q^B_i(U) (Ad(u⁻¹) Y) (c)`. -/
theorem exists_coe_towerBlockSumAverage_gaugeTransform : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (u : (ι → ZMod (towerSize L N K)) → unitary A) (F : (ι → ℤ) → Finset (List (ι × Bool)))
        {i : ℕ}, i ≤ K → ∀ (Y : FineField ι A L N K)
          (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
        (towerBlockSumAverage F
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i Y c : A) =
          unitaryConj (levelGaugeN A L N K u i c.site)
            (towerBlockSumAverage F U i (frameConjInv u Y) c) := by
  obtain ⟨r, hr, H⟩ := exists_differentiableAt_stepCoord_levelFieldN (ι := ι) (A := A) (L := L)
  exact ⟨r, hr, fun N K _ U hU u F i hi Y c ↦ coe_towerBlockSumAverage_gaugeTransform F u U
    (fun _ hj ↦ H N K U hU hj) (fun _ hj ↦ H N K _ (towerLoopsNear_gaugeTransform u hU) hj) hi Y c⟩

end Uniform

end LatticeGauge
