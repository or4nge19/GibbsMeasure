/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintC
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevel
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexAxialBall
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal

/-!
# The constraint of a configuration with mixed data is the corrected datum

T. Bałaban, CMP 99 (1985), 75, (1.28)–(1.31) (`reference_docs/10.1007@BF01466594`, Sect. B):
for a configuration `U = U′U₀` with the averages `Ū^j(U) = V` on the retained bonds (`𝔅_k`,
(1.13); here `Ū` is the carrier's root average, CMP 109 (0.4) iterated (`levelFieldN`), not the
single-contour average CMP 98 (42) of CMP 99a), in the relative axial gauge `Ax_k(𝔅_k, U₀)`
((1.19)), and a gauge transformation `u`
whose averages `(R₀u)‾^j` (CMP 98 (78)–(80), `finestGaugeTransformAverage`) are `1` on the sets
`Λ_j` ((1.29)), the relative field `U₁ = U′^{u⁻¹} = e^{iZ}` has the source chart
`Q_j(U₀, Z) = B` on the bonds of (1.31), `B` the corrected datum (`correctedDatum`). Bałaban's
proof cites CMP 98 (87), (92), (97), (99), (105); here it is carried out on the new averages of
the carrier (`towerNewAverageUnits`, CMP 98 (63), (89)–(91)) with the reads of the chart
(`NewAverageComplexLocality`).

* `stepNewAverageUnits_gaugeTransform_field`: one step of the new averages of a gauge transform of
  the field alone (the background fixed, CMP 99a (1.17)) is conjugated by the gauge factors
  `e^{-n′(z)} v(z′) e^{n(z)}` at the end points.
* `gaugeTransformAverage_eq_one_of_eq_one`, `gaugeFactor_eq_gaugeTransformAverage`: at a block
  where the transform is axial relative to the background (CMP 98 (64), (73)), or where `v` is `1`
  on the block, the gauge factor is the average of the gauge transformation (CMP 98 (78), (82)).
* `towerNewAverageUnits_gaugeTransform_field_apply`: along the tower, on a family of links closed
  under the reads of one step, the new averages of the transform are conjugated by the averages
  `(R₀u)‾^{K-i}` of `u` (CMP 98 (88), (97), (99)).
* `towerNewAverageUnits_toUnits_apply_of_axial`: on such a family where the field is axial at
  every finer level, its new averages are its averages (CMP 98 (92) at `u = 1`).
* `exists_towerNewCoordC_eq_correctedDatum` (**reduction of CMP 99a (1.30) ⇒ (1.31)**): the chart
  of `U₁` on a retained bond of the two cases of (1.31) is the corrected datum, where every
  logarithm read lies in a ball of radius depending on `A` only. A reduction for single-contour
  choices `F n = {axialWord o n}` only (review RV81 F4): at `F = contourFamily` its axial
  hypothesis forces `Ū(U)` and `Ū(U₀)` to coincide on every link inside the blocks, which is not
  a gauge condition; the route at `contourFamily` is `NewAverageTransfer`
  (`exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq`). Even for single contours the
  root average is CMP 109 (0.4), not CMP 99a's (42).
* `mem_levelSites_or_forall_of_mem_retainedBonds`: for a domain sequence separated by
  `ϱ ≥ 2 d L` (CMP 99a (1.4)), every retained bond of a level `i < K` is of the two cases of
  (1.31); hence `exists_towerNewCoordC_eq_correctedDatum_of_lt` on every retained bond of the
  levels `i < K`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### One step -/

section Step

variable (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero L] [NeZero M]

/-- **One step of the new averages of a gauge transform of the field alone** (CMP 98 (63), (89);
CMP 99a (1.17)): the background `V₀` fixed and the field `V` transformed by `v` with values in
the units, the new average on `c` is conjugated by the gauge factors
`φ(z) = e^{-n′(z)} v(z′) e^{n(z)}` at its end points, `z′` the centre of the block of `z`, `n′`
and `n` the relative logarithmic averages of the transform and of `V`, where the loops of the
block average of `c` lie in a ball of conjugation covariance of `log` (`exists_localLog_conj`). -/
theorem stepNewAverageUnits_gaugeTransform_field {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (v : (ι → ZMod (L * M)) → Aˣ)
    (c : LatticeLink (ι → ZMod M) ι)
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ ∧
      ‖((v (torusBlockCenter L M c.site) : Aˣ) : A)‖ *
        ‖(((v (torusBlockCenter L M c.site))⁻¹ : Aˣ) : A)‖ *
        ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ) :
    stepNewAverageUnits F L M V₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V) c =
      (expUnit (-relativeLogAverageUnits (Pi.single · 1) F L V₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V)
          (torusBlockCenter L M c.site)) * v (torusBlockCenter L M c.site) *
        expUnit (relativeLogAverageUnits (Pi.single · 1) F L V₀ V
          (torusBlockCenter L M c.site))) *
      stepNewAverageUnits F L M V₀ V c *
      (expUnit (-relativeLogAverageUnits (Pi.single · 1) F L V₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V)
          (torusBlockCenter L M (c.target (Pi.single · 1)))) *
        v (torusBlockCenter L M (c.target (Pi.single · 1))) *
        expUnit (relativeLogAverageUnits (Pi.single · 1) F L V₀ V
          (torusBlockCenter L M (c.target (Pi.single · 1)))))⁻¹ := by
  have hM := unitBlockAverage_gaugeTransform hρ L V v (torusBlockCenter L M c.site) c.dir hloop
  have ht : torusBlockCenter L M c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * M)) =
      torusBlockCenter L M (c.target (Pi.single · 1)) :=
    (torusBlockCenter_add_single c.site c.dir).symm
  rw [ht] at hM
  unfold stepNewAverageUnits
  rw [hM]
  simp only [expUnit_neg]
  group

omit [NeZero L] [NeZero M] in
/-- **The average of a gauge transformation which is `1` on a block** (CMP 98 (78)): if `v` is
`1` at the centre of the block of `z` and at the ends of the chosen contours, `ṽ(z) = 1`. -/
theorem gaugeTransformAverage_eq_one_of_eq_one (V₀ : LatticeLink (ι → ZMod (L * M)) ι → Aˣ)
    (v : (ι → ZMod (L * M)) → Aˣ) (z : ι → ZMod M) (hc : v (torusBlockCenter L M z) = 1)
    (he : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      v (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) = 1) :
    gaugeTransformAverage F L M V₀ v z = 1 := by
  have h0 : gaugeTransformAverageLog F L M V₀ v z = 0 := by
    unfold gaugeTransformAverageLog
    refine (contourAverage_congr (g := fun _ _ ↦ (0 : A)) fun n hn Γ hΓ ↦ ?_).trans ?_
    · simp only [relTransport, hc, he n hn Γ hΓ, inv_one, one_mul, mul_one, mul_inv_cancel,
        Units.val_one, (localLog_spec ℂ A).2.1]
    · simp [contourAverage]
  rw [gaugeTransformAverage, h0, hc, expUnit_zero, one_mul]

omit [NeZero L] [NeZero M] in
/-- **The gauge factor is the average of the gauge transformation** (CMP 98 (73), (78), (82)):
at a block where the transform `V^v` is axial relative to the background, `V^v(Γ) = V₀(Γ)` on the
chosen contours from the centre (CMP 98 (64), CMP 99a (1.19)), or where `v` is `1` at the centre
and at the ends of the chosen contours, `e^{-n′(z)} v(z′) e^{n(z)} = ṽ(z)`
(`gaugeTransformAverage`). -/
theorem gaugeFactor_eq_gaugeTransformAverage (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ)
    (v : (ι → ZMod (L * M)) → Aˣ) (z : ι → ZMod M)
    (h : (∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        pathHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V)
          (torusBlockCenter L M z) Γ =
        pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ) ∨
      (v (torusBlockCenter L M z) = 1 ∧ ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        v (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) = 1)) :
    expUnit (-relativeLogAverageUnits (Pi.single · 1) F L V₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V)
        (torusBlockCenter L M z)) * v (torusBlockCenter L M z) *
      expUnit (relativeLogAverageUnits (Pi.single · 1) F L V₀ V (torusBlockCenter L M z)) =
    gaugeTransformAverage F L M V₀ v z := by
  rcases h with hax | ⟨hc, he⟩
  · have h0 : relativeLogAverageUnits (Pi.single · 1) F L V₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V)
        (torusBlockCenter L M z) = 0 := by
      unfold relativeLogAverageUnits
      refine (contourAverage_congr (g := fun _ _ ↦ (0 : A)) fun n hn Γ hΓ ↦ ?_).trans ?_
      · simp only [hax n hn Γ hΓ, mul_inv_cancel, Units.val_one, (localLog_spec ℂ A).2.1]
      · simp [contourAverage]
    have h1 : relativeLogAverageUnits (Pi.single · 1) F L V₀ V (torusBlockCenter L M z) =
        gaugeTransformAverageLog F L M V₀ v z := by
      unfold relativeLogAverageUnits gaugeTransformAverageLog
      refine contourAverage_congr fun n hn Γ hΓ ↦ congrArg _ (congrArg Units.val ?_)
      have hh := hax n hn Γ hΓ
      rw [pathHolonomy_gaugeTransform] at hh
      rw [relTransport, ← hh]
      group
    rw [h0, h1, neg_zero, expUnit_zero, one_mul]
    rfl
  · have h1 : relativeLogAverageUnits (Pi.single · 1) F L V₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V)
        (torusBlockCenter L M z) =
        relativeLogAverageUnits (Pi.single · 1) F L V₀ V (torusBlockCenter L M z) := by
      unfold relativeLogAverageUnits
      refine contourAverage_congr fun n hn Γ hΓ ↦ ?_
      rw [pathHolonomy_gaugeTransform, hc, he n hn Γ hΓ, one_mul, inv_one, mul_one]
    rw [h1, hc, mul_one, expUnit_neg, inv_mul_cancel,
      gaugeTransformAverage_eq_one_of_eq_one F V₀ v z hc he]

/-- **The relative logarithmic average of an axial unitary field vanishes**: if the transports
of `U` and `U₀` agree along the chosen contours from `y`, the relative logarithmic average of
their units is `0`. -/
theorem relativeLogAverageUnits_toUnits_eq_zero {X : Type*} [AddCommGroup X] {e : ι → X}
    (L' : ℕ) (U₀ U : LatticeLink X ι → unitary A) (y : X)
    (h : ∀ n ∈ blockOffsets L', ∀ Γ ∈ F n, pathHolonomy e U y Γ = pathHolonomy e U₀ y Γ) :
    relativeLogAverageUnits e F L' (Unitary.toUnits ∘ U₀) (Unitary.toUnits ∘ U) y = 0 := by
  unfold relativeLogAverageUnits
  refine (contourAverage_congr (g := fun _ _ ↦ (0 : A)) fun n hn Γ hΓ ↦ ?_).trans ?_
  · show localLog ℂ A _ = 0
    rw [← map_pathHolonomy, ← map_pathHolonomy, h n hn Γ hΓ, mul_inv_cancel, Units.val_one,
      (localLog_spec ℂ A).2.1]
  · simp [contourAverage]

/-- **One step of the new averages of a gauge transform of the field alone, by the average of the
gauge transformation** (CMP 98 (63), (82), (89)): where at each end block the transform is axial
relative to the background or `v` is `1`, the new average of `V^v` on `c` is `ṽ(c₋) Ū(V)_c ṽ(c₊)⁻¹`,
`ṽ = (R(V₀) v)‾` (`gaugeTransformAverage`). -/
theorem stepNewAverageUnits_gaugeTransform_field_eq {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (v : (ι → ZMod (L * M)) → Aˣ)
    (c : LatticeLink (ι → ZMod M) ι)
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ ∧
      ‖((v (torusBlockCenter L M c.site) : Aˣ) : A)‖ *
        ‖(((v (torusBlockCenter L M c.site))⁻¹ : Aˣ) : A)‖ *
        ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ)
    (h : ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) →
      (∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        pathHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V)
          (torusBlockCenter L M z) Γ =
        pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ) ∨
      (v (torusBlockCenter L M z) = 1 ∧ ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        v (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) = 1)) :
    stepNewAverageUnits F L M V₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V) c =
      gaugeTransformAverage F L M V₀ v c.site * stepNewAverageUnits F L M V₀ V c *
        (gaugeTransformAverage F L M V₀ v (c.target (Pi.single · 1)))⁻¹ := by
  rw [stepNewAverageUnits_gaugeTransform_field F hρ V₀ V v c hloop,
    gaugeFactor_eq_gaugeTransformAverage F V₀ V v _ (h _ (Or.inl rfl)),
    gaugeFactor_eq_gaugeTransformAverage F V₀ V v _ (h _ (Or.inr rfl))]

omit [NeZero L] [NeZero M] in
/-- **One step of the new averages of a unitary field** (CMP 98 (63), (89)): where the loops of the
block average of `c` lie in a ball on which `log` is `i` times the argument of unitaries, the new
average is `e^{-n₋} M(V)_c e^{n₊}` with the carrier's block average `M` (`torusBlockAverageMap`)
and the relative logarithmic averages `n₋ = nm`, `n₊ = np` at the end blocks. -/
theorem stepNewAverageUnits_toUnits_eq {ρ : ℝ}
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    {nm np : A}
    (hm : relativeLogAverageUnits (Pi.single · 1) F L (Unitary.toUnits ∘ V₀)
      (Unitary.toUnits ∘ V) (torusBlockCenter L M c.site) = nm)
    (hp : relativeLogAverageUnits (Pi.single · 1) F L (Unitary.toUnits ∘ V₀)
      (Unitary.toUnits ∘ V) (torusBlockCenter L M (c.target (Pi.single · 1))) = np)
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) :
    stepNewAverageUnits F L M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V) c =
      expUnit (-nm) * Unitary.toUnits (torusBlockAverageMap L M V c) * expUnit np := by
  have hM : unitBlockAverage (Pi.single · 1) L (Unitary.toUnits ∘ V) (torusBlockCenter L M c.site)
      c.dir = Unitary.toUnits (torusBlockAverageMap L M V c) := by
    refine Units.ext ?_
    rw [coe_unitBlockAverage_toUnits _ harg L V _ _ hloop, Unitary.val_toUnits_apply]
    rfl
  unfold stepNewAverageUnits
  rw [hm, hp, hM]

omit [NeZero L] [NeZero M] in
/-- **One step of the new averages of an axial unitary field is its block average** (CMP 98 (64),
(92)): if the transports of `V` and `V₀` agree along the chosen contours from both end blocks of
`c`, the normalisers vanish and the new average is `M(V)_c`. -/
theorem stepNewAverageUnits_toUnits_of_axial {ρ : ℝ}
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    (hax : ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ =
        pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) :
    stepNewAverageUnits F L M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V) c =
      Unitary.toUnits (torusBlockAverageMap L M V c) := by
  rw [stepNewAverageUnits_toUnits_eq F harg V₀ V c
    (relativeLogAverageUnits_toUnits_eq_zero F L V₀ V _ (hax _ (Or.inl rfl)))
    (relativeLogAverageUnits_toUnits_eq_zero F L V₀ V _ (hax _ (Or.inr rfl))) hloop,
    neg_zero, expUnit_zero, one_mul, mul_one]

end Step

/-! ### Along the tower -/

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool)))

/-- **The new averages of a gauge transform of the field alone, along the tower** (CMP 98 (88),
(97), (99); CMP 99a (1.17), (1.30)): on a family `S` of link sets closed under the reads of one
step, if at every end point `z` of a link of `S j` either the new average of level `j + 1` of the
transform is axial relative to the background `Ū₀^{K-j-1}` at the block of `z`, or the average
`(R₀u)‾` of level `j + 1` is `1` at the centre and the contour ends of that block, then on `S i`
the new average of level `i` of the transform by `u` is the new average of the field conjugated
by the averages `(R₀u)‾^{K-i}` (CMP 98 (78)–(80), `finestGaugeTransformAverage`) at the end
points, where the loops read lie in a ball of conjugation covariance of `log`. -/
theorem towerNewAverageUnits_gaugeTransform_field_apply {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j,
      (∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) ∧
      ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ,
          l ∈ S (j + 1))
    (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ)
    (u : (ι → ZMod (towerSize L N K)) → Aˣ)
    (hsmall : ∀ j < K, ∀ c ∈ S j, ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U₀ W (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            Aˣ) : A) - 1‖ < ρ ∧
      ‖((finestGaugeTransformAverage F L N K (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m)
          (j + 1) u (torusBlockCenter L (towerSize L N j) c.site) : Aˣ) : A)‖ *
        ‖(((finestGaugeTransformAverage F L N K
          (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m)
          (j + 1) u (torusBlockCenter L (towerSize L N j) c.site))⁻¹ : Aˣ) : A)‖ *
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U₀ W (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            Aˣ) : A) - 1‖ < ρ)
    (hcase : ∀ j < K, ∀ c ∈ S j, ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) →
      (∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ =
        pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ) ∨
      (finestGaugeTransformAverage F L N K (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m)
          (j + 1) u (torusBlockCenter L (towerSize L N j) z) = 1 ∧
        ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          finestGaugeTransformAverage F L N K
            (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (j + 1) u
            (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ) = 1))
    {i : ℕ} (hi : i ≤ K) :
    ∀ c ∈ S i, towerNewAverageUnits F U₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) i c =
      finestGaugeTransformAverage F L N K (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m)
          i u c.site * towerNewAverageUnits F U₀ W i c *
        (finestGaugeTransformAverage F L N K (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m)
          i u (c.target (Pi.single · 1)))⁻¹ := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro c _
    rw [towerNewAverageUnits_self, towerNewAverageUnits_self, finestGaugeTransformAverage_self]
    rfl
  | of_succ i hiK ih =>
    intro c hc
    have key : stepNewAverageUnits F L (towerSize L N i)
        (Unitary.toUnits ∘ levelFieldN A L N K U₀ (i + 1))
        (towerNewAverageUnits F U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) (i + 1)) c =
      stepNewAverageUnits F L (towerSize L N i)
        (Unitary.toUnits ∘ levelFieldN A L N K U₀ (i + 1))
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (finestGaugeTransformAverage F L N K
            (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (i + 1) u)
          (towerNewAverageUnits F U₀ W (i + 1))) c :=
      stepNewAverageUnits_apply_congr F (fun l hl ↦ ih l ((hS i hiK c hc).1 l hl))
        fun z hz n hn Γ hΓ l hl ↦ ⟨rfl, ih l ((hS i hiK c hc).2 z hz n hn Γ hΓ l hl)⟩
    have hdis : ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) →
        (∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          pathHolonomy (Pi.single · 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (finestGaugeTransformAverage F L N K
                (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (i + 1) u)
              (towerNewAverageUnits F U₀ W (i + 1)))
            (torusBlockCenter L (towerSize L N i) z) Γ =
          pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U₀ (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ) ∨
        (finestGaugeTransformAverage F L N K (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m)
            (i + 1) u (torusBlockCenter L (towerSize L N i) z) = 1 ∧
          ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
            finestGaugeTransformAverage F L N K
              (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (i + 1) u
              (pathEnd (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ) = 1) := by
      intro z hz
      refine (hcase i hiK c hc z hz).imp (fun hax n hn Γ hΓ ↦ ?_) id
      exact (pathHolonomy_congr fun l hl ↦
        (ih l ((hS i hiK c hc).2 z hz n hn Γ hΓ l hl)).symm).trans (hax n hn Γ hΓ)
    rw [towerNewAverageUnits_of_lt F U₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) hiK,
      towerNewAverageUnits_of_lt F U₀ W hiK, finestGaugeTransformAverage_succ _ hiK u]
    exact key.trans (stepNewAverageUnits_gaugeTransform_field_eq F hρ _ _ _ c
      (hsmall i hiK c hc) hdis)

omit [NeZero L] [NeZero N] in
/-- **The new averages of a field axial at every finer level are its averages** (CMP 98 (92) at
`u = 1`; CMP 99a (1.19)–(1.20)): on a family `S` of link sets closed under the reads of one step,
if at both end points of every link of `S j` the averaged field `Ū^{K-j-1}(U)` is axial relative
to `Ū^{K-j-1}(U₀)` (equal transports along the chosen contours from the centre of the block) and
its loops read by the block average lie in a ball on which `log` is `i` times the argument of
unitaries, then on `S i` the new average of level `i` of `U` is its average `Ū^{K-i}(U)`. -/
theorem towerNewAverageUnits_toUnits_apply_of_axial {ρ : ℝ}
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j,
      (∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) ∧
      ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ,
          l ∈ S (j + 1))
    (U₀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hax : ∀ j < K, ∀ c ∈ S j, ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) →
      ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ =
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ)
    (hloop : ∀ j < K, ∀ c ∈ S j, ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
        (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ < ρ)
    (i : ℕ) (hi : i ≤ K) :
    ∀ c ∈ S i, towerNewAverageUnits F U₀ (Unitary.toUnits ∘ U) i c =
      Unitary.toUnits (levelFieldN A L N K U i c) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro c _
    rw [towerNewAverageUnits_self, levelFieldN_self]
    rfl
  | of_succ i hiK ih =>
    intro c hc
    have key : stepNewAverageUnits F L (towerSize L N i)
        (Unitary.toUnits ∘ levelFieldN A L N K U₀ (i + 1))
        (towerNewAverageUnits F U₀ (Unitary.toUnits ∘ U) (i + 1)) c =
      stepNewAverageUnits F L (towerSize L N i)
        (Unitary.toUnits ∘ levelFieldN A L N K U₀ (i + 1))
        (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) c :=
      stepNewAverageUnits_apply_congr F (fun l hl ↦ ih l ((hS i hiK c hc).1 l hl))
        fun z hz n hn Γ hΓ l hl ↦ ⟨rfl, ih l ((hS i hiK c hc).2 z hz n hn Γ hΓ l hl)⟩
    rw [towerNewAverageUnits_of_lt F U₀ _ hiK, key, levelFieldN_succ U hiK]
    exact stepNewAverageUnits_toUnits_of_axial F harg _ _ c (hax i hiK c hc) (hloop i hiK c hc)

end Tower

/-! ### The identification (1.30) ⇒ (1.31) -/

section Identification

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- The site of level `j` of a site of level `j + 1` is its block. -/
theorem towerIndex_succ_self_eq_torusBlockIndex (j : ℕ) (x : ι → ZMod (towerSize L N (j + 1))) :
    towerIndex L N (j + 1) j x = torusBlockIndex L (towerSize L N j) x := by
  rw [towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]

/-- **The ends of the chosen contours from a block centre lie in the block.** -/
theorem torusBlockIndex_pathEnd_of_mem {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) {M : ℕ} [NeZero M] (z : ι → ZMod M) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)} (hΓ : Γ ∈ F n) :
    torusBlockIndex L M (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) = z := by
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 ((hF n).2 hΓ)
  rw [pathEnd_axialWord_of_nodup ho ho']
  exact torusBlockIndex_torusBlockCenter_add_sum z hn

variable (A L N K) in
/-- **Reduction of CMP 99a (1.30) ⇒ (1.31) to the branch of the logarithm** (T. Bałaban, CMP 99
(1985), 75, Sect. B, pp. 81–82, (1.28)–(1.31); CMP 98 (1985), 17, (87), (92), (97), (99), (105)):
there is `ρ > 0`, depending on `A` only, such that for every contour choice, domain sequence `Ω`,
background `U₀`, configuration `U` with the averages `Ū^{K-i}(U) = V` on the retained bonds
(`U ∈ 𝔅_k(𝔅_k, V)`, (1.13), `Ū` the CMP 109 (0.4) root average `levelFieldN`, not CMP 98 (42))
in the relative axial gauge `Ax_k(𝔅_k, U₀)` ((1.19): at the blocks of
every level finer than a site of `Λ_{K-i}`, the transports of `Ū(U)` and `Ū(U₀)` agree along the
chosen contours from the centre), every unitary gauge transformation `u` with `(R₀u)‾^{K-i} = 1`
on `Λ_{K-i}` for every `i` ((1.29), at the backgrounds `Ū₀^{K-j}`), and every relative field `Z`
with `U₁ = e^{iZ} = U′^{u⁻¹}` (`(e^{iZ} U₀)^u = U`), on every retained bond `b` of level `i` of the
two cases of (1.31) (each end point in `Λ_{K-i}`, or with its block of level `i + 1` in
`Λ_{K-i-1}`), if the loops read by the chart on `b` lie within `ρ` of `1`, the source chart is
the corrected datum: `Q_{K-i}(U₀, Z)_b = B_b` (`towerNewCoordC = correctedDatum`).

NOT the source statement: the branch hypotheses (every loop of `Ū(U)` and of the new averages of
`e^{iZ} U₀`, also after conjugation by `(R₀u)‾`, read on the two end blocks of `b` within `ρ` of
`1`) stand for the regularity `U ∈ 𝔘_k({Ω_j}, α₀)` and the smallness of `A` of the source, from
which they are owed (Divergences CMP102b-P4-C4); the axial gauge is the exact condition on every
chosen contour (for the single contours of CMP 98, `F n = {axialWord o n}`, it is (1.19)); the
bonds are those of the two printed cases of (1.31) and their reversal, which for a domain sequence
with large separation are all the retained bonds of the levels `i < K`.

CAVEAT (review RV81 F4): a reduction for single-contour choices `F n = {axialWord o n}` only. At
`F = contourFamily` (the family of Proposition 3) the axial hypothesis forces the averaged fields
`Ū(U)` and `Ū(U₀)` to coincide on every link inside the blocks, which is not a gauge condition, so
this theorem cannot be combined with Proposition 3 away from `U = U₀`; the route at
`contourFamily` is `NewAverageTransfer`
(`exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq`, no axial gauge). Even for single
contours the root average is CMP 109 (0.4) (`levelFieldN`), not CMP 99a's (42). -/
theorem exists_towerNewCoordC_eq_correctedDatum :
    ∃ ρ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K M ϱ Ω →
    ∀ (U₀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A),
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        levelFieldN A L N K U i b.1 = V i b) →
      (∀ i j : ℕ, i ≤ j → j < K → ∀ z : ι → ZMod (towerSize L N j),
        towerIndex L N j i z ∈ levelSites L N K Ω i → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ =
          pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ) →
    ∀ (u : (ι → ZMod (towerSize L N K)) → unitary A),
      (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
        finestGaugeTransformAverage F L N K (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m)
          i (Unitary.toUnits ∘ u) y = 1) →
    ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u)
        (expField Z * (Unitary.toUnits ∘ U₀)) = Unitary.toUnits ∘ U →
    ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      (∀ z, (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → z ∈ levelSites L N K Ω i ∨
        ((i : ℕ) < K ∧ ∀ x : ι → ZMod (towerSize L N ((i : ℕ) + 1)),
          towerIndex L N ((i : ℕ) + 1) i x = z → x ∈ levelSites L N K Ω ((i : ℕ) + 1))) →
      (∀ j < K, ∀ c ∈ towerBlockPairLinks L N b.1 j, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ < ρ) →
      (∀ j < K, ∀ c ∈ towerBlockPairLinks L N b.1 j, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
            (towerNewAverageUnits F U₀ (expField Z * (Unitary.toUnits ∘ U₀)) (j + 1))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              Aˣ) : A) - 1‖ < ρ ∧
        ‖((finestGaugeTransformAverage F L N K
            (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (j + 1) (Unitary.toUnits ∘ u)
            (torusBlockCenter L (towerSize L N j) c.site) : Aˣ) : A)‖ *
          ‖(((finestGaugeTransformAverage F L N K
            (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (j + 1) (Unitary.toUnits ∘ u)
            (torusBlockCenter L (towerSize L N j) c.site))⁻¹ : Aˣ) : A)‖ *
          ‖((pathHolonomy (Pi.single · 1)
            (towerNewAverageUnits F U₀ (expField Z * (Unitary.toUnits ∘ U₀)) (j + 1))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              Aˣ) : A) - 1‖ < ρ) →
      towerNewCoordC F U₀ i Z b.1 = correctedDatum F U₀ Ω V i b := by
  obtain ⟨ρ₁, hρ₁, _C, -, hlog⟩ := exists_localLog_conj A
  obtain ⟨ρ₂, hρ₂, -, harg⟩ := exists_ball_localLog_unitary A
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro F hF M ϱ Ω hΩ U₀ U V hV hax u hu Z hZ i b hb hloopU hsmallW
  have hρ : ∀ a : A, ‖a - 1‖ < min ρ₁ ρ₂ → ∀ w : Aˣ,
      ‖(w : A)‖ * ‖((w⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < min ρ₁ ρ₂ →
      localLog ℂ A (w * a * ((w⁻¹ : Aˣ) : A)) = w * localLog ℂ A a * ((w⁻¹ : Aˣ) : A) :=
    fun a ha w hw ↦ (hlog a (ha.trans_le (min_le_left _ _))).2.2 w
      (hw.trans_le (min_le_left _ _))
  have harg' : ∀ w : unitary A, ‖(w : A) - 1‖ < min ρ₁ ρ₂ →
      localLog ℂ A w = I • (Unitary.argSelfAdjoint w : A) :=
    fun w hw ↦ harg w (hw.trans_le (min_le_right _ _))
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  -- the end points of the links read by the chart on `b`
  have hend : ∀ j, ∀ c ∈ towerBlockPairLinks L N b.1 j, ∀ z,
      (z = c.site ∨ z = c.target (Pi.single · 1)) → (i : ℕ) ≤ j ∧
        (towerIndex L N j i z = b.1.site ∨
          towerIndex L N j i z = b.1.target (Pi.single · 1)) := by
    rintro j c ⟨hij, h₁, h₂⟩ z (rfl | rfl)
    · exact ⟨hij, h₁⟩
    · exact ⟨hij, h₂⟩
  -- such an end point is in the block of a site of some `Λ`, or is an end point of `b` whose
  -- block of the next level lies in the next `Λ`
  have hreg : ∀ j (z : ι → ZMod (towerSize L N j)), (i : ℕ) ≤ j →
      (towerIndex L N j i z = b.1.site ∨ towerIndex L N j i z = b.1.target (Pi.single · 1)) →
      (∃ i' ≤ j, towerIndex L N j i' z ∈ levelSites L N K Ω i') ∨
      (j = i ∧ (i : ℕ) < K ∧ ∀ x : ι → ZMod (towerSize L N (j + 1)),
        towerIndex L N (j + 1) j x = z → x ∈ levelSites L N K Ω (j + 1)) := by
    intro j z hij hz
    rcases hb _ hz with h | ⟨hlt, hblk⟩
    · exact Or.inl ⟨i, hij, h⟩
    · rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        exact Or.inr ⟨rfl, hlt, fun x hx ↦ hblk x (hx.trans (towerIndex_self z).symm)⟩
      · exact Or.inl ⟨(i : ℕ) + 1, h,
          hblk _ (LargeField.towerIndex_towerIndex (Nat.le_add_right _ 1) h z)⟩
  -- the configuration is its new averages on the reads of the levels below `b`
  have hD2 := towerNewAverageUnits_toUnits_apply_of_axial F harg'
    (S := fun j ↦ {c | c ∈ towerBlockPairLinks L N b.1 j ∧ ((i : ℕ) + 1 ≤ j ∨ j = K)})
    (fun j hj c hc ↦ by
      have h := towerBlockPairLinks_closed F hF b.1 j c hc.1
      have hij : (i : ℕ) ≤ j := hc.1.1
      exact ⟨fun l hl ↦ ⟨h.1 l hl, Or.inl (by omega)⟩,
        fun z hz n hn Γ hΓ l hl ↦ ⟨h.2 z hz n hn Γ hΓ l hl, Or.inl (by omega)⟩⟩)
    U₀ U
    (fun j hj c hc z hz n hn Γ hΓ ↦ by
      have hij1 : (i : ℕ) + 1 ≤ j := hc.2.resolve_right (by omega)
      obtain ⟨hij, hz'⟩ := hend j c hc.1 z hz
      rcases hreg j z hij hz' with ⟨i', hi'j, hi'⟩ | ⟨hji, -, -⟩
      · exact hax i' j hi'j hj z hi' n hn Γ hΓ
      · omega)
    (fun j hj c hc t ht ↦ hloopU j hj c hc.1 t ht)
  -- the gauge part: the new averages of `U₁ U₀` and of `U` agree on `b`
  have hG := towerNewAverageUnits_gaugeTransform_field_apply F hρ
    (fun j _ ↦ towerBlockPairLinks_closed F hF b.1 j) U₀ (expField Z * (Unitary.toUnits ∘ U₀))
    (Unitary.toUnits ∘ u) hsmallW
    (fun j hj c hc z hz ↦ by
      obtain ⟨hij, hz'⟩ := hend j c hc z hz
      rcases hreg j z hij hz' with ⟨i', hi'j, hi'⟩ | ⟨rfl, hlt, hblk⟩
      · refine Or.inl fun n hn Γ hΓ ↦ ?_
        rw [hZ]
        refine (pathHolonomy_congr
          (U := towerNewAverageUnits F U₀ (Unitary.toUnits ∘ U) (j + 1))
          (V := Unitary.toUnits ∘ levelFieldN A L N K U (j + 1))
          fun l hl ↦ hD2 (j + 1) hj l
            ⟨(towerBlockPairLinks_closed F hF b.1 j c hc).2 z hz n hn Γ hΓ l hl,
              Or.inl (by omega)⟩).trans ?_
        exact (map_pathHolonomy (X := ι → ZMod (towerSize L N (j + 1))) (e := (Pi.single · 1))
          (U := levelFieldN A L N K U (j + 1)) Unitary.toUnits _ Γ).symm.trans
          ((congrArg Unitary.toUnits (hax i' j hi'j hj z hi' n hn Γ hΓ)).trans
            (map_pathHolonomy (X := ι → ZMod (towerSize L N (j + 1))) (e := (Pi.single · 1))
              (U := levelFieldN A L N K U₀ (j + 1)) Unitary.toUnits _ Γ))
      · refine Or.inr ⟨hu _ hlt _ (hblk _ ?_), fun n hn Γ hΓ ↦ hu _ hlt _ (hblk _ ?_)⟩
        · exact (towerIndex_succ_self_eq_torusBlockIndex (L := L) (N := N) (i : ℕ) _).trans
            (torusBlockIndex_torusBlockCenter z)
        · exact (towerIndex_succ_self_eq_torusBlockIndex (L := L) (N := N) (i : ℕ) _).trans
            (torusBlockIndex_pathEnd_of_mem hF z hn hΓ))
    hiK b.1 (mem_towerBlockPairLinks_self b.1)
  have hone : ∀ z, (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) →
      finestGaugeTransformAverage F L N K (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m)
        i (Unitary.toUnits ∘ u) z = 1 := by
    intro z hz
    rcases hb z hz with h | ⟨hlt, hblk⟩
    · exact hu i hiK z h
    · rw [finestGaugeTransformAverage_succ _ hlt]
      refine gaugeTransformAverage_eq_one_of_eq_one F _ _ z (hu _ hlt _ (hblk _ ?_))
        fun n hn Γ hΓ ↦ hu _ hlt _ (hblk _ ?_)
      · exact (towerIndex_succ_self_eq_torusBlockIndex (L := L) (N := N) (i : ℕ) _).trans
          (torusBlockIndex_torusBlockCenter z)
      · exact (towerIndex_succ_self_eq_torusBlockIndex (L := L) (N := N) (i : ℕ) _).trans
          (torusBlockIndex_pathEnd_of_mem hF z hn hΓ)
  rw [hZ, hone _ (Or.inl rfl), hone _ (Or.inr rfl), one_mul, inv_one, mul_one] at hG
  -- the data part: the new average of `U` on `b` is `e^{-n(b₋)} V_b e^{n(b₊)}`
  have hdata : towerNewAverageUnits F U₀ (Unitary.toUnits ∘ U) i b.1 =
      expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F U₀ Ω V i b.1.site)) * Unitary.toUnits (V i b) *
      expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F U₀ Ω V i (b.1.target (Pi.single · 1))) := by
    rcases Nat.lt_or_ge (i : ℕ) K with hlt | hge
    · have hcl := towerBlockPairLinks_closed F hF b.1 i b.1 (mem_towerBlockPairLinks_self b.1)
      have key : stepNewAverageUnits F L (towerSize L N i)
          (Unitary.toUnits ∘ levelFieldN A L N K U₀ ((i : ℕ) + 1))
          (towerNewAverageUnits F U₀ (Unitary.toUnits ∘ U) ((i : ℕ) + 1)) b.1 =
        stepNewAverageUnits F L (towerSize L N i)
          (Unitary.toUnits ∘ levelFieldN A L N K U₀ ((i : ℕ) + 1))
          (Unitary.toUnits ∘ levelFieldN A L N K U ((i : ℕ) + 1)) b.1 :=
        stepNewAverageUnits_apply_congr F
          (fun l hl ↦ hD2 ((i : ℕ) + 1) hlt l ⟨hcl.1 l hl, Or.inl le_rfl⟩)
          fun z hz n hn Γ hΓ l hl ↦
            ⟨rfl, hD2 ((i : ℕ) + 1) hlt l ⟨hcl.2 z hz n hn Γ hΓ l hl, Or.inl le_rfl⟩⟩
      have hn' : ∀ z, (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) →
          relativeLogAverageUnits (Pi.single · 1) F L
            (Unitary.toUnits ∘ levelFieldN A L N K U₀ ((i : ℕ) + 1))
            (Unitary.toUnits ∘ levelFieldN A L N K U ((i : ℕ) + 1))
            (torusBlockCenter L (towerSize L N i) z) =
          if z ∈ levelSites L N K Ω i then 0 else retainedNormaliser F U₀ Ω V i z := by
        intro z hz
        split_ifs with hzi
        · exact relativeLogAverageUnits_toUnits_eq_zero F L _ _ _
            (hax i i le_rfl hlt z (by rw [towerIndex_self]; exact hzi))
        · obtain ⟨-, hblk⟩ := (hb z hz).resolve_left hzi
          have hK1 : (i : ℕ) + 1 < K + 1 := by omega
          have e : ∀ l' : LatticeLink (ι → ZMod (towerSize L N ((i : ℕ) + 1))) ι,
              l' ∈ retainedBonds L N K Ω (⟨(i : ℕ) + 1, hK1⟩ : Fin (K + 1)) →
              levelFieldN A L N K U ((i : ℕ) + 1) l' =
                retainedDataField U₀ Ω V ((i : ℕ) + 1) l' := by
            intro l' hl'
            unfold retainedDataField
            rw [dite_eq_left_of_eq_true (eq_true hK1), dite_eq_left_of_eq_true (eq_true hl')]
            exact hV ⟨(i : ℕ) + 1, hK1⟩ ⟨l', hl'⟩
          unfold retainedNormaliser relativeLogAverageUnits
          refine contourAverage_congr fun n hn Γ hΓ ↦ ?_
          have hl : ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N i) z) Γ,
              (Unitary.toUnits ∘ levelFieldN A L N K U ((i : ℕ) + 1)) l =
                (Unitary.toUnits ∘ retainedDataField U₀ Ω V ((i : ℕ) + 1)) l := by
            intro l hl
            obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF n).2 hΓ)
            obtain ⟨h₁, h₂⟩ :=
              torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
            have hTB := towerIndex_succ_self_eq_torusBlockIndex (ι := ι) (L := L) (N := N) (i : ℕ)
            have hs : l.site ∈ levelSites L N K Ω ((i : ℕ) + 1) := hblk _ ((hTB _).trans h₁)
            have ht : l.target (Pi.single · 1) ∈ levelSites L N K Ω ((i : ℕ) + 1) :=
              hblk _ ((hTB _).trans h₂)
            have hmem : l ∈ retainedBonds L N K Ω (⟨(i : ℕ) + 1, hK1⟩ : Fin (K + 1)) :=
              mem_retainedBonds.2 ⟨Or.inl hs, notMem_levelInnerSites_of_mem_levelSites hΩ hlt hs,
                notMem_levelInnerSites_of_mem_levelSites hΩ hlt ht⟩
            exact congrArg Unitary.toUnits (e l hmem)
          rw [show pathHolonomy (Pi.single · 1)
              (Unitary.toUnits ∘ levelFieldN A L N K U ((i : ℕ) + 1))
              (torusBlockCenter L (towerSize L N i) z) Γ = pathHolonomy (Pi.single · 1)
              (Unitary.toUnits ∘ retainedDataField U₀ Ω V ((i : ℕ) + 1))
              (torusBlockCenter L (towerSize L N i) z) Γ from pathHolonomy_congr hl]
      rw [towerNewAverageUnits_of_lt F U₀ _ hlt, ← hV i b, levelFieldN_succ U hlt]
      exact key.trans (stepNewAverageUnits_toUnits_eq F harg' _ _ b.1 (hn' _ (Or.inl rfl))
        (hn' _ (Or.inr rfl)) (hloopU i hlt b.1 (mem_towerBlockPairLinks_self b.1)))
    · have hiK' : (i : ℕ) = K := le_antisymm hiK hge
      have h₁ : b.1.site ∈ levelSites L N K Ω i :=
        (hb _ (Or.inl rfl)).resolve_right fun h ↦ absurd h.1 (not_lt.2 hge)
      have h₂ : b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i :=
        (hb _ (Or.inr rfl)).resolve_right fun h ↦ absurd h.1 (not_lt.2 hge)
      simp only [h₁, h₂, ↓reduceIte, neg_zero, expUnit_zero, one_mul, mul_one]
      rw [hD2 i hiK b.1 ⟨mem_towerBlockPairLinks_self b.1, Or.inr hiK'⟩, hV i b]
  simp only [towerNewCoordC, correctedDatum]
  rw [← hG, hdata]
  simp only [Units.val_mul, Unitary.val_toUnits_apply]

/-- **Witness: the gauge hypotheses of `exists_towerNewCoordC_eq_correctedDatum` hold** at the
background itself, `U = U₀`, `u = 1`, `Z = 0`, `V = Ū(U₀)`: the data (1.13), the relative axial
gauge (1.19), the constraints (1.29) and `(e^{iZ} U₀)^u = U`. -/
theorem towerNewCoordC_eq_correctedDatum_hypotheses_self
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      levelFieldN A L N K U₀ i b.1 = levelFieldN A L N K U₀ i b.1) ∧
    (∀ i j : ℕ, i ≤ j → j < K → ∀ z : ι → ZMod (towerSize L N j),
      towerIndex L N j i z ∈ levelSites L N K Ω i → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ =
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ) ∧
    (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
      finestGaugeTransformAverage F L N K (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m)
        i (Unitary.toUnits ∘ (1 : (ι → ZMod (towerSize L N K)) → unitary A)) y = 1) ∧
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ (1 : (ι → ZMod (towerSize L N K)) → unitary A))
        (expField (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) *
          (Unitary.toUnits ∘ U₀)) = Unitary.toUnits ∘ U₀ := by
  have h1 : Unitary.toUnits ∘ (1 : (ι → ZMod (towerSize L N K)) → unitary A) = 1 :=
    funext fun _ ↦ map_one Unitary.toUnits
  refine ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ _ ↦ rfl, fun i _ y _ ↦ ?_, ?_⟩
  · rw [h1, finestGaugeTransformAverage_one]
    rfl
  · rw [h1, gaugeTransform_one, expField_zero, one_mul]

/-- **The retained bonds of a level `i < K` are those of the two cases of (1.31)** (CMP 99a (1.4),
(1.12)–(1.13)): for a domain sequence separated by `ϱ ≥ 2 d L`, each end point of a retained bond
of a level `i < K` lies in `Λ_{K-i}`, or its whole block of level `i + 1` lies in `Λ_{K-i-1}`. -/
theorem mem_levelSites_or_forall_of_mem_retainedBonds {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * Fintype.card ι * L ≤ ϱ) {i : Fin (K + 1)} (hiK : (i : ℕ) < K)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : b ∈ retainedBonds L N K Ω i)
    (z : ι → ZMod (towerSize L N i)) (hz : z = b.site ∨ z = b.target (Pi.single · 1)) :
    z ∈ levelSites L N K Ω i ∨ ∀ x : ι → ZMod (towerSize L N ((i : ℕ) + 1)),
      towerIndex L N ((i : ℕ) + 1) i x = z → x ∈ levelSites L N K Ω ((i : ℕ) + 1) := by
  by_cases hzi : z ∈ levelSites L N K Ω i
  · exact Or.inl hzi
  refine Or.inr fun x hx ↦ ?_
  have hi : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  obtain ⟨hor, hin₁, hin₂⟩ := mem_retainedBonds.1 hb
  have hzin : z ∉ levelInnerSites L N K Ω i := by
    rcases hz with rfl | rfl
    · exact hin₁
    · exact hin₂
  -- a fine site of the block of the other end point, in `Ω_{K-i}`
  obtain ⟨y', hy'mem, hy'w⟩ : ∃ y', y' ∈ (Ω 0).filter (fun x ↦ Multiscale.layer K Ω x = K - i) ∧
      ((towerIndex L N K i y' = b.site ∧ z = b.target (Pi.single · 1)) ∨
        (towerIndex L N K i y' = b.target (Pi.single · 1) ∧ z = b.site)) := by
    rcases hz with rfl | rfl
    · obtain ⟨y', hy', e⟩ := Finset.mem_image.1 (hor.resolve_left hzi)
      exact ⟨y', hy', Or.inr ⟨e, rfl⟩⟩
    · obtain ⟨y', hy', e⟩ := Finset.mem_image.1 (hor.resolve_right hzi)
      exact ⟨y', hy', Or.inl ⟨e, rfl⟩⟩
  obtain ⟨hy'0, hy'l⟩ := Finset.mem_filter.1 hy'mem
  have hy'in : y' ∈ Ω (K - (i : ℕ)) := (hΩ.mem_iff_le_layer (Nat.sub_le _ _) hy'0).2 hy'l.ge
  -- a fine site of the block of `x`
  have hi1 : (i : ℕ) + 1 ≤ K := hiK
  obtain ⟨y, hy⟩ := exists_towerIndex_eq (L := L) (N := N) hi1 x
  have hyz : towerIndex L N K i y = z := by
    rw [← LargeField.towerIndex_towerIndex (Nat.le_add_right _ 1) hi1 y, hy, hx]
  have hdist : torusDist y y' ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - (i : ℕ)) -
      Fintype.card ι := by
    rcases hy'w with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact torusDist_le_of_towerIndex_eq_or hi b h₁ (Or.inr (hyz.trans h₂))
    · rw [torusDist_comm]
      exact torusDist_le_of_towerIndex_eq_or hi b (hyz.trans h₂) (Or.inr h₁)
  have hyin : y ∈ Ω (K - (i : ℕ) - 1) := by
    by_contra hnot
    have hsep := hΩ.separated (K - (i : ℕ) - 1) (by omega) y hnot y'
      (by rwa [show K - (i : ℕ) - 1 + 1 = K - (i : ℕ) by omega])
    have hd₁ := Multiscale.dist_le_torusDist y y'
    have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨b.dir⟩
    have hP : (0 : ℝ) ≤ (L : ℝ) ^ (K - (i : ℕ) - 1) := by positivity
    have hpow : (L : ℝ) ^ (K - (i : ℕ)) = L * (L : ℝ) ^ (K - (i : ℕ) - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h₁ : 2 * Fintype.card ι * L * (L : ℝ) ^ (K - (i : ℕ) - 1) ≤
        ϱ * (L : ℝ) ^ (K - (i : ℕ) - 1) := mul_le_mul_of_nonneg_right hϱ hP
    have h₂ : ((Fintype.card ι : ℝ) + 1) * (L * (L : ℝ) ^ (K - (i : ℕ) - 1)) ≤
        2 * Fintype.card ι * L * (L : ℝ) ^ (K - (i : ℕ) - 1) := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) + 1 ≤ 2 * Fintype.card ι by
        linarith) (mul_nonneg hL0 hP)
      linarith
    rw [hpow] at hdist
    linarith
  have hy0 : y ∈ Ω 0 := hΩ.antitone_le (Nat.zero_le _) (by omega) hyin
  have hynot : y ∉ Ω (K - (i : ℕ)) := by
    intro hyK
    have hl := (hΩ.mem_iff_le_layer (Nat.sub_le _ _) hy0).1 hyK
    rcases Nat.eq_or_lt_of_le hl with h | h
    · exact hzi (hyz ▸ (mem_levelSites_towerIndex_iff hΩ hi y).2 ⟨hy0, h.symm⟩)
    · exact hzin (hyz ▸ (mem_levelInnerSites_towerIndex_iff hΩ hi y).2 ⟨hy0, h⟩)
  have hlay : Multiscale.layer K Ω y = K - ((i : ℕ) + 1) := by
    have h₁ := (hΩ.mem_iff_le_layer (by omega) hy0).1 hyin
    have h₂ := mt (hΩ.mem_iff_le_layer (Nat.sub_le _ _) hy0).2 hynot
    omega
  rw [← hy]
  exact (mem_levelSites_towerIndex_iff hΩ hi1 y).2 ⟨hy0, hlay⟩

variable (A L N K) in
/-- **Reduction of CMP 99a (1.30) ⇒ (1.31) to the branch of the logarithm, on every retained bond
of the levels `i < K`**: `exists_towerNewCoordC_eq_correctedDatum` for a domain sequence separated
by `ϱ ≥ 2 d L` (CMP 99a (1.4), `ϱ = R M₁` large), where every retained bond of a level `i < K` is
of the two cases of (1.31) (`mem_levelSites_or_forall_of_mem_retainedBonds`). NOT the source
statement: the branch hypotheses, as in `exists_towerNewCoordC_eq_correctedDatum`; the separation
`2 d L ≤ ϱ` is ours (the source's `R M₁` is large). CAVEAT (review RV81 F4), as there: a reduction
for single-contour choices only (at `contourFamily` the axial hypothesis forces the averaged fields
to coincide inside the blocks; the route at `contourFamily` is `NewAverageTransfer`), and the root
average is CMP 109 (0.4), not CMP 99a's (42). -/
theorem exists_towerNewCoordC_eq_correctedDatum_of_lt :
    ∃ ρ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K M ϱ Ω → 2 * Fintype.card ι * L ≤ ϱ →
    ∀ (U₀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A),
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        levelFieldN A L N K U i b.1 = V i b) →
      (∀ i j : ℕ, i ≤ j → j < K → ∀ z : ι → ZMod (towerSize L N j),
        towerIndex L N j i z ∈ levelSites L N K Ω i → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ =
          pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ) →
    ∀ (u : (ι → ZMod (towerSize L N K)) → unitary A),
      (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
        finestGaugeTransformAverage F L N K (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m)
          i (Unitary.toUnits ∘ u) y = 1) →
    ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u)
        (expField Z * (Unitary.toUnits ∘ U₀)) = Unitary.toUnits ∘ U →
    ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)), (i : ℕ) < K →
      (∀ j < K, ∀ c ∈ towerBlockPairLinks L N b.1 j, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ < ρ) →
      (∀ j < K, ∀ c ∈ towerBlockPairLinks L N b.1 j, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
            (towerNewAverageUnits F U₀ (expField Z * (Unitary.toUnits ∘ U₀)) (j + 1))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              Aˣ) : A) - 1‖ < ρ ∧
        ‖((finestGaugeTransformAverage F L N K
            (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (j + 1) (Unitary.toUnits ∘ u)
            (torusBlockCenter L (towerSize L N j) c.site) : Aˣ) : A)‖ *
          ‖(((finestGaugeTransformAverage F L N K
            (fun m ↦ Unitary.toUnits ∘ levelFieldN A L N K U₀ m) (j + 1) (Unitary.toUnits ∘ u)
            (torusBlockCenter L (towerSize L N j) c.site))⁻¹ : Aˣ) : A)‖ *
          ‖((pathHolonomy (Pi.single · 1)
            (towerNewAverageUnits F U₀ (expField Z * (Unitary.toUnits ∘ U₀)) (j + 1))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              Aˣ) : A) - 1‖ < ρ) →
      towerNewCoordC F U₀ i Z b.1 = correctedDatum F U₀ Ω V i b := by
  obtain ⟨ρ, hρ, H⟩ := exists_towerNewCoordC_eq_correctedDatum (ι := ι) A L N K
  exact ⟨ρ, hρ, fun F hF {M ϱ Ω} hΩ hϱ U₀ U V hV hax u hu Z hZ i b hiK ↦
    H F hF hΩ U₀ U V hV hax u hu Z hZ i b fun z hz ↦
      (mem_levelSites_or_forall_of_mem_retainedBonds hΩ hϱ hiK b.2 z hz).imp_right
        fun h ↦ ⟨hiK, h⟩⟩

end Identification

end LatticeGauge
