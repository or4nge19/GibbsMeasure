/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainClass
public import GibbsMeasure.Model.LatticeGauge.LargeField.RelativeAxialGaugeSupport
public import GibbsMeasure.Model.LatticeGauge.SmallFieldStepRegularClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorusJoint

/-!
# Joint witnesses of the axial-gauge estimate on a domain sequence

Joint witnesses of the premises of `norm_finestAverage_sub_le_of_isDomainRelativeAxial` and of
`exists_norm_finestAverage_sub_le_of_mem_domainRegularSet`, on the `SU(2)` tower `d = 2`, `L = 2`,
`N = 3`, `K = 1`, at the curved field with values `e^{isσ¹}` and `e^{isσ²}` along the two
directions.

* `exists_premises_mem_domainRegularSet_of_eq`: the premises on the class, at `U = U₀`.
* `exists_premises_isDomainRelativeAxial_of_eq`: the premises with the stencil, at `U = U₀`.
* `exists_premises_mem_domainRegularSet_of_ne`, `exists_premises_isDomainRelativeAxial_of_ne`: the
  same premises at a gauge transform `U ≠ U₀` of `U₀` supported outside `Ω_1`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- The plaquettes of the special unitary field with values `e^{isσ¹}` along the direction `0`
and `e^{isσ²}` along the direction `1` are within `8 s²` of `1`, for `0 ≤ s ≤ 1`. -/
theorem norm_plaquetteHolonomy_pauliChar_sub_one_le {X : Type*} [AddCommGroup X]
    (e : Fin 2 → X) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (q : LatticePlaquette X (Fin 2)) :
    ‖((plaquetteHolonomy e (fun l : LatticeLink X (Fin 2) ↦
        if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s) q :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 8 * s ^ 2 := by
  have hF : ∀ γ : Fin 2, ‖((Matrix.specialUnitaryGroup.toUnitary
      (if γ = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s) :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * s := by
    intro γ
    split_ifs
    · exact Matrix.norm_pauliChar_sub_one_le 0 hs0 hs1
    · exact Matrix.norm_pauliChar_sub_one_le 1 hs0 hs1
  have h : ‖((plaquetteHolonomy e (fun l : LatticeLink X (Fin 2) ↦
      Matrix.specialUnitaryGroup.toUnitary
        (if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s)) q :
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * (2 * s) ^ 2 :=
    norm_plaquetteHolonomy_const_sub_one_le e (fun γ ↦ Matrix.specialUnitaryGroup.toUnitary
      (if γ = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s)) hF q
  have hq : plaquetteHolonomy e (fun l : LatticeLink X (Fin 2) ↦
      Matrix.specialUnitaryGroup.toUnitary
        (if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s)) q =
      Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy e (fun l : LatticeLink X (Fin 2) ↦
        if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s) q) := by
    simp only [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  rw [hq] at h
  have h' : ‖((plaquetteHolonomy e (fun l : LatticeLink X (Fin 2) ↦
      if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s) q :
        Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          2 * (2 * s) ^ 2 := h
  linarith [h']

/-- The plaquette in the plane `(0, 1)` of the special unitary field with values `e^{isσ¹}`,
`e^{isσ²}` along the two directions is not `1` when `sin s ≠ 0`. -/
theorem plaquetteHolonomy_pauliChar_ne_one {X : Type*} [AddCommGroup X] (e : Fin 2 → X)
    {s : ℝ} (hs : Real.sin s ≠ 0) (x : X) :
    plaquetteHolonomy e (fun l : LatticeLink X (Fin 2) ↦
      if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s)
        ⟨x, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
  intro hx
  have hP : plaquetteHolonomy e (fun l : LatticeLink X (Fin 2) ↦
      if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s)
        ⟨x, 0, 1, Fin.zero_lt_one⟩ =
      Matrix.pauliChar 0 s * Matrix.pauliChar 1 s * (Matrix.pauliChar 0 s)⁻¹ *
        (Matrix.pauliChar 1 s)⁻¹ := rfl
  rw [hP] at hx
  have hgh : Matrix.pauliChar 0 s * Matrix.pauliChar 1 s =
      Matrix.pauliChar 1 s * Matrix.pauliChar 0 s := by
    calc Matrix.pauliChar 0 s * Matrix.pauliChar 1 s =
        Matrix.pauliChar 0 s * Matrix.pauliChar 1 s * (Matrix.pauliChar 0 s)⁻¹ *
          (Matrix.pauliChar 1 s)⁻¹ * (Matrix.pauliChar 1 s * Matrix.pauliChar 0 s) := by group
      _ = _ := by rw [hx, one_mul]
  exact Matrix.pauliChar_zero_mul_pauliChar_one_ne hs
    (by rw [← Submonoid.coe_mul, hgh, Submonoid.coe_mul])

/-- **Small constants for the witnesses**: for `C₀ ≥ 0` and `ϖ₀ > 0` there are `α > 0` and
`s ∈ [0, 1]` with `C₀ α ≤ 1/3`, `2 α ≤ ϖ₀`, `576 α < 2`, `sin s ≠ 0` and `8 s² < α / 4`. -/
theorem exists_pos_witness_constants (C₀ ϖ₀ : ℝ) (hC₀ : 0 ≤ C₀) (hϖ₀ : 0 < ϖ₀) :
    ∃ α s : ℝ, 0 < α ∧ C₀ * α ≤ 1 / 3 ∧ 2 * α ≤ ϖ₀ ∧ 576 * α < 2 ∧ 0 ≤ s ∧ s ≤ 1 ∧
      Real.sin s ≠ 0 ∧ 8 * s ^ 2 < α / 4 := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1 / 3) C₀
  obtain ⟨α, hα0, hαc, hαϖ, hα1⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ c ∧ α ≤ ϖ₀ / 2 ∧ α ≤ 1 / 1000 :=
    ⟨min (min c (ϖ₀ / 2)) (1 / 1000), lt_min (lt_min hc0 (by linarith)) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  refine ⟨α, α / 32, hα0, (mul_le_mul_of_nonneg_left hαc hC₀).trans hc.le, by linarith,
    by linarith, by positivity, by linarith, ?_, ?_⟩
  · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])).ne'
  · nlinarith [mul_pos hα0 (show (0 : ℝ) < 32 - α by linarith)]

/-- **The field `e^{isσ¹}`, `e^{isσ²}` along the two directions is in the regularity class** at
the constant plaquette threshold `α` and the zero link observable, when `8 s² < α L^{-2k}`. -/
theorem toUnitaryLevelField_pauliChar_mem_domainRegularSet {L N K : ℕ} (hL : 1 ≤ L)
    {s α : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hα : 0 ≤ α)
    (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize L N K))) (k : ℕ)
    (Y : Set (Fin 2 → ZMod (towerSize L N K))) (hsα : 8 * s ^ 2 < α * levelSpacing L k ^ 2) :
    toUnitaryLevelField (fun l : LatticeLink (Fin 2 → ZMod (towerSize L N K)) (Fin 2) ↦
        if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s) ∈
      domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) L (fun _ ↦ α) (fun _ ↦ 1) Ω k Y := by
  refine ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩
  · rw [plaquetteHolonomy_toUnitaryLevelField]
    refine (norm_plaquetteHolonomy_pauliChar_sub_one_le (Pi.single · 1) hs0 hs1 p).trans_lt
      (hsα.trans_le ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelSpacing_pos (by omega) _).le
      (levelSpacing_anti hL (plaquetteLayer_le _ k Ω p)) 2) hα
  · exact (norm_zero (E := Matrix (Fin 2) (Fin 2) ℂ)).trans_lt
      (mul_pos one_pos (pow_pos (levelSpacing_pos (by omega) _) 3))

/-- **Joint witness of the premises of `exists_norm_finestAverage_sub_le_of_mem_domainRegularSet`
at `U = U₀`** (said first: the fields are equal, so the estimate is trivial there), for all
constants `C₀ ≥ 0`, `ϖ₀ > 0`, on the `SU(2)` tower `d = L = 2`, `N = 3`, `K = 1`, `Ω_j` the torus.
Exercises: (i) premise satisfiability; (iii) non-degeneracy: `U₀` is curved. Regime-dependent:
`C₀ α ≤ 1/3`, `2 α ≤ ϖ₀` and `n (2 (d + 1) L)² 2α < 2`, met by a small `α`. -/
theorem exists_premises_mem_domainRegularSet_of_eq (C₀ ϖ₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hϖ₀ : 0 < ϖ₀) :
    ∃ (α : ℝ) (U₀ : LevelField (Fin 2) (Fin 2) 2 3 1),
      IsDomainSequence 2 3 1 1 6 (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) ∧
      ((Fintype.card (Fin 2) : ℝ) + 1) * ((2 : ℕ) : ℝ) ≤ 6 ∧ 0 ≤ α ∧ C₀ * α ≤ 1 / 3 ∧
      2 * α ≤ ϖ₀ ∧
      (Fintype.card (Fin 2) : ℝ) *
        (((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2 * (2 * α)) < 2 ∧
      IsDomainRelativeAxial (1 / 4)
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) U₀ U₀ ∧
      (∀ (i : Fin (1 + 1)) (b : ↥(retainedBonds 2 3 1
          (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) i)),
        ‖(mixedData (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) U₀ i b :
          Matrix (Fin 2) (Fin 2) ℂ) -
          mixedData (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) U₀ i b‖ ≤ 0) ∧
      toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) 1 Set.univ ∧
      plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
  obtain ⟨α, s, hα0, hCα, hϖ, h576, hs0, hs1, hsin, hsα⟩ :=
    exists_pos_witness_constants C₀ ϖ₀ hC₀ hϖ₀
  have hls : (α : ℝ) * levelSpacing 2 1 ^ 2 = α / 4 := by
    simp only [levelSpacing]
    push_cast
    ring
  have hn : (Fintype.card (Fin 2) : ℝ) *
      (((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2 * (2 * α)) = 576 * α := by
    simp only [Fintype.card_fin]
    push_cast
    ring
  refine ⟨α, fun l ↦ if l.dir = 0 then Matrix.pauliChar 0 s else Matrix.pauliChar 1 s,
    isDomainSequence_univ 1 1 6, by norm_num, hα0.le, hCα, hϖ, by rw [hn]; exact h576,
    isDomainRelativeAxial_self (by norm_num) _ _, fun _ _ ↦ by simp, ?_,
    plaquetteHolonomy_pauliChar_ne_one _ hsin 0⟩
  exact toUnitaryLevelField_pauliChar_mem_domainRegularSet (by norm_num) hs0 hs1 hα0.le _ 1 _
    (by rw [hls]; exact hsα)

/-- **Joint witness of the premises of `norm_finestAverage_sub_le_of_isDomainRelativeAxial` at
`U = U₀`** (said first: the fields are equal), on the same tower; the stencil is produced by CMP 98
Proposition 2 and the last conjunct is the theorem at these data.
Exercises: (i) premise satisfiability; (iii) non-degeneracy: `U₀` is curved. Regime-dependent:
`a₀ = 2α` and `n (2 (d + 1) L)² a₀ < 2`. -/
theorem exists_premises_isDomainRelativeAxial_of_eq :
    ∃ (a₀ : ℝ) (U₀ : LevelField (Fin 2) (Fin 2) 2 3 1),
      IsDomainSequence 2 3 1 1 6 (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) ∧
      ((Fintype.card (Fin 2) : ℝ) + 1) * ((2 : ℕ) : ℝ) ≤ 6 ∧ 0 ≤ a₀ ∧
      (Fintype.card (Fin 2) : ℝ) * (((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2 * a₀) < 2 ∧
      IsDomainRelativeAxial (1 / 4)
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) U₀ U₀ ∧
      (∀ (i : Fin (1 + 1)) (b : ↥(retainedBonds 2 3 1
          (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) i)),
        ‖(mixedData (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) U₀ i b :
          Matrix (Fin 2) (Fin 2) ℂ) -
          mixedData (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) U₀ i b‖ ≤ 0) ∧
      (∀ j < 1, ∀ (z : Fin 2 → ZMod (towerSize 2 3 j)) (μ : Fin 2) (J : ℕ), 1 - (j + 1) ≤ J →
        J ≤ 1 → (∀ x : Fin 2 → ZMod (towerSize 2 3 1), towerIndex 2 3 1 j x = z ∨
          towerIndex 2 3 1 j x = z + Pi.single μ 1 →
            x ∈ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) →
        IsPlaquetteBoundOver 2 (towerSize 2 3 j) {z, z + Pi.single μ 1}
            (a₀ * (((2 : ℕ) : ℝ) ^ 2)⁻¹ ^ (J - (1 - (j + 1))))
            (toUnitaryField (finestAverage 2 3 (j + 1) U₀)) ∧
          IsPlaquetteBoundOver 2 (towerSize 2 3 j) {z, z + Pi.single μ 1}
            (a₀ * (((2 : ℕ) : ℝ) ^ 2)⁻¹ ^ (J - (1 - (j + 1))))
            (toUnitaryField (finestAverage 2 3 (j + 1) U₀))) ∧
      plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      ∀ i ≤ 1, ∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 3 i)) (Fin 2),
        (c.site ∈ domainCoarseSites (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) i ∨
          c.target (Pi.single · 1) ∈
            domainCoarseSites (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 3 1)))) i) →
        ‖(finestAverage 2 3 i U₀ c : Matrix (Fin 2) (Fin 2) ℂ) - finestAverage 2 3 i U₀ c‖ ≤
          (1 + ((2 + Fintype.card (Fin 2) * 2 : ℕ) : ℝ)) * 0 +
            256 * (Fintype.card (Fin 2) + 1 : ℝ) ^ 3 * ((2 : ℕ) : ℝ) ^ 3 *
              (a₀ / (1 - (((2 : ℕ) : ℝ) ^ 2)⁻¹)) := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ :=
    exists_isPlaquetteBoundOver_finestAverage_of_layer (ι := Fin 2) (n := Fin 2) (le_refl 2)
  obtain ⟨α, U₀, hΩ, hϱ, hα, hCα, hϖ, hn, hax, hdata, hU, hne⟩ :=
    exists_premises_mem_domainRegularSet_of_eq C₀ ϖ₀ hC₀ hϖ₀
  have hp := h 3 1 (fun _ ↦ univ) le_rfl U₀ α hα hCα hϖ fun J hJ q hq ↦
    norm_plaquetteHolonomy_sub_one_le_of_toUnitaryLevelField_mem hΩ hα
      (Set.subset_univ _) hU hJ hq
  refine ⟨2 * α, U₀, hΩ, hϱ, mul_nonneg zero_le_two hα, hn, hax, hdata,
    fun j hj z μ J hJ hJK hz ↦ ⟨hp j hj z μ J hJ hJK hz, hp j hj z μ J hJ hJK hz⟩, hne,
    fun i hi c hc ↦ ?_⟩
  exact norm_finestAverage_sub_le_of_isDomainRelativeAxial (le_refl 2) hΩ hϱ (by norm_num)
    (mul_nonneg zero_le_two hα) le_rfl hn hax hdata
    (fun j hj z μ J hJ hJK hz ↦ ⟨hp j hj z μ J hJ hJK hz, hp j hj z μ J hJ hJK hz⟩) hi c hc

/-- **The whole torus, then the cube `[0, 2)²`**: a domain sequence of depth `1` on the `SU(2)`
tower `L = 2`, `N = 3` (`isDomainSequence_univ_cube_empty`), with `(2, 0) ∉ Ω_1` and `0 ∈ Ω_1`. -/
theorem exists_isDomainSequence_cube_two :
    ∃ Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 3 1)), IsDomainSequence 2 3 1 1 6 Ω ∧
      (![2, 0] : Fin 2 → ZMod (towerSize 2 3 1)) ∉ Ω 1 ∧
      (0 : Fin 2 → ZMod (towerSize 2 3 1)) ∈ Ω 1 := by
  refine ⟨_, isDomainSequence_univ_cube_empty 1 6, ?_, ?_⟩
  · change (![2, 0] : Fin 2 → ZMod (towerSize 2 3 1)) ∉
      univ.filter fun x : Fin 2 → ZMod (towerSize 2 3 1) ↦ ∀ μ, (x μ).val / (1 * 2) = 0
    rw [Finset.mem_filter, not_and]
    exact fun _ h ↦ absurd (h 0) (by decide)
  · change (0 : Fin 2 → ZMod (towerSize 2 3 1)) ∈
      univ.filter fun x : Fin 2 → ZMod (towerSize 2 3 1) ↦ ∀ μ, (x μ).val / (1 * 2) = 0
    simp

omit [Fintype ι] [LinearOrder ι] in
/-- **A gauge transformation by `g ≠ 1` at one site moves the field**: on a link from that site
whose end point is another site, `u · V` is `g V`. -/
theorem gaugeTransform_ite_ne_self {X G : Type*} [AddCommGroup X] [DecidableEq X] [Group G]
    (e : ι → X) {p : X} {μ : ι} (hp : p + e μ ≠ p) {g : G} (hg : g ≠ 1)
    (V : LatticeLink X ι → G) :
    gaugeTransform LatticeLink.site (LatticeLink.target e) (fun y ↦ if y = p then g else 1) V ≠
      V := by
  intro he
  have h1 : (⟨p, μ⟩ : LatticeLink X ι).site = p := rfl
  have h2 : ¬((⟨p, μ⟩ : LatticeLink X ι).target e = p) := hp
  have key : gaugeTransform LatticeLink.site (LatticeLink.target e)
      (fun y ↦ if y = p then g else 1) V ⟨p, μ⟩ = g * V ⟨p, μ⟩ := by
    rw [gaugeTransform_apply, ite_eq_left h1, ite_eq_right h2, inv_one, mul_one]
  exact hg (mul_right_cancel ((key.symm.trans (congrFun he ⟨p, μ⟩)).trans (one_mul _).symm))

/-- **A gauge transformation supported at `(2, 0)` outside `Ω_1` moves a field and is trivial on
`Ω_1`**, for `g ≠ 1`. -/
theorem exists_gaugeTransform_ne_self_of_notMem
    {Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 3 1))}
    (hp : (![2, 0] : Fin 2 → ZMod (towerSize 2 3 1)) ∉ Ω 1)
    {g : Matrix.specialUnitaryGroup (Fin 2) ℂ} (hg : g ≠ 1)
    (U₀ : LevelField (Fin 2) (Fin 2) 2 3 1) :
    ∃ u : (Fin 2 → ZMod (towerSize 2 3 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (∀ y ∈ Ω 1, u y = 1) ∧
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀ ≠ U₀ :=
  ⟨fun y ↦ if y = ![2, 0] then g else 1,
    fun y hy ↦ ite_eq_right fun he : y = ![2, 0] ↦ hp (he ▸ hy),
    gaugeTransform_ite_ne_self (μ := 0) _ (by decide) hg U₀⟩

/-- **Joint witness of the premises of `exists_norm_finestAverage_sub_le_of_mem_domainRegularSet`
at `U ≠ U₀`**, for all constants `C₀ ≥ 0`, `ϖ₀ > 0`: `Ω_1` the cube `[0, 2)²`, `U` the gauge
transform of the curved `U₀` by `e^{isσ¹}` at `(2, 0) ∉ Ω_1`, `a₁ = 2`.
Exercises: (i) premise satisfiability; (iii) non-degeneracy: `U ≠ U₀`, `U₀` is curved and
`0 ∈ Ω_1`. The bound `a₁ = 2` is the trivial one for `SU(2)`. Regime-dependent: as at `U = U₀`. -/
theorem exists_premises_mem_domainRegularSet_of_ne (C₀ ϖ₀ : ℝ) (hC₀ : 0 ≤ C₀) (hϖ₀ : 0 < ϖ₀) :
    ∃ (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 3 1))) (α : ℝ)
      (U₀ U : LevelField (Fin 2) (Fin 2) 2 3 1),
      IsDomainSequence 2 3 1 1 6 Ω ∧ ((Fintype.card (Fin 2) : ℝ) + 1) * ((2 : ℕ) : ℝ) ≤ 6 ∧
      0 ≤ α ∧ C₀ * α ≤ 1 / 3 ∧ 2 * α ≤ ϖ₀ ∧
      (Fintype.card (Fin 2) : ℝ) *
        (((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2 * (2 * α)) < 2 ∧
      IsDomainRelativeAxial (1 / 4) Ω U₀ U ∧
      (∀ (i : Fin (1 + 1)) (b : ↥(retainedBonds 2 3 1 Ω i)),
        ‖(mixedData Ω U i b : Matrix (Fin 2) (Fin 2) ℂ) - mixedData Ω U₀ i b‖ ≤ 2) ∧
      toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) Ω 1 Set.univ ∧
      toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) Ω 1 Set.univ ∧
      U ≠ U₀ ∧ plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      (0 : Fin 2 → ZMod (towerSize 2 3 1)) ∈ Ω 1 := by
  obtain ⟨α, s, hα0, hCα, hϖ, h576, hs0, hs1, hsin, hsα⟩ :=
    exists_pos_witness_constants C₀ ϖ₀ hC₀ hϖ₀
  obtain ⟨Ω, hΩ, hp, h0⟩ := exists_isDomainSequence_cube_two
  have hls : (α : ℝ) * levelSpacing 2 1 ^ 2 = α / 4 := by
    simp only [levelSpacing]
    push_cast
    ring
  have hn : (Fintype.card (Fin 2) : ℝ) *
      (((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2 * (2 * α)) = 576 * α := by
    simp only [Fintype.card_fin]
    push_cast
    ring
  have hg : Matrix.pauliChar 0 s ≠ 1 := fun he ↦
    Matrix.pauliChar_zero_mul_pauliChar_one_ne hsin (by rw [he]; simp)
  obtain ⟨U₀, hU₀, hcurv⟩ : ∃ U₀ : LevelField (Fin 2) (Fin 2) 2 3 1,
      toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α)
        (fun _ ↦ 1) Ω 1 Set.univ ∧
      plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 :=
    ⟨_, toUnitaryLevelField_pauliChar_mem_domainRegularSet (L := 2) (N := 3) (K := 1)
      (by norm_num) hs0 hs1 hα0.le Ω 1 Set.univ (by rw [hls]; exact hsα),
      plaquetteHolonomy_pauliChar_ne_one _ hsin 0⟩
  obtain ⟨u, hu, hne⟩ := exists_gaugeTransform_ne_self_of_notMem hp hg U₀
  have hU : toUnitaryLevelField
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀) ∈
        domainRegularSet (Pi.single · 1) (fun _ _ ↦ 0) 2 (fun _ ↦ α) (fun _ ↦ 1) Ω 1 Set.univ :=
    (toUnitaryLevelField_gaugeTransform_mem_domainRegularSet_iff
      (S := fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ _ _ ↦ rfl) u U₀).2 hU₀
  have hax := isDomainRelativeAxial_gaugeTransform_of_forall_mem hΩ
    (by norm_num : (0 : ℝ) < 1 / 4) U₀ u hu
  exact ⟨Ω, α, U₀, _, hΩ, by norm_num, hα0.le, hCα, hϖ, by rw [hn]; exact h576, hax,
    fun _ _ ↦ norm_coe_sub_coe_le_two _ _, hU₀, hU, hne, hcurv, h0⟩

/-- **Joint witness of the premises of `norm_finestAverage_sub_le_of_isDomainRelativeAxial` at
`U ≠ U₀`**: the data of `exists_premises_mem_domainRegularSet_of_ne` with the stencil produced by
CMP 98 Proposition 2; the last conjunct is the theorem at these data.
Exercises: (i) premise satisfiability; (iii) non-degeneracy: `U ≠ U₀`, `U₀` is curved and
`0 ∈ Ω_1`. The bound `a₁ = 2` is the trivial one for `SU(2)`: the dependence on `a₁` is not
exercised. -/
theorem exists_premises_isDomainRelativeAxial_of_ne :
    ∃ (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 3 1))) (a₀ : ℝ)
      (U₀ U : LevelField (Fin 2) (Fin 2) 2 3 1),
      IsDomainSequence 2 3 1 1 6 Ω ∧ ((Fintype.card (Fin 2) : ℝ) + 1) * ((2 : ℕ) : ℝ) ≤ 6 ∧
      0 ≤ a₀ ∧
      (Fintype.card (Fin 2) : ℝ) * (((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2 * a₀) < 2 ∧
      IsDomainRelativeAxial (1 / 4) Ω U₀ U ∧
      (∀ (i : Fin (1 + 1)) (b : ↥(retainedBonds 2 3 1 Ω i)),
        ‖(mixedData Ω U i b : Matrix (Fin 2) (Fin 2) ℂ) - mixedData Ω U₀ i b‖ ≤ 2) ∧
      (∀ j < 1, ∀ (z : Fin 2 → ZMod (towerSize 2 3 j)) (μ : Fin 2) (J : ℕ), 1 - (j + 1) ≤ J →
        J ≤ 1 → (∀ x : Fin 2 → ZMod (towerSize 2 3 1), towerIndex 2 3 1 j x = z ∨
          towerIndex 2 3 1 j x = z + Pi.single μ 1 → x ∈ Ω J) →
        IsPlaquetteBoundOver 2 (towerSize 2 3 j) {z, z + Pi.single μ 1}
            (a₀ * (((2 : ℕ) : ℝ) ^ 2)⁻¹ ^ (J - (1 - (j + 1))))
            (toUnitaryField (finestAverage 2 3 (j + 1) U₀)) ∧
          IsPlaquetteBoundOver 2 (towerSize 2 3 j) {z, z + Pi.single μ 1}
            (a₀ * (((2 : ℕ) : ℝ) ^ 2)⁻¹ ^ (J - (1 - (j + 1))))
            (toUnitaryField (finestAverage 2 3 (j + 1) U))) ∧
      U ≠ U₀ ∧ plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      (0 : Fin 2 → ZMod (towerSize 2 3 1)) ∈ Ω 1 ∧
      ∀ i ≤ 1, ∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 3 i)) (Fin 2),
        (c.site ∈ domainCoarseSites Ω i ∨ c.target (Pi.single · 1) ∈ domainCoarseSites Ω i) →
        ‖(finestAverage 2 3 i U c : Matrix (Fin 2) (Fin 2) ℂ) - finestAverage 2 3 i U₀ c‖ ≤
          (1 + ((2 + Fintype.card (Fin 2) * 2 : ℕ) : ℝ)) * 2 +
            256 * (Fintype.card (Fin 2) + 1 : ℝ) ^ 3 * ((2 : ℕ) : ℝ) ^ 3 *
              (a₀ / (1 - (((2 : ℕ) : ℝ) ^ 2)⁻¹)) := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ :=
    exists_isPlaquetteBoundOver_finestAverage_of_layer (ι := Fin 2) (n := Fin 2) (le_refl 2)
  obtain ⟨Ω, α, U₀, U, hΩ, hϱ, hα, hCα, hϖ, hn, hax, hdata, hU₀, hU, hne, hcurv, h0⟩ :=
    exists_premises_mem_domainRegularSet_of_ne C₀ ϖ₀ hC₀ hϖ₀
  have hp₀ := h 3 1 Ω le_rfl U₀ α hα hCα hϖ fun J hJ q hq ↦
    norm_plaquetteHolonomy_sub_one_le_of_toUnitaryLevelField_mem hΩ hα (Set.subset_univ _)
      hU₀ hJ hq
  have hp₁ := h 3 1 Ω le_rfl U α hα hCα hϖ fun J hJ q hq ↦
    norm_plaquetteHolonomy_sub_one_le_of_toUnitaryLevelField_mem hΩ hα (Set.subset_univ _)
      hU hJ hq
  refine ⟨Ω, 2 * α, U₀, U, hΩ, hϱ, mul_nonneg zero_le_two hα, hn, hax, hdata,
    fun j hj z μ J hJ hJK hz ↦ ⟨hp₀ j hj z μ J hJ hJK hz, hp₁ j hj z μ J hJ hJK hz⟩, hne, hcurv,
    h0, fun i hi c hc ↦ ?_⟩
  exact norm_finestAverage_sub_le_of_isDomainRelativeAxial (le_refl 2) hΩ hϱ (by norm_num)
    (mul_nonneg zero_le_two hα) zero_le_two hn hax hdata
    (fun j hj z μ J hJ hJK hz ↦ ⟨hp₀ j hj z μ J hJ hJK hz, hp₁ j hj z μ J hJ hJK hz⟩) hi c hc

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.norm_plaquetteHolonomy_pauliChar_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_plaquetteHolonomy_pauliChar_sub_one_le

/-- info:
'LatticeGauge.LargeField.plaquetteHolonomy_pauliChar_ne_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.plaquetteHolonomy_pauliChar_ne_one

/-- info:
'LatticeGauge.LargeField.exists_pos_witness_constants'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_pos_witness_constants

/-- info:
'LatticeGauge.LargeField.toUnitaryLevelField_pauliChar_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.toUnitaryLevelField_pauliChar_mem_domainRegularSet

/-- info:
'LatticeGauge.LargeField.exists_premises_mem_domainRegularSet_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_premises_mem_domainRegularSet_of_eq

/-- info:
'LatticeGauge.LargeField.exists_premises_isDomainRelativeAxial_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_premises_isDomainRelativeAxial_of_eq

/-- info:
'LatticeGauge.LargeField.isExpBarycenter_relativeContourVariable_gaugeTransform_of_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isExpBarycenter_relativeContourVariable_gaugeTransform_of_eq_one

/-- info:
'LatticeGauge.LargeField.isDomainRelativeAxial_gaugeTransform_of_forall_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.isDomainRelativeAxial_gaugeTransform_of_forall_mem

/-- info:
'LatticeGauge.LargeField.exists_isDomainSequence_cube_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isDomainSequence_cube_two

/-- info:
'LatticeGauge.LargeField.gaugeTransform_ite_ne_self'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.gaugeTransform_ite_ne_self

/-- info:
'LatticeGauge.LargeField.toUnitaryLevelField_gaugeTransform_mem_domainRegularSet_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.toUnitaryLevelField_gaugeTransform_mem_domainRegularSet_iff

/-- info:
'LatticeGauge.LargeField.norm_coe_sub_coe_le_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_coe_sub_coe_le_two

/-- info:
'LatticeGauge.LargeField.exists_premises_mem_domainRegularSet_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_premises_mem_domainRegularSet_of_ne

/-- info:
'LatticeGauge.LargeField.exists_premises_isDomainRelativeAxial_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_premises_isDomainRelativeAxial_of_ne

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_ne_self_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_gaugeTransform_ne_self_of_notMem
