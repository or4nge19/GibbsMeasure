/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRelative
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthPlaquetteWitness

/-!
# The relative fixed point for a nonzero Pauli field

On singleton cells the relative normaliser fixes the gauge. The real
step gives the projected equation and excludes any other real parameter
throughout a positive ball for the curved pair.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin 3)

/-- A curved background and a nonzero traceless displacement fixed by the relative
step with zero source. The parameter radius is independent of the volume. -/
theorem existsUnique_relativeLandauStep_witness {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    let b := Matrix.pauliTracelessBasis
    ∃ (p : Fin 3 → M →L[ℂ] ℂ) (σ : unitary M →* unitary (𝔼 →L[ℂ] 𝔼)),
      (∀ i j, p i (b j : M) = if i = j then 1 else 0) ∧
      (∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
        p i (unitaryConj u (b j : M))) ∧
      ∃ α > 0, ∀ (N₀ : ℕ) {ε : ℝ}, 0 < ε →
      ∃ (N : ℕ) (_ : NeZero N), N₀ ≤ N ∧
      ∃ (U : LevelField (Fin 2) (Fin 2) m N 1) (Y : FineField (Fin 2) M m N 1),
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧ Y ≠ 0 ∧
        (∀ l, ‖(Y l : M)‖ ≤ ε ∧ (Y l : M) ∈ tracelessSelfAdjoint (Fin 2)) ∧
        let X := Fin 2 → ZMod (towerSize m N 1)
        let Ω := truncatedDomains (fun _ ↦ (univ : Finset X)) 0
        let W := toUnitaryLevelField U
        let J := {x : X × Fin 3 // x.1 ∈ (univ : Finset X)}
        let T := fun l ↦ σ (W l)
        let Q := cellKernelMatrix m 1 Ω
          (fun c z ↦ gaugeAverageKernel m N 1 contourFamily 1 Ω W c z σ)
        let R := multiscaleLandauProjection univ m 1 Ω T Q 1
        let D := (torusDiffMatrix T).submatrix id (Subtype.val : J → X × Fin 3)
        let w := layerScale m 1 Ω
        let hw := fun x ↦ layerScale_pos (k := 1) (Ω := Ω) (NeZero.pos m) x
        let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
          (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
        let u := fun (l : ScaledSup E) (x : X) ↦
          let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
          selfAdjoint.expUnitary (-(⟨y, y.2.1⟩ : selfAdjoint M))
        let V := twistField W Y
        let V' := fun l ↦ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u l) V
        let div := fun Z ↦ R *ᵥ (fun q ↦ p q.1.2
          (backgroundDivergence (Pi.single · 1) W Z q.1.1))
        div Y = 0 ∧ ∀ l ∈ closedBall (0 : ScaledSup E) α, star (toFun l) = toFun l →
          (∀ i ≤ 1, ∀ z ∈ levelSites m N 1 Ω i,
            towerNormalizerQuotient contourFamily W (u l) V i z = 1) →
          div (fun j ↦ Unitary.argSelfAdjoint (V' l j * (W j)⁻¹)) = 0 → l = 0 := by
  intro b
  obtain ⟨p, σ, Cσ, hCσ, hp, hpb, hσ, hU⟩ := exists_pauliTracelessBasis_intertwiner
  have hreal (u i j) :
      starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : M) = (b j : M) := (b j).2.1
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star]
    exact congrArg (fun y ↦ p i (unitaryConj u y)) hj
  obtain ⟨η, hη, δ, hδ, ε₀, hε₀, α₀, hα₀, ϱ, ν, step⟩ :=
    existsUnique_relativeLandauStep (ι := Fin 2) b (fun _ hx ↦ hx.1) p hp hpb σ hCσ hσ
      hreal (show 2 ≤ m by omega) (a := 1) one_pos
  obtain ⟨a, ha, rows⟩ := exists_normalizerResidual_eq_zero_of_layer_eq_zero b
    (fun _ hx ↦ hx.1) p hpb hδ
  let α := min a α₀
  have hα : 0 < α := lt_min ha hα₀
  refine ⟨p, σ, hpb, hU, α, hα, ?_⟩
  intro N₀ ε hε
  let t := min (min ε ε₀) (min 1 (η * α / 4))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨N, inst, hN, U, _, Y, hUreg, -, hcurv, -, -, hY, -, hsmall, -⟩ :=
    exists_gaugeTransform_twistField_of_regular_plaquette_witness hm (max N₀ ν) ht
  refine ⟨N, inst, le_of_max_le_left hN, U, Y, hcurv, hY, fun l ↦
    ⟨(hsmall l).1.trans ((min_le_left _ _).trans (min_le_left _ _)), (hsmall l).2⟩, ?_⟩
  intro X Ω W J T Q R D w hw E u V V' div
  have hΩ : IsDomainSequence m N 1 1 ϱ Ω :=
    isDomainSequence_truncatedDomains (isDomainSequence_univ _ _ _) 0
  have hz (x : X) : layer 1 Ω x = 0 := layer_truncatedDomains_univ (Nat.zero_le 1) x
  have hw₁ (x) : w x = 1 := by change (m : ℝ) ^ layer 1 Ω x = 1; rw [hz, pow_zero]
  have hpl (pl : LatticePlaquette X (Fin 2)) :
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary M) : M) - 1‖ ≤ ε₀ / w pl.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet NeZero.one_le
      hε₀.le (fun _ _ ↦ (min_le_left _ _).trans (min_le_right _ _)) hUreg pl
  have hd (x) : w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W Y x‖ ≤ 4 * t := by
    rw [hw₁, one_pow, one_mul, backgroundDivergence_apply]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ t + t) fun μ _ ↦ ?_).trans ?_)
    · refine (norm_sub_le _ _).trans (add_le_add ?_ (hsmall _).1)
      rw [norm_unitaryConj_apply]
      exact (hsmall _).1
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring_nf
      exact le_rfl
  have run := step (le_of_max_le_right hN) le_rfl hΩ rfl contourFamily W
    isContourChoice_contourFamily
    (fun l _ hy ↦ Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint (W l) hy)
    (fun l ↦ hU (W l)) hpl Y 0 α (4 * t) hα.le (min_le_right _ _) (by positivity)
    (by
      have hh : t ≤ η * α / 4 := (min_le_right _ _).trans (min_le_right _ _)
      rw [norm_zero, add_zero]
      linarith only [hh])
    (fun j ↦ by
      change w _ * _ ≤ _
      rw [hw₁, one_mul]
      exact (hsmall j).1.trans (by linarith only [ht]))
    hd (by simp) (by simp)
  have row (l : ScaledSup E) (hl : l ∈ closedBall (0 : ScaledSup E) α) :=
    rows Ω contourFamily W V σ hΩ.isMultiscaleGeometry hz E (fun _ ↦ pow_zero _) l
      ((mem_closedBall_zero_iff.mp hl).trans (min_le_left _ _))
  refine (run ?_ ?_).elim fun l hl ↦ ?_
  · intro l hl i hi z hzi
    obtain rfl := eq_of_mem_levelSites_truncatedDomains_zero hi hzi
    exact (row l hl).1 z
  · intro l hl k hk
    let Z : ScaledSupData ℂ (CornerIndex m 1 Ω univ (Fin 3)) Empty ℂ := ScaledSupData.ofScale
      (fun z ↦ (w z.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card (Fin 2))
      0 (fun _ ↦ le_rfl) 0 0
    let C := fun j ↦ ofFun Z fun z ↦
      let i := 1 - layer 1 Ω z.1.1
      let v := towerNormalizerQuotient contourFamily W (u j) V i (towerIndex m N 1 i z.1.1)
      (Z.weight z)⁻¹ • p z.1.2 (I • localLog ℂ M (v : M)) -
        (averageOn univ m 1 Ω Q *ᵥ fun q ↦ ((toFun j q).re : ℂ)) z
    have hh (j : ScaledSup E) (hj : j ∈ closedBall (0 : ScaledSup E) α)
        (z : CornerIndex m 1 Ω univ (Fin 3)) : toFun (C j) z = 0 := by
      have hh' (i : ℕ) (hi : i = 1) :
          let v := towerNormalizerQuotient contourFamily W (u j) V i (towerIndex m N 1 i z.1.1)
          p z.1.2 (I • localLog ℂ M (v : M)) =
            (averageOn univ m 1 Ω Q *ᵥ fun q ↦ ((toFun j q).re : ℂ)) z := by
        subst i
        dsimp only
        rw [towerIndex_self]
        exact (row j hj).2 z
      have hZ : Z.weight z = 1 := by
        change (w z.1.1)⁻¹ ^ Fintype.card (Fin 2) = 1
        rw [hw₁, inv_one, one_pow]
      dsimp only [C, toFun_ofFun]
      rw [hZ, inv_one, one_smul]
      exact sub_eq_zero.mpr (hh' _ (by rw [hz, Nat.sub_zero]))
    have heq : C l = C k :=
      congrArg (ofFun Z) (funext fun z ↦ (hh l hl z).trans (hh k hk z).symm)
    change ‖C l - C k‖ ≤ η * ‖l - k‖
    rw [heq, sub_self, norm_zero]
    positivity
  · obtain ⟨⟨hl, hlr, hq, he⟩, hu, -, -, -, hfix, -⟩ := hl
    have hu₁ : u l = 1 := by
      funext x
      have hh := hq 1 le_rfl x (mem_levelSites_truncatedDomains_univ le_rfl x)
      change towerNormalizerQuotient contourFamily W (u l) V 1 x = 1 at hh
      rw [towerNormalizerQuotient_self] at hh
      exact hh
    have hy : (fun j ↦ Unitary.argSelfAdjoint (V' l j * (W j)⁻¹)) = Y := by
      funext j
      unfold V'
      rw [hu₁, gaugeTransform_one]
      simp only [V, twistField, mul_inv_cancel_right]
      have h₁ : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      exact argSelfAdjoint_expUnitary (x := Y j)
        (((hsmall j).1.trans h₁).trans_lt (by linarith only [Real.pi_gt_three]))
    change div (fun j ↦ Unitary.argSelfAdjoint (V' l j * (W j)⁻¹)) = 0 at he
    rw [hy] at he
    exact ⟨he, fun k hk hr hrc hf ↦ (hu k ⟨hk, hr, hrc, hf⟩).trans (hfix he).1⟩

/-- info:
'LatticeGauge.LargeField.existsUnique_relativeLandauStep_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.existsUnique_relativeLandauStep_witness

end LatticeGauge.LargeField
