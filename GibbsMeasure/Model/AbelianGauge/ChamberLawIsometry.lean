/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Isometry
public import GibbsMeasure.Model.ChamberDirac.Isometry
public import GibbsMeasure.Model.AbelianGauge.ChamberLawReflection
public import GibbsMeasure.Model.ChamberLawGaussianDomination

/-!
# Lattice isometry covariance of the photon–chamber-fermion law

A lattice isometry `φ : X ≃ Y` between photon lattices (`CubicalCochain.LatticeIsometry`, along the
steps `p eᵢ`, `p' eᵢ`) has a linear part `R` (`LatticeIsometry.signedPerm`) with
`φ (x + p v) = φ x + p' (R v)` (`LatticeIsometry.toFun_add`). It pulls link fields back
(`pullbackLinkField`, the reflected link field for a reflection), with the bond phases of the
chamber lift (`bondPhase_pullbackLinkField`), so `|det 𝒟_p(φ* u)|² = |det 𝒟_{p'}(u)|²`
(`normSq_det_chamberDirac_pullbackLinkField`). With the measure preservation and the field
strength of `AbelianGauge.pullbackConfig`, this gives **the covariance of the law**
([Q] §2.4, LPM1 §3.1, `μ_{g𝕋} = ((g⁻¹)^*)_* μ_𝕋`):

* `map_pullbackConfig_chamberLaw`: `(chamberLaw p' … τ r).map φ* = chamberLaw p … (φ* τ) r`;
* `map_pullback_map_fieldStrength_chamberLaw`: the same for the field-strength laws, with the
  oriented pullback of the plaquette fields;
* `shiftedPartition_pullback`: the partition functions with a Maxwell shift `β` agree,
  `Z_X(φ* β) = Z_Y(β)` (LPM1 `thm:slab-gaussian`: "lattice isometry covariance of the
  determinant and photon measure identifies these partition functions").

## References

* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §2.4.
* LPM1 (QED₃ infinite-lattice reflection positivity), §3.1, Proposition `thm:slab-gaussian`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm

namespace CubicalCochain.LatticeIsometry

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))

/-- **The linear part** of a lattice isometry: the signed permutation sending `e i` to
`s i • e (σ i)`. -/
def signedPerm : SignedPerm (Fin (n + 1)) :=
  ⟨fun j ↦ φ.sign (φ.dirs.symm j), φ.dirs⟩

theorem signedPerm_smul_single (i : Fin (n + 1)) :
    φ.signedPerm • (Pi.single i 1 : Fin (n + 1) → ℤ) =
      (φ.sign i : ℤ) • Pi.single (φ.dirs i) 1 := by
  rw [SignedPerm.smul_single]
  ext j
  have h : φ.signedPerm.left (φ.signedPerm.right i) = φ.sign i := by
    change φ.sign (φ.dirs.symm (φ.dirs i)) = φ.sign i
    rw [Equiv.symm_apply_apply]
  have hr : φ.signedPerm.right i = φ.dirs i := rfl
  rw [h, hr, Pi.smul_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [Units.smul_def]

/-- A step back along `e i`: `φ (x - p eᵢ) = φ x - sᵢ p' e_{σ i}`. -/
theorem toFun_sub_single (x : X) (i : Fin (n + 1)) :
    φ.toFun (x - p (Pi.single i 1)) =
      φ.toFun x - (φ.sign i : ℤ) • p' (Pi.single (φ.dirs i) 1) := by
  have h := φ.map_add_step (x - p (Pi.single i 1)) i
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem toFun_add_zsmul_single (x : X) (i : Fin (n + 1)) (j : ℤ) :
    φ.toFun (x + j • p (Pi.single i 1)) =
      φ.toFun x + j • ((φ.sign i : ℤ) • p' (Pi.single (φ.dirs i) 1)) := by
  induction j using Int.induction_on generalizing x with
  | zero => simp
  | succ j ih =>
    rw [add_smul, one_smul, ← add_assoc, φ.map_add_step, ih, add_smul, one_smul, add_assoc]
  | pred j ih =>
    rw [sub_smul, one_smul, ← add_sub_assoc, toFun_sub_single φ, ih,
      sub_smul, one_smul, add_sub_assoc]

/-- **A lattice isometry is affine over its linear part**: `φ (x + p v) = φ x + p' (R v)`. -/
theorem toFun_add (x : X) (v : Fin (n + 1) → ℤ) :
    φ.toFun (x + p v) = φ.toFun x + p' (φ.signedPerm • v) := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : Fin (n + 1) → ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have key : ∀ s : Finset (Fin (n + 1)), ∀ x : X,
      φ.toFun (x + p (∑ i ∈ s, v i • (Pi.single i 1 : Fin (n + 1) → ℤ))) =
        φ.toFun x + p' (φ.signedPerm • ∑ i ∈ s, v i • (Pi.single i 1 : Fin (n + 1) → ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro x
      rw [Finset.sum_insert ha, map_add, ← add_assoc, ih, map_zsmul,
        toFun_add_zsmul_single, smul_add, map_add, smul_comm φ.signedPerm,
        signedPerm_smul_single, map_zsmul, map_zsmul, add_assoc]
  conv_lhs => rw [hv]
  rw [key, ← hv]

/-- For a lattice reflection the linear part is `LatticeReflection.signedPerm`. -/
theorem _root_.CubicalCochain.LatticeReflection.signedPerm_toLatticeIsometry
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) :
    θ.toLatticeIsometry.signedPerm = θ.signedPerm := by
  refine SemidirectProduct.ext (funext fun j ↦ ?_) rfl
  change θ.sign (θ.dirs.symm j) = θ.sign j
  rw [θ.dirs_symm_apply, θ.sign_dirs]

theorem orientation_singleton (ν : Fin (n + 1)) :
    orientation (R := ℤ) φ.dirs φ.sign ({ν} : Finset (Fin (n + 1))) = φ.sign ν := by
  simp [orientation]

/-- The image of the link `k → k + e ν`. -/
theorem cellMap_linkEquiv (k : X) (ν : Fin (n + 1)) :
    φ.cellMap (linkEquiv (k, ν)) =
      linkEquiv (φ.toFun k - (if φ.sign ν = -1 then p' (Pi.single (φ.dirs ν) 1) else 0),
        φ.dirs ν) := by
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · simp only [LatticeIsometry.cellMap_site, linkEquiv_apply, Set.powersetCard.val_ofCard,
      Finset.sum_filter, Finset.sum_singleton]
  · simp [LatticeIsometry.coe_cellMap_dirs]

end CubicalCochain.LatticeIsometry

namespace AffineSignedPerm

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))

/-- **The pulled-back link field** `φ* u`: `(φ* u)(b) = u (φ b) ^ (±1)`, the orientation sign of
`b`. On the link field of a configuration it is the link field of the pulled-back configuration
(`AbelianGauge.linkField_pullbackConfig`). -/
noncomputable def pullbackLinkField (u : CubicalCell Y (Fin (n + 1)) 1 → Circle) :
    CubicalCell X (Fin (n + 1)) 1 → Circle :=
  fun b ↦ u (φ.cellMap b) ^ (orientation (R := ℤ) φ.dirs φ.sign (b.dirs : Finset (Fin (n + 1))))

theorem pullbackLinkField_mul (u v : CubicalCell Y (Fin (n + 1)) 1 → Circle) :
    pullbackLinkField φ (u * v) = pullbackLinkField φ u * pullbackLinkField φ v :=
  funext fun _ ↦ mul_zpow _ _ _

/-- For a lattice reflection the pulled-back link field is the reflected link field. -/
theorem pullbackLinkField_toLatticeIsometry (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    pullbackLinkField θ.toLatticeIsometry u = reflectLinkField θ u := by
  funext b
  simp only [pullbackLinkField, reflectLinkField, LatticeReflection.toLatticeIsometry_cellMap,
    LatticeReflection.toLatticeIsometry_dirs, LatticeReflection.toLatticeIsometry_sign]

theorem pullbackLinkField_linkEquiv (u : CubicalCell Y (Fin (n + 1)) 1 → Circle)
    (k : X) (ν : Fin (n + 1)) :
    pullbackLinkField φ u (linkEquiv (k, ν)) =
      u (linkEquiv (φ.toFun k - (if φ.sign ν = -1 then p' (Pi.single (φ.dirs ν) 1) else 0),
        φ.dirs ν)) ^ ((φ.sign ν : ℤˣ) : ℤ) := by
  rw [pullbackLinkField, φ.cellMap_linkEquiv]
  congr 1
  simpa using φ.orientation_singleton ν

/-- **The bond phases of the pulled-back link field** are those of the link field at the lifted
chamber sites. -/
theorem bondPhase_pullbackLinkField (u : CubicalCell Y (Fin (n + 1)) 1 → Circle)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p' u (chamberMap φ.toFun φ.signedPerm x) i =
      bondPhase p (pullbackLinkField φ u) x i := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    obtain ⟨k, r⟩ := x
    set ν := r.right 0 with hν
    have hR : (φ.signedPerm * r).right 0 = φ.dirs ν := rfl
    have hL : (φ.signedPerm * r).left (φ.dirs ν) = φ.sign ν * r.left ν := by
      rw [SignedPerm.mul_left_apply]
      change φ.sign (φ.dirs.symm (φ.dirs ν)) * r.left (φ.dirs⁻¹ (φ.dirs ν)) = _
      rw [Equiv.symm_apply_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hsub := φ.toFun_sub_single k ν
    rw [bondPhase_last, bondPhase_last]
    change (if (φ.signedPerm * r).left ((φ.signedPerm * r).right 0) = 1 then
        u (linkEquiv (φ.toFun k, (φ.signedPerm * r).right 0)) else
        (u (linkEquiv (φ.toFun k - p' (Pi.single ((φ.signedPerm * r).right 0) 1),
          (φ.signedPerm * r).right 0)))⁻¹) = _
    rw [hR, hL]
    simp only [← hν]
    have hone' : (1 : ℤˣ) ≠ -1 := by decide
    rcases Int.units_eq_one_or (φ.sign ν) with hs | hs <;>
      rcases Int.units_eq_one_or (r.left ν) with hε | hε
    · rw [ite_eq_left (by rw [hs, hε]; rfl), ite_eq_left hε, pullbackLinkField_linkEquiv, hs]
      simp [hone']
    · rw [ite_eq_right (by rw [hs, hε]; decide),
        ite_eq_right (by rw [hε]; decide), pullbackLinkField_linkEquiv, hs, hsub, hs]
      simp [hone']
    · rw [ite_eq_right (by rw [hs, hε]; decide), ite_eq_left hε, pullbackLinkField_linkEquiv, hs]
      simp
    · rw [ite_eq_left (by rw [hs, hε]; rfl),
        ite_eq_right (by rw [hε]; decide), pullbackLinkField_linkEquiv, hs, hsub, hs]
      simp
  · simp [bondPhase, hi]

variable [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] {s : Type*} [Fintype s]
  [DecidableEq s]

/-- **Lattice isometries preserve the modulus of the chamber determinant.** -/
theorem normSq_det_chamberDirac_pullbackLinkField {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (u : CubicalCell Y (Fin (n + 1)) 1 → Circle) :
    Complex.normSq (det (chamberDirac p γ w ρ M (pullbackLinkField φ u))) =
      Complex.normSq (det (chamberDirac p' γ w ρ M u)) :=
  (normSq_det_chamberDirac_eq_of_bondPhase_eq hγ hγγ w ρ M φ.toEquiv φ.signedPerm
    φ.toFun_add fun x i ↦ bondPhase_pullbackLinkField φ u x i).symm

end AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1))) {r : ℝ}

/-- **The link field of the pulled-back configuration** is the pulled-back link field. -/
theorem linkField_pullbackConfig (c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1) :
    linkField (pullbackConfig φ r 1 c) = pullbackLinkField φ (linkField c) := by
  funext b
  rw [linkField, phase_pullbackConfig, AddCircle.toCircle_zsmul]
  rfl

variable [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] {s : Type*} [Fintype s]
  [DecidableEq s] {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
  (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell Y (Fin (n + 1)) 1 → Circle)

include hσ hσσ in
/-- **Covariance of the weight**: the weight of the pulled-back configuration in the pulled-back
background is the weight of the configuration. -/
theorem photonFermionWeight_pullbackConfig (c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1) :
    photonFermionWeight p σ w ρ M (pullbackLinkField φ τ) (pullbackConfig φ r 1 c) =
      photonFermionWeight p' σ w ρ M τ c := by
  rw [photonFermionWeight, photonFermionWeight, sum_sq_fieldStrength_pullbackConfig,
    linkField_pullbackConfig, ← pullbackLinkField_mul,
    normSq_det_chamberDirac_pullbackLinkField φ hσ hσσ]

include hσ hσσ in
/-- **Lattice isometry covariance of the law** ([Q] §2.4): `φ*` carries the law of the background
`τ` on `Y` to the law of the background `φ* τ` on `X`. -/
theorem map_pullbackConfig_chamberLaw (hr : 0 < r) :
    (chamberLaw p' σ w ρ M τ r).map (pullbackConfig φ r 1) =
      chamberLaw p σ w ρ M (pullbackLinkField φ τ) r := by
  have hf := measurePreserving_pullbackConfig φ (k := 1) hr
  have hW := photonFermionWeight_pullbackConfig φ hσ hσσ w ρ M τ (r := r)
  have hZ : ∫ c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1,
      photonFermionWeight p' σ w ρ M τ c =
        ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
          photonFermionWeight p σ w ρ M (pullbackLinkField φ τ) c := by
    simp_rw [← hW]
    rw [← integral_map hf.measurable.aemeasurable
      (measurable_photonFermionWeight p σ w ρ M _).aestronglyMeasurable, hf.map_eq]
  have h := map_withDensity_comp volume hf.measurable
    (((measurable_photonFermionWeight p σ w ρ M (pullbackLinkField φ τ)).div_const
      (∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        photonFermionWeight p σ w ρ M (pullbackLinkField φ τ) c)).ennreal_ofReal)
  rw [hf.map_eq] at h
  rw [chamberLaw, chamberLaw, hZ, ← h]
  simp only [hW]

include hσ hσσ in
/-- **Lattice isometry covariance of the field-strength law**: the oriented pullback of the
plaquette fields carries the field-strength law of `τ` on `Y` to that of `φ* τ` on `X`. -/
theorem map_pullback_map_fieldStrength_chamberLaw (hr : 0 < r) :
    ((chamberLaw p' σ w ρ M τ r).map (fieldStrength _ r 1)).map
        (pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) (1 + 1)) =
      (chamberLaw p σ w ρ M (pullbackLinkField φ τ) r).map (fieldStrength _ r 1) := by
  have hf := measurePreserving_pullbackConfig φ (k := 1) hr (r := r)
  have hF : Measurable (fieldStrength (fun μ ↦ p' (Pi.single μ 1)) r 1) :=
    measurable_fieldStrength
  have hF' : Measurable (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1) :=
    measurable_fieldStrength
  have hP : Measurable (pullback (R := ℝ) φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1))
      (1 + 1)) :=
    (pullback (R := ℝ) φ.toFun φ.dirs φ.sign _ (1 + 1)).continuous_of_finiteDimensional.measurable
  have hc : (pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) (1 + 1)) ∘
      fieldStrength (fun μ ↦ p' (Pi.single μ 1)) r 1 =
        fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 ∘ pullbackConfig φ r 1 := by
    funext c
    exact (fieldStrength_pullbackConfig φ c).symm
  rw [Measure.map_map hP hF, hc, ← Measure.map_map hF' hf.measurable,
    map_pullbackConfig_chamberLaw φ hσ hσσ w ρ M τ hr]

include hσ hσσ in
/-- **Lattice isometry covariance of the shifted partition functions**:
`Z_X(φ* β) = Z_Y(β)`, `Z(β) = ∫ e^{-‖F + β‖²/2} |det 𝒟̄|²`. -/
theorem shiftedPartition_pullback (hr : 0 < r) (β : CubicalCell Y (Fin (n + 1)) 2 → ℝ) :
    RandomField.shiftedPartition volume (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)
        (chamberWeight p σ w ρ M (pullbackLinkField φ τ) (r := r))
        (pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) 2 β) =
      RandomField.shiftedPartition volume (fieldStrength (fun μ ↦ p' (Pi.single μ 1)) r 1)
        (chamberWeight p' σ w ρ M τ (r := r)) β := by
  have hf := measurePreserving_pullbackConfig φ (k := 1) hr (r := r)
  have hm : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      ENNReal.ofReal (Real.exp (-(∑ b, (fieldStrength _ r 1 c b +
        pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) 2 β b) ^ 2) / 2) *
          chamberWeight p σ w ρ M (pullbackLinkField φ τ) c) :=
    ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp ((Finset.measurable_sum _
      fun b _ ↦ (((measurable_pi_apply b).comp measurable_fieldStrength).add_const _).pow_const
        2).neg.div_const 2)).mul
      (measurable_normSq_det_chamberDirac_linkField p σ w ρ M _))
  rw [RandomField.shiftedPartition, RandomField.shiftedPartition, ← hf.lintegral_comp hm]
  refine lintegral_congr fun c ↦ ?_
  have hsq : ∑ b, (fieldStrength _ r 1 (pullbackConfig φ r 1 c) b +
      pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) 2 β b) ^ 2 =
        ∑ b, (fieldStrength _ r 1 c b + β b) ^ 2 := by
    have h := φ.sum_pullback_mul_pullback (R := ℝ) (k := 2) (fieldStrength _ r 1 c + β)
      (fieldStrength _ r 1 c + β)
    simp only [map_add, Pi.add_apply] at h
    simp only [sq, fieldStrength_pullbackConfig]
    exact h
  have hdet : chamberWeight p σ w ρ M (pullbackLinkField φ τ) (pullbackConfig φ r 1 c) =
      chamberWeight p' σ w ρ M τ c := by
    rw [chamberWeight, chamberWeight, linkField_pullbackConfig, ← pullbackLinkField_mul,
      normSq_det_chamberDirac_pullbackLinkField φ hσ hσσ]
  rw [hsq, hdet]

end AbelianGauge
