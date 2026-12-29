/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandauDivergence
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitness

/-!
# A joint instance of the projected rough-divergence bounds at a curved background

The premises of `IsUniformAveragingFrame.exists_norm_one_sub_landau_conjTranspose_le_pow` and
`IsUniformAveragingFrame.exists_norm_landau_conjTranspose_le_pow` hold together at the contour
frames of the tower (`exists_isUniformAveragingFrame_contourFrame`, identity representations), at
depth `1` with the constant domains, for the field of one flux quantum and the constant bond field
`1`; the two conclusions hold there. This file is kept apart from the instance module so that the
latter does not import the curved field.

* `exists_contourFrame_landau_conjTranspose_joint`: the joint instance.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The premises of the frame forms of the weighted `P D*` and `G′ R D*` bounds hold jointly at
a curved background, and their conclusions hold there**: for `L ≥ 2`, `a > 0` and directions
`μ₁ < μ₂`, with the contour frames of the tower and the identity representations
(`exists_isUniformAveragingFrame_contourFrame`, `Cρ = 1`) and the constants `C₁`, `ε₂`, `ν₀` of
`IsUniformAveragingFrame.exists_norm_one_sub_landau_conjTranspose_le_pow` and `C₂`, `ε₂'`, `ν₀'` of
`IsUniformAveragingFrame.exists_norm_landau_conjTranspose_le_pow` at `m = 0`, there are: the torus
`(ℤ/(L N))^ι` with `N ≥ ν₀, ν₀'` and `N ≥ 4π / ε`; the constant domains at depth `1` (the separation
premise is vacuous at depth `1`); `ε = min ε₂ ε₂'`; the field of one flux quantum in the plane
`(μ₁, μ₂)` (`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`), whose plaquettes
are within `ε ℓ(p)⁻²` of `1` and whose plaquette at the origin in that plane is not `1`; the
constant bond field `J = 1`, which lies in `X₁` with `A = |κ|` at the rate `λ = 0` and corner `0`.
Every premise of the two theorems holds there together (the axial order `univ.toList`, the contour
choice `contourFamily`), and `‖(P D* J)(y)‖ ≤ C₁ |κ|`, `‖(G′ R D* J)(z)‖ ≤ C₂ |κ| ℓ(z)²`. In the
statement the constants are existential; the proof obtains them from the two theorems and applies
both theorems at these data.
Exercises: (iii) NON-DEGENERACY: the background is curved (the holonomy conjunct is stated) and
`J ≠ 0` (stated); (i) PREMISE SATISFIABILITY for the rest. Nothing is claimed about the size of
the conclusion beyond the theorems' constants; depth `1` with one domain is the simplest geometry,
not the leaf's; the regime-dependent premises (`ε ≤ ε₂`, `ν₀ ≤ N`, the separation `ϱ₀`) are met by
the choices of `ε` and `N` after the constants and by depth `1`. -/
theorem exists_contourFrame_landau_conjTranspose_joint [Nonempty ι] [Nonempty κ] {μ₁ μ₂ : ι}
    (hμ : μ₁ < μ₂) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C₁ C₂ ε₂ ε₂' : ℝ, ∃ ν₀ ν₀' : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < ε₂ ∧ 0 < ε₂' ∧
    ∃ (N : ℕ) (_ : NeZero N)
      (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      ν₀ ≤ N ∧ ν₀' ≤ N ∧
      IsMultiscaleGeometry L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) ∧
      0 ≤ ε ∧ ε ≤ ε₂ ∧ ε ≤ ε₂' ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) pl.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₁, μ₂, hμ⟩ ≠ 1 ∧
      (fun _ : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦ (1 : ℂ)) ≠ 0 ∧
      (∀ w : (ι → ZMod (towerSize L N 1)) × ι,
        ‖euclideanField (fun _ : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦ (1 : ℂ)) w‖ ≤
          Fintype.card κ *
            layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) w.1) ∧
      (∀ y : {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ (univ : Finset _)},
        ‖((1 - multiscaleLandauProjection univ L 1
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) U
            (cellKernelMatrix L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1))))
              (fun c x ↦ contourFrame (𝔼 →L[ℂ] 𝔼) L N 1 contourFamily U
                (layer 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) c) x
                (MonoidHom.id (unitary (𝔼 →L[ℂ] 𝔼))))) a) *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ
            fun _ : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦ (1 : ℂ))) y‖ ≤
          C₁ * Fintype.card κ) ∧
      ∀ z : ι → ZMod (towerSize L N 1),
        ‖euclideanField (Function.extend Subtype.val
          ((multiscaleOperatorOn univ L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) U
              (cellKernelMatrix L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1))))
                (fun c x ↦ contourFrame (𝔼 →L[ℂ] 𝔼) L N 1 contourFamily U
                  (layer 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) c) x
                  (MonoidHom.id (unitary (𝔼 →L[ℂ] 𝔼))))) a)⁻¹ *ᵥ
            (multiscaleLandauProjection univ L 1
                (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) U
                (cellKernelMatrix L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1))))
                  (fun c x ↦ contourFrame (𝔼 →L[ℂ] 𝔼) L N 1 contourFamily U
                    (layer 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) c) x
                    (MonoidHom.id (unitary (𝔼 →L[ℂ] 𝔼))))) a *ᵥ
              (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ
                fun _ : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦ (1 : ℂ)))) 0) z‖ ≤
          C₂ * Fintype.card κ *
            layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) z ^ 2 := by
  classical
  have hρ : ∀ u : unitary (𝔼 →L[ℂ] 𝔼),
      ‖((MonoidHom.id (unitary (𝔼 →L[ℂ] 𝔼)) u : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        1 * ‖(u : 𝔼 →L[ℂ] 𝔼) - 1‖ := fun u ↦ (one_mul _).symm.le
  obtain ⟨γ, ε₁, _ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (𝔼 →L[ℂ] 𝔼))) zero_le_one hρ hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by simp only [gaugeAverageConst]; positivity))
      (by positivity)
  obtain ⟨C₁, lam₀, _ϱ₀, ε₂, ν₀, hC₁, hlam₀, hε₂, H1⟩ :=
    hΦ.exists_norm_one_sub_landau_conjTranspose_le_pow hγ hε₁ hC₀ zero_le_one hρ hL ha 0
  obtain ⟨C₂, lam₀', _ϱ₀', ε₂', ν₀', hC₂, hlam₀', hε₂', H2⟩ :=
    hΦ.exists_norm_landau_conjTranspose_le_pow hγ hε₁ hC₀ zero_le_one hρ hL ha 0
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min ε₂ ε₂' := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; exact lt_min hε₂ hε₂'
  have hεa : ε ≤ ε₂ := by rw [hεdef]; exact min_le_left _ _
  have hεb : ε ≤ ε₂' := by rw [hεdef]; exact min_le_right _ _
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ν₀ + ν₀' + ⌈4 * Real.pi / ε⌉₊ + 3 := ⟨_, rfl⟩
  have : NeZero N := ⟨by omega⟩
  have hL1 : 1 ≤ L := by omega
  have hM3 : 3 ≤ towerSize L N 1 := by
    rw [towerSize_eq, pow_one]
    exact (by omega : 3 ≤ N).trans (Nat.le_mul_of_pos_left N (by omega))
  have hN1 : 4 * Real.pi / ε ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 * Real.pi / ε⌉₊ ≤ N))
  have h4 : 4 * Real.pi ≤ (N : ℝ) * ε := (div_le_iff₀ hε0).1 hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hκ : 4 * Real.pi * ((L : ℝ) ^ 1) ^ 2 ≤ ε * (towerSize L N 1 : ℝ) ^ 2 := by
    rw [towerSize_eq]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (L : ℝ)),
      mul_nonneg (sq_nonneg (L : ℝ))
        (mul_nonneg (mul_nonneg hε0.le (Nat.cast_nonneg N)) (sub_nonneg.2 hN1'))]
  obtain ⟨U, hU, hne⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (κ := κ) (M := towerSize L N 1) hM3 hμ (k := 1) hL1
    (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) hκ
  have hdvd : L ^ 1 ∣ towerSize L N 1 := ⟨N, towerSize_eq 1⟩
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1 hdvd
  have hℓ : ∀ x : ι → ZMod (towerSize L N 1),
      (1 : ℝ) ≤ layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) x :=
    fun x ↦ by
      rw [layerScale]
      exact one_le_pow₀ (by exact_mod_cast hL1)
  have hJ1 : ∀ w : (ι → ZMod (towerSize L N 1)) × ι,
      ‖euclideanField (fun _ : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦ (1 : ℂ)) w‖ ≤
        Fintype.card κ := fun w ↦ by
    refine (norm_euclideanField_le_sum _ w).trans (le_of_eq ?_)
    simp
  have hJ : ∀ w : (ι → ZMod (towerSize L N 1)) × ι,
      ‖euclideanField (fun _ : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦ (1 : ℂ)) w‖ ≤
        Fintype.card κ *
          layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) w.1 ^ (0 + 1) *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) w.1 0)) := fun w ↦ by
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one, zero_add, pow_one]
    exact (hJ1 w).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (hℓ w.1))
  have h1 := H1 N 1 1 (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) (by omega)
    (fun j hj hj1 ↦ absurd hj1 (by omega)) (univ : Finset ι).toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily U ε
    hε0.le hεa hU 0 le_rfl hlam₀.le 0 _ (Fintype.card κ) (Nat.cast_nonneg _) hJ
  have h2 := H2 N 1 1 (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) (by omega)
    (fun j hj hj1 ↦ absurd hj1 (by omega)) (univ : Finset ι).toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily U ε
    hε0.le hεb hU 0 le_rfl hlam₀'.le 0 _ (Fintype.card κ) (Nat.cast_nonneg _) hJ
  refine ⟨C₁, C₂, ε₂, ε₂', ν₀, ν₀', hC₁, hC₂, hε₂, hε₂', N, inferInstance, U, ε, by omega,
    by omega, hgeom, hε0.le, hεa, hεb, hU, hne, fun h ↦ one_ne_zero (congrFun h ((0, μ₁),
      Classical.arbitrary κ)), fun w ↦ (hJ1 w).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (hℓ w.1)), fun y ↦ (h1 y).trans (le_of_eq (by simp)), fun z ↦ (h2 z).trans (le_of_eq ?_)⟩
  simp

end LatticeGauge

/-- info:
'LatticeGauge.exists_contourFrame_landau_conjTranspose_joint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_contourFrame_landau_conjTranspose_joint
