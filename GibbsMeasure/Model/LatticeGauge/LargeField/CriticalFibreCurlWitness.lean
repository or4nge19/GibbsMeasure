/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianZeroStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreCurl
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreLandauDefect

/-!
# The curl estimate on a curved background

T. Bałaban, CMP 102 (1985), 277, pp. 297–299. At depth zero the constraint in (129)
determines every link and the scalar average is the identity. Use a single link, so that
the diagonal of the curl square gives a lower bound independent of the background.
The diagonal estimate for `Δ'` then gives a nonzero Hessian source on the same link.

## Main results

* `one_half_le_norm_half_curl_mulVec_single` applies to every unitary transport.
* `exists_constrainedMinimizer_normalized_mulVec_eq_of_depth_zero` recovers any
  prescribed one-form on the full torus.
* `exists_half_curl_mulVec_single_pos_of_plaquette` compares the curl and Hessian
  entries at an impulse satisfying the Landau condition.
* `half_curl_constrainedMinimizer_curved_witness` uses the Hermitian matrix units
  and a Pauli background with noncommuting link values.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

/-- A transverse step away from the base site contributes a unit square to the diagonal
of `Cᴴ C`. The two orientations account for the factor `1/2` in the action. -/
theorem one_half_le_norm_half_curl_mulVec_single {X ι κ : Type*} [AddCommGroup X] [Fintype X]
    [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι → X) (U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (x : X) {μ ν : ι} (hμν : μ ≠ ν) (he : e μ ≠ 0) (i : κ) :
    let C := covariantCurlMatrix e U
    1 / 2 ≤ ‖(((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ Pi.single ((x, ν), i) 1) ((x, ν), i))‖ := by
  intro C
  let r := ((x, ν), i)
  let p := ((x, (μ, ν)), i)
  have hx : x ≠ x + e μ := fun h ↦ he (add_eq_left.mp h.symm)
  have h : C p r = -1 := by
    simp [C, p, r, covariantCurlMatrix, covariantStep, transportShift, hμν.symm, hx]
  have hdiag : 1 ≤ ((Cᴴ * C) r r).re := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine le_trans (b := ((Cᴴ r p) * C p r).re) ?_
      (Finset.single_le_sum (f := fun q ↦ (Cᴴ r q * C q r).re) ?_ (mem_univ p))
    · simp [conjTranspose_apply, h]
    · intro q _
      rw [conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [mulVec_single_one]
  change 1 / 2 ≤ ‖((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) r r)‖
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact le_mul_of_one_le_right (by norm_num) (hdiag.trans (Complex.re_le_norm _))

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb


/-- At level zero, prescribing the line sums of a field recovers the field itself under
the normalized minimizer of (129). The scalar projection vanishes for the contour kernel. -/
theorem exists_constrainedMinimizer_normalized_mulVec_eq_of_depth_zero
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ εs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L 0 Ω → νs ≤ N →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L 0 Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L 0 Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L 0 Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      let B := Qb *ᵥ w
      let v := fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L 0 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 0 Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily 0 Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L 0 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩
      let U := fun l ↦ 𝒜 (W l)
      let R := multiscaleLandauProjection univ L 0 Ω U
        (cellKernelMatrix L 0 Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily 0 Ω W c z 𝒜)) a
      v = w ∧ R = 0 := by
  obtain ⟨εs, ϱs, νs, hεs, H⟩ :=
    exists_torusDiff_landau_constrainedMinimizer_eq_neg b τ htr hb (ι := ι) hL ha
  refine ⟨εs, νs, hεs, ?_⟩
  intro N K _ Ω hg hN W ε hε he hW Qb hQb Qp hQp w B v U R
  have hz (x : ι → ZMod (towerSize L N K)) : layer 0 Ω x = 0 :=
    Nat.eq_zero_of_le_zero (layer_le 0 Ω x)
  constructor
  · have hq := (H N K 0 Ω hg (Nat.zero_le K) hN ϱs le_rfl (fun j _ hj ↦
      False.elim (Nat.not_lt_zero j hj)) W ε hε he hW Qb hQb Qp hQp B).2
    funext p
    let j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ :=
      ⟨p, Or.inl (mem_univ _)⟩
    let r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L 0 Ω × κ :=
      (⟨((⟨0, Nat.zero_lt_one⟩, p.1.1), p.1.2),
        isLevelBond_zero_of_layer_eq_zero j (hz _) (hz _)⟩, p.2)
    have h : (Qb *ᵥ v) r = (Qb *ᵥ w) r := by
      have h0 : (r.1.1.1.1 : ℕ) = 0 := rfl
      simpa only [h0, pow_zero, one_pow, Complex.ofReal_one, one_mul] using hq r
    rw [towerLevelLineSum_mulVec_apply_of_level_zero b univ W hQb v r rfl,
      towerLevelLineSum_mulVec_apply_of_level_zero b univ W hQb w r rfl] at h
    exact h
  · have hQ : cellKernelMatrix L 0 Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily 0 Ω W c z 𝒜) = 1 := by
      ext ⟨x, i⟩ y
      rw [cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hg contourFamily W 𝒜
        (hz x), Matrix.one_apply]
      simp only [eq_comm (a := (x, i)) (b := y)]
    unfold R
    rw [hQ]
    exact multiscaleLandauProjection_zero L Ω univ U ha

/-- At a single link, the plaquette bound preserves a nonzero Hessian entry when the
error in that entry is below `1/2`. On a fixed finite torus both decay bounds hold at every
positive rate with a common constant depending on the two fields. -/
theorem exists_half_curl_mulVec_single_pos_of_plaquette {n L k : ℕ} [NeZero n]
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {ε : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ pl : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω pl.site ^ 2)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (x : ι → ZMod n) {μ ν : ι} (hμν : μ ≠ ν) (hn : 1 < n) (i : κ)
    {lam : ℝ} (hlam : 0 < lam)
    (hsmall : 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε *
      (1 / layerScale L k Ω x ^ 2 + 1 / layerScale L k Ω x ^ 2) < 1 / 2) :
    let U := fun l ↦ 𝒜 (W l)
    let D := (torusDiffMatrix U).submatrix id
      (Subtype.val : {z : (ι → ZMod n) × κ // z.1 ∈ univ} → _)
    let R := multiscaleLandauProjection univ L k Ω U Q' a
    let C := covariantCurlMatrix (Pi.single · 1) U
    let v := Pi.single ((x, ν), i) (1 : ℂ)
    (R * Dᴴ) *ᵥ v = 0 →
    let F := (torusHessianMatrix b τᵣ W + D * R * Dᴴ) *ᵥ v
    F ((x, ν), i) ≠ 0 ∧
    ∃ M : ℝ, 0 < M ∧
    (∀ y : (ι → ZMod n) × ι, ‖euclideanField F y‖ ≤
      M * layerScale L k Ω y.1 ^ (-3 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y.1 x))) ∧
    (∀ y : (ι → ZMod n) × ι, ‖euclideanField v y‖ ≤
      M * layerScale L k Ω y.1 ^ (-1 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y.1 x))) ∧
    1 / 2 ≤ ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) (x, ν)‖ ∧
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) (x, ν)‖ ≤
      (1 + 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * ((L : ℝ) * Real.exp (2 * L * (Real.log L + lam)))) * M *
        layerScale L k Ω x ^ (-3 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x x)) := by
  intro U D R C v hR F
  have he : (Pi.single μ 1 : ι → ZMod n) ≠ 0 := by
    intro h
    have e := congrFun h μ
    rw [Pi.single_eq_same, Pi.zero_apply, ZMod.one_eq_zero_iff] at e
    exact hn.ne e.symm
  have hl := one_half_le_norm_half_curl_mulVec_single (Pi.single · 1) U x hμν he i
  have hEq : (torusHessianMatrix b τᵣ W + D * R * Dᴴ) *ᵥ v = F := rfl
  constructor
  · intro h
    have hd := norm_hessianCurlDefect_apply_le_of_plaquette L k Ω b τ htr hb W hε
      hgeom.one_le hgeom.nested hsep hϱ hW ((x, ν), i) ((x, ν), i)
    have hid := congrFun (half_curl_mulVec_eq_sub_of_hessian_landau_mulVec_eq
      b τ htr hb L k Ω W Q' a hEq hR) ((x, ν), i)
    rw [Pi.sub_apply, h, zero_sub] at hid
    have hl' := hl.trans_eq (congrArg norm hid)
    rw [norm_neg] at hl'
    unfold v at hl'
    rw [mulVec_single_one] at hl'
    exact (not_lt_of_ge hl') (hd.trans_lt hsmall)
  let w := fun (q : ℤ) (y : (ι → ZMod n) × ι) ↦ layerScale L k Ω y.1 ^ q *
    Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y.1 x))
  have hw (q : ℤ) (y : (ι → ZMod n) × ι) : 0 < w q y :=
    mul_pos (zpow_pos (layerScale_pos (lt_of_lt_of_le Nat.zero_lt_one hgeom.one_le) _) _)
      (Real.exp_pos _)
  let m := fun y ↦ max (‖euclideanField F y‖ / w (-3) y) (‖euclideanField v y‖ / w (-1) y)
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
  have hb' (y) : m y ≤ max 1 M := (hM (Set.mem_range_self y)).trans (le_max_right _ _)
  have hF (y) := (div_le_iff₀ (hw (-3) y)).1 (le_trans (le_max_left _ _) (hb' y))
  have hv (y) := (div_le_iff₀ (hw (-1) y)).1 (le_trans (le_max_right _ _) (hb' y))
  unfold w at hF hv
  simp only [← mul_assoc] at hF hv
  have hpos : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨max 1 M, hpos, hF, hv, hl.trans (norm_le_norm_euclideanField _ _ _), ?_⟩
  exact norm_half_curl_mulVec_le_of_hessian_landau_mulVec_eq_of_decay b τ htr hb hgeom hϱ
    hsep W hε le_rfl hW Q' a hlam.le le_rfl hpos.le x hEq hF hv hR x ν

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The real part of the trace on the `2 × 2` matrices. -/
local notation "τ₂" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation of `U(2)` in the Hermitian coordinates, at the real part of the
trace. -/
local notation "𝒜₂" => (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin 2)) τ₂
  (fun x y ↦ congrArg Complex.re (Matrix.tracePositiveLinearMap_mul_comm x y))
  (reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul (Fin 2)) :
    unitary (Matrix (Fin 2) (Fin 2) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2)))

/-- Exercises: (i) all premises of the decay estimate for the curl in Landau gauge,
(iii) a curved plaquette at every site, positive plaquette and current parameters,
nonzero current, datum and source, and curl square of norm at least `1/2` at the link.
The torus has side `L (N + 1)`. The averaging depth is zero, so the scalar projection is
zero. The decay constant belongs to the individual example. -/
theorem half_curl_constrainedMinimizer_curved_witness {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {μ ν : ι} (hμν : μ < ν) {a lam δ : ℝ} (ha : 0 < a) (hlam : 0 < lam) (hδ : 0 < δ) :
    ∃ N : ℕ,
    let n := towerSize L (N + 1) 1
    let Ω := fun _ : ℕ ↦ (univ : Finset (ι → ZMod n))
    let proj := ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)
    let b₂ := Matrix.hermitianBasis (n := Fin 2)
    ∃ (W : LatticeLink (ι → ZMod n) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
    IsMultiscaleGeometry L 0 Ω ∧
    (∀ j, 1 ≤ j → j < 0 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), 4 * (L : ℝ) * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) ∧
    0 < ε ∧ ε ≤ δ ∧ 0 < εJ ∧ εJ ≤ δ ∧
    (∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        ε / layerScale L 0 Ω p.site ^ 2) ∧
    (∀ l : LatticeLink (ι → ZMod n) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
        εJ / layerScale L 0 Ω l.site ^ 3) ∧
    (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ, ν, hμν⟩ ≠ 1) ∧
    (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W ⟨x, μ⟩ ≠ 0) ∧
    let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L 0 Ω × (Fin 2 × Fin 2))
        (((ι → ZMod n) × ι) × (Fin 2 × Fin 2)) ℂ :=
      Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b₂ (1 : ℕ)) (levelBasis b₂ ((1 : ℕ) - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W ((1 : ℕ) - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 ((1 : ℕ) - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    let Qp : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L 0 Ω × (Fin 2 × Fin 2))
        (((ι → ZMod n) × ι) × (Fin 2 × Fin 2)) ℂ :=
      Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b₂ (1 : ℕ))
        (levelBasis b₂ ((1 : ℕ) - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W ((1 : ℕ) - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 ((1 : ℕ) - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))
    ∀ (x : ι → ZMod n) (i : Fin 2 × Fin 2),
      let B := Qb *ᵥ Pi.single ((x, ν), i) 1
      let v := fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L 0 Ω (fun l ↦ 𝒜₂ (W l))
            (cellKernelMatrix L 0 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 0 Ω W c z 𝒜₂)) Qb a +
            (hessianCurlDefect b₂ (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ)
              Matrix.tracePositiveLinearMap_mul_comm
              (reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul (Fin 2)) W).submatrix
                Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (Fin 2 × Fin 2) → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L 0 Ω × (Fin 2 × Fin 2) ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩
      let U := fun l ↦ 𝒜₂ (W l)
      let D := (torusDiffMatrix U).submatrix id
        (Subtype.val : {z : (ι → ZMod n) × (Fin 2 × Fin 2) // z.1 ∈ univ} → _)
      let R := multiscaleLandauProjection univ L 0 Ω U
        (cellKernelMatrix L 0 Ω
          (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 0 Ω W c z 𝒜₂)) a
      let C := covariantCurlMatrix (Pi.single · 1) U
      B ≠ 0 ∧ v = Pi.single ((x, ν), i) 1 ∧ (R * Dᴴ) *ᵥ v = 0 ∧
      let F := (torusHessianMatrix b₂ τ₂ W + D * R * Dᴴ) *ᵥ v
      F ((x, ν), i) ≠ 0 ∧
      ∃ M : ℝ, 0 < M ∧
      (∀ y : (ι → ZMod n) × ι, ‖euclideanField F y‖ ≤
        M * layerScale L 0 Ω y.1 ^ (-3 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 0 Ω y.1 x))) ∧
      (∀ y : (ι → ZMod n) × ι, ‖euclideanField v y‖ ≤
        M * layerScale L 0 Ω y.1 ^ (-1 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 0 Ω y.1 x))) ∧
      1 / 2 ≤ ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) (x, ν)‖ ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) (x, ν)‖ ≤
        (1 + 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε *
            (Fintype.card (Fin 2 × Fin 2) * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
              2 ^ Fintype.card ι))) * ((L : ℝ) * Real.exp (2 * L * (Real.log L + lam)))) * M *
          layerScale L 0 Ω x ^ (-3 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 0 Ω x x)) := by
  have : Nonempty ι := ⟨μ⟩
  let b₀ := Matrix.hermitianBasis (n := Fin 2)
  let τ₀ := Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ
  have hb₀ := reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul (Fin 2)
  obtain ⟨εs, N, hεs, H⟩ :=
    exists_constrainedMinimizer_normalized_mulVec_eq_of_depth_zero b₀ τ₀
      Matrix.tracePositiveLinearMap_mul_comm hb₀ (ι := ι) hL ha
  refine ⟨N, ?_⟩
  intro n Ω proj b₂
  let c := 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2
  have hc : 0 < 4 * c + 1 := by unfold c; positivity
  obtain ⟨Ω', W, ε, εJ, _, _, hε, he, hj, hj', hW, hJ, hcurv, _, hcur⟩ :=
    exists_curved_plaquette_current_ne_depth_one b₀ τ₀ hb₀ (L := L) hμν N
      (lt_min (lt_min hδ hεs) (one_div_pos.2 hc)) proj (fun _ _ _ ↦ rfl)
  have hL1 : 1 ≤ L := by omega
  have hg : IsMultiscaleGeometry L 0 Ω := isMultiscaleGeometry_const_univ hL1 (by simp)
  have hz (y : ι → ZMod n) : layerScale L 0 Ω y = 1 := by
    rw [layerScale, Nat.eq_zero_of_le_zero (layer_le 0 Ω y), pow_zero]
  have hW' (p : LatticePlaquette (ι → ZMod n) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        ε / layerScale L 0 Ω p.site ^ 2 := by
    rw [hz, one_pow, div_one]
    exact (hW p).trans (div_le_self hε.le (one_le_pow₀ (one_le_layerScale hL1 _)))
  simp only [le_min_iff] at he hj'
  refine ⟨W, ε, εJ, hg, fun j _ hj ↦ False.elim (Nat.not_lt_zero j hj), hε, he.1.1,
    hj, hj'.1.1, hW', ?_, hcurv, hcur, ?_⟩
  · intro l
    rw [hz, one_pow, div_one]
    exact (hJ l).trans (div_le_self hj.le (one_le_pow₀ (one_le_layerScale hL1 _)))
  intro Qb Qp x i B v U D R C
  have h := H (N + 1) 1 Ω hg (Nat.le_succ N) W ε hε.le he.1.2 hW' Qb rfl Qp rfl
    (Pi.single ((x, ν), i) 1)
  have hv : v = Pi.single ((x, ν), i) 1 := h.1
  have hr : R = 0 := h.2
  have hR : (R * Dᴴ) *ᵥ v = 0 := by rw [hr, Matrix.zero_mul, zero_mulVec]
  refine ⟨?_, hv, hR, ?_⟩
  · intro hB
    have e := congrFun hv ((x, ν), i)
    unfold v at e
    rw [hB, mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at e
    exact zero_ne_one e
  have hn : 1 < n := by
    unfold n
    rw [towerSize_eq, pow_one]
    exact lt_of_lt_of_le (by omega : 1 < L) (Nat.le_mul_of_pos_right _ (Nat.succ_pos N))
  have hs : c * ε * (1 / layerScale L 0 Ω x ^ 2 + 1 / layerScale L 0 Ω x ^ 2) < 1 / 2 := by
    rw [hz, one_pow, div_one]
    linarith only [hε, (le_div_iff₀ hc).1 he.2]
  rw [hv] at hR ⊢
  exact exists_half_curl_mulVec_single_pos_of_plaquette b₀ τ₀ Matrix.tracePositiveLinearMap_mul_comm
    hb₀ hg le_rfl (fun j _ hj ↦ False.elim (Nat.not_lt_zero j hj)) W hε.le hW'
    (cellKernelMatrix L 0 Ω
      (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 0 Ω W c z 𝒜₂))
    a x hμν.ne hn i hlam hs hR

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.one_half_le_norm_half_curl_mulVec_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.one_half_le_norm_half_curl_mulVec_single

/-- info:
'LatticeGauge.Multiscale.exists_constrainedMinimizer_normalized_mulVec_eq_of_depth_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_constrainedMinimizer_normalized_mulVec_eq_of_depth_zero

/-- info:
'LatticeGauge.Multiscale.exists_half_curl_mulVec_single_pos_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_half_curl_mulVec_single_pos_of_plaquette

/-- info:
'LatticeGauge.Multiscale.half_curl_constrainedMinimizer_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.half_curl_constrainedMinimizer_curved_witness
