/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.HermitianTraceBasis
public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedGreenSubspace
public import GibbsMeasure.Model.LatticeGauge.LevelBasisSubmatrix
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameSubspaceWitness

/-!
# The averages and the Green operators of `su(2)` at a curved background

* `Matrix.exists_positiveLinearMap_pauliTracelessBasis`: half the trace is a positive tracial
  functional for which the Pauli basis is orthonormal.
* `rows_and_constrainedGreen_subrepresentation_pauli_curved_witness`: at the proper subspace
  `𝔤 = su(2)`, every `L ≥ 2`, one background with a colour plaquette `≠ 1` satisfies the premises
  of the rows and of the Green operators at arbitrary thresholds, with `Q ≠ 0`.
* The bound for all self-adjoint elements is the instance `𝔤 = selfAdjoint.submodule ℝ A`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- Half the trace is a positive tracial functional on the complex `2 × 2` matrices for which the
Pauli basis of the traceless self-adjoint matrices is orthonormal. -/
theorem Matrix.exists_positiveLinearMap_pauliTracelessBasis :
    ∃ τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ, (∀ x y, τ (x * y) = τ (y * x)) ∧
      ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
          ((Matrix.pauliTracelessBasis i : Matrix (Fin 2) (Fin 2) ℂ) *
            Matrix.pauliTracelessBasis j) = if i = j then 1 else 0 := by
  have h2 : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.2 (by norm_num)
  refine ⟨.mk₀ ((1 / 2 : ℂ) • traceLinearMap (Fin 2) ℂ ℂ) fun _ h ↦
    mul_nonneg h2 h.posSemidef.trace_nonneg, fun x y ↦ ?_, fun i j ↦ ?_⟩
  · change (1 / 2 : ℂ) * (x * y).trace = 1 / 2 * (y * x).trace
    rw [trace_mul_comm]
  · change ((1 / 2 : ℂ) * ((Matrix.pauliTracelessBasis i : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.pauliTracelessBasis j).trace).re = _
    rw [coe_pauliTracelessBasis, coe_pauliTracelessBasis, trace_pauli_mul_pauli]
    split_ifs <;> norm_num

/-- The traceless self-adjoint matrices are self-adjoint. -/
theorem Matrix.tracelessSelfAdjoint_le_submodule (n : Type*) [Fintype n] :
    Matrix.tracelessSelfAdjoint n ≤ selfAdjoint.submodule ℝ (Matrix n n ℂ) := fun _ hx ↦ hx.1

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((Matrix.pauliTracelessBasis i : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.pauliTracelessBasis j) = if i = j then 1 else 0)

/-- The real part of the trace functional. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The colour of `su(2)` in the Pauli basis. -/
local notation "ρ𝔤" => Submodule.invariantColour Matrix.pauliTracelessBasis
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **Joint witness at `su(2)` and depth one, for all values of the thresholds** of
`exists_towerBlockSumAverage_rows_subrepresentation` and
`exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation`: for every `L ≥ 2`,
`a, q > 0`, two directions, `ε_* > 0` and `ν_*` there are a volume `N + 1 ≥ ν_*`, a geometry with a
coarse bond and a background `W` of `2 × 2` unitaries with `‖W(∂p) - 1‖ ≤ ε_* ℓ(p)⁻²`, whose colour
field on `su(2) ≠ selfAdjoint` has a plaquette holonomy `≠ 1`. So the premises of both theorems hold
together at their constants, whatever they are. At these data the matrix `Q` of the averages is
`≠ 0`, satisfies (2) with the parameter `q` and (4), and `T` is positive definite with `Q T⁻¹ Qᴴ`
invertible. A functional `τ` as in the hypotheses exists by
`Matrix.exists_positiveLinearMap_pauliTracelessBasis`. At depth one the separation premise is empty;
for depth two see `pullbackGauge_subrepresentation_pauli_curved_witness`. Not shown: a lower bound
of the Green operators. -/
theorem rows_and_constrainedGreen_subrepresentation_pauli_curved_witness {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) {q : ℝ} (hq : 0 < q) {ε₂ : ℝ}
    (hε₂ : 0 < ε₂) (ν₂ : ℕ) :
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      ν₂ ≤ N + 1 ∧ IsMultiscaleGeometry L 1 Ω ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε₂ / layerScale L 1 Ω p.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)) ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      let Q := levelBondAverageMatrix Matrix.pauliTracelessBasis τᵣ
        (Matrix.tracelessSelfAdjoint_le_submodule (Fin 2)) W 1 Ω
      let Q' := cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z ρ𝔤)
      let T := multiscaleOneFormOperator univ L 1 Ω (fun l ↦ ρ𝔤 (W l)) Q' Q a +
        (torusHessianMatrixOfFamily
            (fun i ↦ Submodule.inclusion (Matrix.tracelessSelfAdjoint_le_submodule (Fin 2))
              (Matrix.pauliTracelessBasis i)) τᵣ univ W -
          ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))).submatrix
              Subtype.val Subtype.val
      let Q₁ := Q.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) (Fin 3) → _)
      Q ≠ 0 ∧
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω,
        ∃ u : unitary (Matrix (Fin 2) (Fin 2) ℂ),
        ∀ v : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × Fin 3 → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) -
            (ρ𝔤 u : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
              (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ univ.toList L 1 Ω
                (fun l ↦ ρ𝔤 (W l)) *ᵥ v) (c, i)))‖ ^ 2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L (N + 1) 1)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x.1 c.1.1.2 : ℝ) ≤
                    ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField v x‖ ^ 2) ∧
      Q₁ * (torusDiffMatrix (fun e ↦ ρ𝔤 (W e))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) (Fin 3) → _)
          (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × Fin 3 //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} → _) *
        (multiscaleOperatorOn univ L 1 Ω (fun e ↦ ρ𝔤 (W e)) Q' a)⁻¹ *
        multiscaleLandauProjection univ L 1 Ω (fun e ↦ ρ𝔤 (W e)) Q' a = 0 ∧
      T.PosDef ∧ IsUnit (Q₁ * T⁻¹ * Q₁ᴴ).det := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
  have hτ0 := Matrix.re_map_mul_self_pos_of_tracial τ htr fun _ h ↦ by
    have h1 := hb 0 0
    rw [ite_eq_left rfl] at h1
    change (τ _).re = 1 at h1
    rw [h] at h1
    exact zero_ne_one h1
  obtain ⟨KQ, CΞ, -, -, HR⟩ := exists_towerBlockSumAverage_rows_subrepresentation (ι := ι)
    Matrix.pauliTracelessBasis (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb
    (Matrix.tracelessSelfAdjoint_le_submodule (Fin 2)) hτ0 hL ha
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HR⟩ := HR q hq
  obtain ⟨r₀, hr₀, H⟩ := exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation
    (ι := ι) Matrix.pauliTracelessBasis τ htr hb (Matrix.tracelessSelfAdjoint_le_submodule (Fin 2))
    hτ0 hL ha
  obtain ⟨C, εs, ϱs, νs, hC, hεs, H⟩ := H r₀ hr₀ le_rfl
  have hN₁ : ν₁ ≤ max (max ν₁ νs) ν₂ + 1 :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
  have hNs : νs ≤ max (max ν₁ νs) ν₂ + 1 :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
  have hM : 2 ≤ towerSize L (max (max ν₁ νs) ν₂ + 1) 1 := by
    rw [towerSize_eq, pow_one]
    exact hL.trans (Nat.le_mul_of_pos_right L (Nat.succ_pos _))
  have hgeom : IsMultiscaleGeometry L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (max (max ν₁ νs) ν₂ + 1) 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨_, towerSize_eq 1⟩
  have hsep (ϱ : ℝ) : ∀ j, 1 ≤ j → j < 1 →
      ∀ x ∉ (univ : Finset (ι → ZMod (towerSize L (max (max ν₁ νs) ν₂ + 1) 1))),
      ∀ y ∈ (univ : Finset (ι → ZMod (towerSize L (max (max ν₁ νs) ν₂ + 1) 1))), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (max (max ν₁ νs) ν₂ + 1) 1)))).dist x y : ℝ) :=
    fun _ h h' ↦ absurd (h.trans_lt h') (lt_irrefl 1)
  obtain ⟨-, hτ', hb', HW⟩ := exists_curved_pauli_restrict_conjRep_plaquetteHolonomy_ne_one hM hμν
    hL1 hgeom.nested (hsep (2 * L)) le_rfl (lt_min (lt_min hα₁ hεs) hε₂)
  obtain ⟨W, hW, hcurv⟩ := HW hτ' hb'
  have hW' {α : ℝ} (hα : min (min α₁ εs) ε₂ ≤ α)
      (p : LatticePlaquette (ι → ZMod (towerSize L (max (max ν₁ νs) ν₂ + 1) 1)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 (fun _ ↦ univ) p.site ^ 2 :=
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  have hne : Nonempty (LevelBond
      (univ : Finset (ι → ZMod (towerSize L (max (max ν₁ νs) ν₂ + 1) 1))) L 1 fun _ ↦ univ) :=
    ⟨⟨((⟨1, Nat.lt_succ_self 1⟩, 0), μ₀), by funext μ; simp [blockCorner],
      fun x _ ↦ (layer_const_univ 1 x).le, fun x _ ↦ (layer_const_univ 1 x).le,
      Or.inl (layer_const_univ 1 _), Or.inl (mem_univ _)⟩⟩
  obtain ⟨-, h2, -, h4, -⟩ := HR _ 1 1 _ hgeom le_rfl hN₁ ϱ₂ le_rfl (hsep ϱ₂) univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (hW' ((min_le_left _ _).trans (min_le_left _ _))) _ rfl
  obtain ⟨hpd, hu, -⟩ := H _ 1 1 _ hgeom le_rfl hNs ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl
    (hW' ((min_le_left _ _).trans (min_le_right _ _))) _ rfl
  refine ⟨max (max ν₁ νs) ν₂, _, W, (le_max_right _ _).trans (Nat.le_succ _), hgeom,
    hW' (min_le_right _ _), hcurv, hne, fun h0 ↦ hu.ne_zero ?_, h2, h4, hpd, hu⟩
  rw [h0, submatrix_zero, Pi.zero_apply, Pi.zero_apply, Matrix.zero_mul, Matrix.zero_mul,
    det_zero]

end Witness

section SelfAdjoint

variable {A κ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype κ]
  [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" => selfAdjoint.adjointColour b
  (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- The colour of all self-adjoint elements is the instance `𝔤 = selfAdjoint.submodule ℝ A`: the
statement of `exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow`, here for `L ≥ 2`. -/
example [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L N K))
      (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      μ / 8 / 32 ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N K)) (ν₂ : ι),
        ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (fun b' ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ f)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 2) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨μ₀, hμ₀, H⟩ := exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation
    (ι := ι) (𝔤 := selfAdjoint.submodule ℝ A) b τ htr hb le_rfl
    (selfAdjoint.trace_mul_self_pos_of_basis b hb) hL ha
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ₀ ↦ ?_⟩
  obtain ⟨C, εs, ϱs, νs, hC, hεs, H⟩ := H μ hμ hμμ₀
  refine ⟨C, εs, ϱs, νs, hC, hεs, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb p hp c
    f B r₁ hr₁ hf x ν₁ ↦ ((H N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb ?_).2.2 p hp c f B r₁
      hr₁ hf x ν₁ _ (Set.mem_insert_of_mem _ rfl)).1⟩
  rw [hQb]
  ext r p
  rw [of_apply, toMatrix_levelBasis_apply_eq_trace_mul hb, levelBasis_apply]
  rfl

end SelfAdjoint

end LatticeGauge.Multiscale
