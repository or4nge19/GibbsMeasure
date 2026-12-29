/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch
public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedGreenSubspaceWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledFormGreenSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledMinimizerSubspace

/-!
# The constrained operators of the pulled form of `su(2)` at depth two

* `exists_isMultiscaleGeometry_two_separated`: two nested boxes with a prescribed separation, a
  geometry of depth two whose separation condition is not empty.
* `pullbackGauge_subrepresentation_pauli_curved_witness`: at the proper subspace `𝔤 = su(2)`,
  every `L ≥ 2`, on such a geometry and at a background with a colour plaquette `≠ 1`, the pulled
  form is positive definite and its constrained minimiser is not zero.
* The bound for all self-adjoint elements is the instance `𝔤 = selfAdjoint.submodule ℝ A`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

omit [Fintype ι] in
/-- **A geometry of depth two with a prescribed separation**: for `N ≥ 4 (⌈ϱ⌉ + 1)` the torus of
side `L² N` carries nested unions of blocks `Ω₂ ⊆ Ω₁` with every site outside `Ω₁` farther than
`ϱ L` from `Ω₂`, `Ω₁` a proper subset and `Ω₂` nonempty. -/
theorem exists_isMultiscaleGeometry_two_separated [Finite ι] [Nonempty ι] {L N : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} (hN : 4 * (⌈ϱ⌉₊ + 1) ≤ N) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)), IsMultiscaleGeometry L 2 Ω ∧
      (∀ j, 1 ≤ j → j < 2 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) ∧
      (∃ x, x ∉ Ω 1) ∧ 0 ∈ Ω 2 := by
  let := Fintype.ofFinite ι
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = ⌈ϱ⌉₊ := ⟨_, rfl⟩
  rw [← hG] at hN
  have hϱ : ϱ ≤ G := hG ▸ Nat.le_ceil ϱ
  have hL : 1 ≤ L := NeZero.one_le
  have hL2 : 0 < L ^ 2 := by positivity
  have hn : towerSize L N 2 = L ^ 2 * N := towerSize_eq 2
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, r = fun j ↦ L ^ 2 * ((2 - j) * G + 1) := ⟨_, rfl⟩
  have hrn (m : ℕ) (hm : m < N) : L ^ 2 * m < towerSize L N 2 :=
    hn ▸ Nat.mul_lt_mul_of_pos_left hm hL2
  have hΩ : IsDomainSequence L N 2 1 ϱ fun j ↦
      torusBox ((0 : ι → ZMod (towerSize L N 2)) - fun _ ↦ ((r j : ℕ) : ZMod (towerSize L N 2)))
        (2 * r j) := by
    refine isDomainSequence_torusBox (fun j hj ↦ ?_) (fun _ _ _ ν ↦ ?_) (fun j hj ↦ ?_)
      (fun j hj ↦ ?_) ?_ (fun j hj _ ↦ ?_)
    · rw [hn, one_mul]
      exact (pow_dvd_pow L hj).mul_right N
    · rw [Pi.zero_apply, ZMod.val_zero]
      exact dvd_zero _
    · rw [hr, one_mul]
      exact (pow_dvd_pow L hj).mul_right _
    · rw [hr]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega)))
    · rw [hr, hn, mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    · have h1 : r j - r (j + 1) = L ^ 2 * G := by
        rw [hr]
        change L ^ 2 * ((2 - j) * G + 1) - L ^ 2 * ((2 - (j + 1)) * G + 1) = _
        rw [← Nat.mul_sub, show 2 - j = 2 - (j + 1) + 1 by omega, Nat.succ_mul]
        congr 1
        omega
      rw [h1]
      push_cast
      calc ϱ * (L : ℝ) ^ j ≤ G * (L : ℝ) ^ 2 := by
            refine mul_le_mul hϱ (pow_le_pow_right₀ (by exact_mod_cast hL) hj.le) (by positivity)
              (Nat.cast_nonneg _)
        _ = _ := mul_comm _ _
  refine ⟨_, hΩ.isMultiscaleGeometry, hΩ.separated_of_one_le,
    ⟨fun _ ↦ ((r 1 : ℕ) : ZMod (towerSize L N 2)), fun h ↦ ?_⟩, ?_⟩
  · obtain ⟨ν⟩ := ‹Nonempty ι›
    rw [mem_torusBox_iff_val] at h
    have h1 := h ν
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, sub_neg_eq_add] at h1
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt, ← two_mul] at h1
    · exact lt_irrefl _ h1
    · rw [hr, ← mul_add]
      exact hrn _ (by omega)
  · rw [mem_torusBox_iff_val]
    intro ν
    simp only [Pi.sub_apply, sub_sub_cancel]
    rw [ZMod.val_natCast_of_lt (by rw [hr]; exact hrn _ (by omega)), hr]
    simp only [tsub_self, zero_mul, zero_add, mul_one]
    omega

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

/-- **Joint witness at `su(2)` and depth two, for all values of the thresholds** of
`exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation` and
`exists_norm_pullbackGauge_constrainedGreen_mulVec_le_subrepresentation`: for every `L ≥ 2`,
`a > 0`, two directions, `ε_*, ε_J* > 0`, `ϱ_*` and `ν_*` there are a volume `N ≥ ν_*`, a geometry
of depth two with separation `ϱ ≥ ϱ_*`, `Ω₁` proper, `Ω₂` nonempty and a bond of the top level, and
a background `W` of `2 × 2` unitaries with `‖W(∂p) - 1‖ ≤ ε_* ℓ(p)⁻²` and current at most
`ε_J* ℓ⁻³`, whose colour field on `su(2) ≠ selfAdjoint` has a plaquette holonomy `≠ 1`. So the
premises of both theorems hold together at their constants, whatever they are. At these data the
pulled form is positive definite and the constrained minimiser of every datum `g ≠ 0` on one coarse
bond is `≠ 0`. A functional `τ` as in the hypotheses exists by
`Matrix.exists_positiveLinearMap_pauliTracelessBasis`. Not shown: a nonzero current, for which see
`criticalEquation_premises_pauli_witness`, or a lower bound of either operator. -/
theorem pullbackGauge_subrepresentation_pauli_curved_witness {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) {ε₂ εJ₂ : ℝ} (hε₂ : 0 < ε₂)
    (hεJ₂ : 0 < εJ₂) (ϱ₂ : ℝ) (ν₂ : ℕ) :
    ∃ (N : ℕ) (_ : NeZero N) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (W : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      ν₂ ≤ N ∧ ϱ₂ ≤ ϱ ∧ IsMultiscaleGeometry L 2 Ω ∧
      (∀ j, 1 ≤ j → j < 2 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) ∧
      (∃ x, x ∉ Ω 1) ∧ (Ω 2).Nonempty ∧
      (∃ u : LevelBond (univ : Finset (ι → ZMod (towerSize L N 2))) L 2 Ω, (u.1.1.1 : ℕ) = 2) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N 2)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε₂ / layerScale L 2 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N 2)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))
          (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 1 W l‖ ≤
            εJ₂ / layerScale L 2 Ω l.site ^ 3) ∧
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)) ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      let Q := levelBondAverageMatrix Matrix.pauliTracelessBasis τᵣ
        (Matrix.tracelessSelfAdjoint_le_submodule (Fin 2)) W 2 Ω
      let Q' := cellKernelMatrix L 2 Ω
        (fun c z ↦ gaugeAverageKernel L N 2 contourFamily 2 Ω W c z ρ𝔤)
      let H := torusHessianMatrixOfFamily
        (fun i ↦ Submodule.inclusion (Matrix.tracelessSelfAdjoint_le_submodule (Fin 2))
          (Matrix.pauliTracelessBasis i)) τᵣ univ W
      let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × Fin 3 //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 2)))} → _)
      let S := 1 - D * multiscaleLandauGauge univ L 2 Ω (fun l ↦ ρ𝔤 (W l)) Q' a
      let Tπ := Sᴴ * H * S +
        D * multiscaleLandauProjection univ L 2 Ω (fun l ↦ ρ𝔤 (W l)) Q' a * Dᴴ +
        Qᴴ * diagonal (fun r : LevelBond univ L 2 Ω × Fin 3 ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
      Tπ.PosDef ∧
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N 2))) L 2 Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N 2))) L 2 Ω × Fin 3 → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) → g ≠ 0 → (constrainedMinimizer Tπ⁻¹ Q *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N 2))) L 2 Ω × Fin 3 ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g ≠ 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
  have hτ0 := Matrix.re_map_mul_self_pos_of_tracial τ htr fun _ h ↦ by
    have h1 := hb 0 0
    rw [ite_eq_left rfl] at h1
    change (τ _).re = 1 at h1
    rw [h] at h1
    exact zero_ne_one h1
  obtain ⟨_, C₀, C₁, ε₁, εJ₁, ϱ₁, ν₁, -, -, -, hε₁, hεJ₁, H⟩ :=
    exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation (ι := ι)
      Matrix.pauliTracelessBasis τ htr hb (Matrix.tracelessSelfAdjoint_le_submodule (Fin 2)) hτ0
      (ContinuousLinearMap.id ℂ _) (fun _ _ _ ↦ rfl) hL ha
  -- the size of the plaquettes, so small that the current is below its threshold
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * Fintype.card ι *
      ‖ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)‖ * (L : ℝ) ^ (2 + 2) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min ε₁ ε₂) (min εJ₁ εJ₂ / (X + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (lt_min hε₁ hε₂) (div_pos (lt_min hεJ₁ hεJ₂) (by positivity))
  have hXε : X * ε ≤ min εJ₁ εJ₂ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε0.le).trans
      ((le_div_iff₀' (by positivity)).1 (hε.trans_le (min_le_right _ _)))
  have hεε := hε.trans_le (min_le_left _ _)
  rw [le_min_iff] at hXε hεε
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ : ℝ, ϱ = max (max ϱ₁ ϱ₂) (4 * L) := ⟨_, rfl⟩
  have hϱ' := hϱ.ge
  simp only [max_le_iff] at hϱ'
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hϱ4⟩ := hϱ'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ν₁ + ν₂ + 4 * (⌈ϱ⌉₊ + 1) := ⟨_, rfl⟩
  have hN0 : NeZero N := ⟨by omega⟩
  obtain ⟨Ω, hgeom, hsep, hout, h0⟩ :=
    exists_isMultiscaleGeometry_two_separated (ι := ι) (L := L) (N := N) (ϱ := ϱ) (by omega)
  have hM : 2 ≤ towerSize L N 2 := by
    rw [towerSize_eq]
    exact (show 2 ≤ N by omega).trans (Nat.le_mul_of_pos_left N (by positivity))
  obtain ⟨-, hτ', hb', HW⟩ := exists_curved_pauli_restrict_conjRep_plaquetteHolonomy_ne_one hM hμν
    hL1 hgeom.nested hsep (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) hε0
  obtain ⟨W, hW, hcurv⟩ := HW hτ' hb'
  have hJ (l) := (norm_current_le_of_plaquette_layerScale_pow hL1 hgeom.nested hsep hϱ4
    (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)) W hε0.le hW l).trans_eq (by rw [← hX])
  obtain ⟨hpd, hu, -⟩ := H N 2 2 Ω hgeom le_rfl (by omega) ϱ hϱ₁ hsep W ε hε0.le hεε.1 hW (X * ε)
    (by positivity) hXε.1 hJ _ rfl
  refine ⟨N, hN0, ϱ, Ω, W, by omega, hϱ₂, hgeom, hsep, hout, ⟨0, h0⟩,
    ⟨⟨((⟨2, Nat.lt_succ_self 2⟩, 0), μ₀), by funext μ; simp [blockCorner], fun x _ ↦ layer_le 2 Ω x,
      fun x _ ↦ layer_le 2 Ω x, Or.inl (Nat.findGreatest_eq h0), Or.inl (mem_univ _)⟩, rfl⟩,
    fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hεε.2 (sq_nonneg _)),
    fun l ↦ (hJ l).trans (div_le_div_of_nonneg_right hXε.2
      (pow_nonneg (layerScale_pos (k := 2) (Ω := Ω) (NeZero.pos L) l.site).le 3)),
    hcurv, hpd, fun u g hg hg0 hv ↦ hg0 ?_⟩
  -- `Q v` is the datum
  have h1 : diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N 2))) L 2 Ω × Fin 3 ↦
      (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *ᵥ g = 0 := by
    have h2 := congrArg (· *ᵥ (diagonal (fun r :
      LevelBond (univ : Finset (ι → ZMod (towerSize L N 2))) L 2 Ω × Fin 3 ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *ᵥ g)) (mul_constrainedMinimizer hu)
    rw [← mulVec_mulVec] at h2 hv
    exact (one_mulVec _).symm.trans (h2.symm.trans ((congrArg _ hv).trans (mulVec_zero _)))
  funext r
  have h2 := congrFun h1 r
  rw [mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at h2
  exact h2.resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))

end Witness

section SelfAdjoint

variable {A κ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype κ]
  [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- The colour of all self-adjoint elements is the instance `𝔤 = selfAdjoint.submodule ℝ A`: the
columns of `exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le` and
`exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`, here for `L ≥ 2`. -/
example [Nonempty ι] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ lam C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ,
      0 < lam ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    let Q' := cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)
    let D := (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ),
    let v := (constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
        D * multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a * Dᴴ +
        Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb)⁻¹ Qb *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1
    ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField v (x, ν)‖ ≤
        (C₀ + C₁ * εJ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x
            (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
              else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ v ((s.1, ν), s.2)) (x, μ')‖ ≤
        (C₀ + C₁ * εJ) *
          ((layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x
            (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
              else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  obtain ⟨lam, C₀, C₁, εs, εJs, ϱs, νs, hlam, hC₀, hC₁, hεs, hεJs, H⟩ :=
    exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation (ι := ι)
      (𝔤 := selfAdjoint.submodule ℝ A) b τ htr hb le_rfl
      (selfAdjoint.trace_mul_self_pos_of_basis b hb) proj hproj hL ha
  refine ⟨lam, C₀, C₁, εs, εJs, ϱs, νs, hlam, hC₀, hC₁, hεs, hεJs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε
    hε0 hε hW εJ hεJ hεJs' hJ Qb hQb ↦ ?_⟩
  intro Q' D c v x ν
  have h := (H N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hεJs' hJ Qb (by
    rw [hQb]
    ext r p
    rw [of_apply, toMatrix_levelBasis_apply_eq_trace_mul hb, levelBasis_apply]
    rfl)).2.2 c.1 (Pi.single c 1) (fun r hr ↦ by
      by_contra h
      exact hr (Pi.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e)) 1)) x ν
  have hs : √(∑ r, ‖(Pi.single c 1 :
      LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) r‖ ^ 2) = 1 := by
    rw [Fintype.sum_eq_single c fun r hr ↦ by
        rw [Pi.single_eq_of_ne hr, norm_zero, zero_pow two_ne_zero],
      Pi.single_eq_same, norm_one, one_pow, Real.sqrt_one]
  rw [hs, mul_one, mul_one] at h
  exact h

end SelfAdjoint

end LatticeGauge.Multiscale
