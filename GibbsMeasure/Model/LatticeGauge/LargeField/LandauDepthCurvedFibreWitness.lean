/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgMul
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeCoordinates
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationFlat
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthCurvedFibre
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthInduction
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurlBound
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerActionGradientWitness

/-!
# Nonflat Pauli backgrounds for the real Landau chart

The inverse links have small arguments with zero background divergence.
Twisting by these arguments gives the identity field, a global minimiser.
The inverse chart gives nonzero real Landau points, with a nontrivial
space of variations, on every positive-depth full tower.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex ScaledSup
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LatticeGauge.LargeField

open Multiscale

/-- The arguments of the inverse links of a translation-invariant field
have zero covariant divergence, even when different directions do not commute. -/
theorem backgroundDivergence_argSelfAdjoint_eq_zero_of_const
    {X ι A : Type*} [AddGroup X] [Fintype ι] [CStarAlgebra A] (e : ι → X)
    (w : ι → unitary A) :
    backgroundDivergence e (fun l ↦ w l.dir)
      (fun l ↦ Unitary.argSelfAdjoint (star (w l.dir))) = 0 := by
  funext x
  rw [backgroundDivergence_apply]
  apply sum_eq_zero
  intro μ _
  let u := star (w μ)
  change unitaryConj u (Unitary.argSelfAdjoint u : A) - (Unitary.argSelfAdjoint u : A) = 0
  have h := Unitary.commute_coe_argSelfAdjoint (u := u) (Commute.refl (u : A))
  rw [unitaryConj_apply, ← h.eq, mul_assoc, ← Unitary.coe_star,
    Unitary.coe_mul_star_self, mul_one, sub_self]

/-- info:
'LatticeGauge.LargeField.backgroundDivergence_argSelfAdjoint_eq_zero_of_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms backgroundDivergence_argSelfAdjoint_eq_zero_of_const

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ι₂" => Fin 2

variable {L : ℕ} [NeZero L]

/-- A twist with trivial holonomy on the measured plaquettes minimises
the Wilson action on every admissible fibre containing it. -/
theorem isMinimalConfiguration_twistField_of_holonomy_eq_one
    {X ι n T : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype n] [DecidableEq n]
    (e : ι → X) (P : Finset (LatticePlaquette X ι))
    (W : LatticeLink X ι → unitary (Matrix n n ℂ))
    (data : (LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) → T)
    {C : Set (LatticeLink X ι → selfAdjoint (Matrix n n ℂ))} {y} (hy : y ∈ C)
    (hp : ∀ p ∈ P, plaquetteHolonomy e (twistField W y) p = 1) :
    let τ := (PositiveContinuousLinearMap.ofClass (tracePositiveLinearMap n ℂ ℂ) :
      Matrix n n ℂ →L[ℂ] ℂ)
    IsMinimalConfiguration (fun v ↦ plaquetteAction e (reCLM ∘L τ.restrictScalars ℝ) P
      (twistField W v)) data C (data y) y := by
  intro τ
  refine ⟨hy, rfl, ?_⟩
  intro w _ _
  apply sum_le_sum
  intro p h
  rw [hp p h, OneMemClass.coe_one, sub_self, map_zero]
  let v := plaquetteHolonomy e (twistField W w) p
  have ht := (abs_le.mp (Matrix.UnitaryGroup.abs_re_trace_le_card
    (⟨(v : Matrix n n ℂ), v.2⟩ : Matrix.unitaryGroup n ℂ))).2
  change 0 ≤ (trace (1 - (v : Matrix n n ℂ))).re
  rw [trace_sub, trace_one, sub_re, natCast_re, sub_nonneg]
  exact ht

/-- info:
'LatticeGauge.LargeField.isMinimalConfiguration_twistField_of_holonomy_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMinimalConfiguration_twistField_of_holonomy_eq_one

/-- At any depth, the regularity and jet thresholds can be prescribed independently.
All the plaquettes in the oriented coordinate plane are nontrivial. -/
theorem exists_nonflat_twistField_eq_one_pauli {N K : ℕ} [NeZero N]
    (Ω : ℕ → Finset (ι₂ → ZMod (towerSize L N K))) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    let b := Matrix.hermitianBasis (n := ι₂)
    let τ := tracePositiveLinearMap ι₂ ℂ ℂ
    let τc := (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
    let t := reCLM ∘L τc.restrictScalars ℝ
    let ht := fun x y : A ↦ congrArg Complex.re (tracePositiveLinearMap_mul_comm x y)
    let hb := reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul ι₂
    let σ := ((Unitary.conjRep ℝ A).subrepresentation (selfAdjoint.submodule ℝ A)
      Submodule.IsUnitaryConjInvariant.le_comap).toEuclideanUnitary b
        (fun u ↦ selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self ht hb u)
    let X := ι₂ → ZMod (towerSize L N K)
    let w := fun l : LatticeLink X ι₂ ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
    ∃ W : LatticeLink X ι₂ → unitary A,
    (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, 0, 1, Fin.zero_lt_one⟩ ≠ 1) ∧
    W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ ∧
    let S := covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ w z.1 ^ 2)
      (fun _ ↦ sq_nonneg _)
    ∃ y : FineField ι₂ A L N K, y ≠ 0 ∧ ‖ofFun S (fun l ↦ (y l : A))‖ < r ∧
      backgroundDivergence (Pi.single · 1) W y = 0 ∧ twistField W y = 1 ∧
      (torusDiffMatrix (fun l ↦ σ (W l)))ᴴ *ᵥ
        (fun c ↦ b.ofSelfAdjoint.repr (y ⟨c.1.1, c.1.2⟩ : A) c.2) = 0 ∧
      let act := fun v ↦ plaquetteAction (Pi.single · 1) t univ (twistField W v)
      ∀ data : FineField ι₂ A L N K → (i : Fin (K + 1)) →
          retainedBonds L N K Ω i → selfAdjoint A,
        IsMinimalConfiguration act data Set.univ (data y) y ∧
        IsCriticalConfiguration id act data Set.univ (data y) y := by
  intro b τ τc t ht hb σ X w
  let c := ((L : ℝ) ^ K) ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  let δ := α * levelSpacing L K ^ 3 / (4 * Fintype.card ι₂)
  have hδ : 0 < δ := by
    have := levelSpacing_pos (NeZero.pos L) K
    unfold δ
    positivity
  obtain ⟨s, hs, hs₁, hsδ, hsr⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 8 * s ^ 2 < δ ∧
      2 * c * (Real.pi / 2 * (2 * s)) < r := by
    have h₁ : Continuous fun s : ℝ ↦ 8 * s ^ 2 := by fun_prop
    have h₂ : Continuous fun s : ℝ ↦ 2 * c * (Real.pi / 2 * (2 * s)) := by fun_prop
    have h : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 ∧ 8 * s ^ 2 < δ ∧ 2 * c * (Real.pi / 2 * (2 * s)) < r :=
      (gt_mem_nhds zero_lt_one).and ((h₁.continuousAt.eventually
        (gt_mem_nhds (by simpa using hδ))).and (h₂.continuousAt.eventually
          (gt_mem_nhds (by simpa using hr))))
    have hh : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    exact (hh.and (h.filter_mono nhdsWithin_le_nhds)).exists
  let U := fun l : LatticeLink X ι₂ ↦ if l.dir = 0 then pauliChar 0 s else pauliChar 1 s
  let W := toUnitaryLevelField U
  have hne (x : X) : plaquetteHolonomy (Pi.single · 1) W ⟨x, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_gt_three])).ne'
    intro h
    unfold W at h
    rw [plaquetteHolonomy_toUnitaryLevelField] at h
    have hh := congrArg (fun u : unitary A ↦ (u : A)) h
    exact plaquetteHolonomy_pauliChar_ne_one (Pi.single · 1) hsin x (Subtype.ext hh)
  refine ⟨W, hne, mem_domainRegularSet_of_norm_plaquetteHolonomy_sub_one_le hα Ω W
    (fun p ↦ ?_), ?_⟩
  · unfold W
    rw [plaquetteHolonomy_toUnitaryLevelField]
    exact (norm_plaquetteHolonomy_pauliChar_sub_one_le (Pi.single · 1) hs.le hs₁.le p).trans hsδ.le
  intro S
  have hw (l) : ‖(1 : A) - W l‖ ≤ 2 * s := by
    rw [norm_sub_rev]
    change ‖((if l.dir = 0 then pauliChar 0 s else pauliChar 1 s :
      specialUnitaryGroup ι₂ ℂ) : A) - 1‖ ≤ _
    split <;> exact norm_pauliChar_sub_one_le _ hs.le hs₁.le
  let y := fun l ↦ Unitary.argSelfAdjoint ((1 : unitary A) * star (W l))
  obtain ⟨htw, hy⟩ := twistField_argSelfAdjoint_mul_star_eq_and_norm_le W 1
    (fun l ↦ (hw l).trans_lt (by linarith))
  change twistField W y = 1 at htw
  have hdiv : backgroundDivergence (Pi.single · 1) W y = 0 := by
    simp only [y, one_mul]
    exact backgroundDivergence_argSelfAdjoint_eq_zero_of_const (Pi.single · 1)
      (fun μ ↦ specialUnitaryGroup.toUnitary (if μ = 0 then pauliChar 0 s else pauliChar 1 s))
  refine ⟨y, ?_, ?_, hdiv, htw, ?_, ?_⟩
  · intro h
    rw [h, twistField_zero] at htw
    apply hne 0
    rw [htw]
    simp [plaquetteHolonomy, squareHolonomy]
  · have hL : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L)
    have hle (l) : w l ≤ (L : ℝ) ^ K :=
      pow_le_pow_right₀ hL (linkLayer_le (Pi.single · 1) K Ω l)
    have hc' : (L : ℝ) ^ K ≤ c := le_self_pow₀ (one_le_pow₀ hL) (by decide)
    exact lt_of_le_of_lt (norm_ofFun_covariantGradScaling_le_two_mul (Pi.single · 1) W
      (w := w) (w' := fun z ↦ w z.1 ^ 2) (fun _ ↦ by unfold w; positivity)
      (fun _ ↦ sq_nonneg _) hc (by positivity : 0 ≤ Real.pi / 2 * (2 * s))
      (fun l ↦ (hle l).trans hc') (fun z ↦ pow_le_pow_left₀ (by unfold w; positivity)
        (hle z.1) 2) (fun l ↦ (y l : A)) (fun l ↦ (hy l).trans
          (mul_le_mul_of_nonneg_left (hw l) (by positivity)))) hsr
  · have hh := conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_ofSelfAdjoint_repr
      b ht hb W y
    simp only [← Module.Basis.ofSelfAdjoint_repr_coe, hdiv, Pi.zero_apply, map_zero,
      Finsupp.zero_apply] at hh
    exact hh
  · intro act data
    have hm : IsMinimalConfiguration act data Set.univ (data y) y :=
      isMinimalConfiguration_twistField_of_holonomy_eq_one (Pi.single · 1) univ W data
        (Set.mem_univ y) (by intro p _; rw [htw]; simp [plaquetteHolonomy, squareHolonomy])
    exact ⟨hm, hm.isCriticalConfiguration (S' := act) (fun _ ↦ rfl)
      (analyticAt_plaquetteAction_twistField (Pi.single · 1) t univ W y).differentiableAt⟩

/-- info:
'LatticeGauge.LargeField.exists_nonflat_twistField_eq_one_pauli'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nonflat_twistField_eq_one_pauli

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- Above two sites per block, even a complex bond matrix has a nonzero
real kernel vector. The statement allows an arbitrary torus side divisible
by the block side, at any depth. -/
theorem exists_ne_zero_mulVec_ofReal_eq_zero_of_levelBond
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    {n K : ℕ} [NeZero n] (hn : L ^ K ∣ n) (hv : 2 < (L ^ K) ^ Fintype.card ι)
    (P : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L K (fun _ ↦ univ) × κ)
      (((ι → ZMod n) × ι) × κ) ℂ) :
    ∃ d : ((ι → ZMod n) × ι) × κ → ℝ, d ≠ 0 ∧ P *ᵥ (fun i ↦ (d i : ℂ)) = 0 := by
  let X := ι → ZMod n
  let J := LevelBond (univ : Finset X) L K (fun _ ↦ univ)
  let C := {y : X // blockCorner L K y = y}
  have hl (r : J) : (r.1.1.1 : ℕ) = K := by
    rcases r.2.2.2.2.1 with h | h <;> rw [layer_const_univ] at h <;> exact h.symm
  have hc : Fintype.card J ≤ Fintype.card C * Fintype.card ι := by
    rw [← Fintype.card_prod]
    refine Fintype.card_le_of_injective (fun r ↦ (⟨r.1.1.2, by
      have hh := r.2.1
      rwa [hl r] at hh⟩, r.1.2)) fun r r' h ↦ ?_
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext ((hl r).trans (hl r').symm))
      (congrArg (fun z : C ↦ z.1) h.1)) h.2)
  have he : Fintype.card C * (L ^ K) ^ Fintype.card ι = Fintype.card X := by
    have hb : blockCorner (ι := ι) (n := n) (L ^ K) 1 = blockCorner L K := by
      funext y μ
      simp only [blockCorner, pow_one]
    have h := card_blockCorner_eq_self_mul_pow (ι := ι) (pow_pos (NeZero.pos L) K) hn
    rw [hb] at h
    exact h
  have hC : 0 < Fintype.card C := Nat.pos_of_ne_zero fun hz ↦ by
    rw [hz, zero_mul] at he
    exact (Fintype.card_pos (α := X)).ne he
  have hi : 0 < Fintype.card ι := Nat.pos_of_ne_zero fun hz ↦ by
    rw [hz, pow_zero] at hv
    omega
  have hlt : 2 * Fintype.card J < Fintype.card X * Fintype.card ι := by
    apply (Nat.mul_le_mul_left 2 hc).trans_lt
    rw [← mul_assoc, mul_comm 2, ← he]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hv hC) hi
  obtain ⟨d, hd, hP, -⟩ := Matrix.exists_ne_zero_mulVec_ofReal_eq_zero P
    (0 : Matrix Empty ((X × ι) × κ) ℂ) (by
      simp only [Fintype.card_empty, add_zero, Fintype.card_prod, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hlt Fintype.card_pos)
  exact ⟨d, hd, hP⟩

/-- info:
'LatticeGauge.LargeField.exists_ne_zero_mulVec_ofReal_eq_zero_of_levelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ne_zero_mulVec_ofReal_eq_zero_of_levelBond

/-- On arbitrarily deep full towers, arbitrarily small nonzero Landau points
at curved backgrounds satisfy the linear kernel equation and both estimates. -/
theorem exists_ne_zero_critical_curvedFibre_pauli (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    let b := Matrix.hermitianBasis (n := ι₂)
    let τ := tracePositiveLinearMap ι₂ ℂ ℂ
    let τc := (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
    let t := reCLM ∘L τc.restrictScalars ℝ
    let ht := fun x y : A ↦ congrArg Complex.re (tracePositiveLinearMap_mul_comm x y)
    let hb := reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul ι₂
    let σ := ((Unitary.conjRep ℝ A).subrepresentation (selfAdjoint.submodule ℝ A)
      Submodule.IsUnitaryConjInvariant.le_comap).toEuclideanUnitary b
        (fun u ↦ selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self ht hb u)
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ C ≥ 0, ∃ Cf ≥ 0, ∃ C₃ ≥ 0,
    ∀ {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι₂ → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → ∀ hΩ : IsDomainSequence L N K Mc ϱ Ω,
    let X := ι₂ → ZMod (towerSize L N K)
    let I := (X × ι₂) × (ι₂ × ι₂)
    let J := LevelBond (univ : Finset X) L K Ω × (ι₂ × ι₂)
    let B := {x : X × (ι₂ × ι₂) // x.1 ∈ (univ : Finset X)}
    ∀ α : ℝ, 0 < α → α ≤ ε → ∀ r > 0, ∃ W : LatticeLink X ι₂ → unitary A,
    (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, 0, 1, Fin.zero_lt_one⟩ ≠ 1) ∧
    W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ ∧
    let P : Matrix J I ℂ := Matrix.of fun r c ↦
      let i := K - r.1.1.1.1
      ((L : ℝ) ^ (Fintype.card ι₂ * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily W i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨c.1.1, c.1.2⟩, c.2) : ℝ)
    let U := diagonal fun r : J ↦ (levelBondWeight (Fintype.card ι₂) L r.1.1.1.1 a : ℂ)
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z σ)
    let D₀ := torusDiffMatrix (fun l ↦ σ (W l))
    let D := D₀.submatrix id (Subtype.val : B → X × (ι₂ × ι₂))
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q' a
    let M := torusHessianMatrix b t W
    let G := gaugeComplementHessian L K Ω b τ tracePositiveLinearMap_mul_comm hb W Q' a
    let Hπ := Matrix.constrainedMinimizer (G + D * R * Dᴴ + Pᴴ * U * P)⁻¹ P
    ∀ H₀ : Matrix (levelCoordIndex ι₂ (ι₂ × ι₂) L N K)
        ((Σ i : Fin (K + 1), retainedBonds L N K Ω i) × (ι₂ × ι₂)) ℂ,
    H₀ = Hπ.submatrix (fun c : levelCoordIndex ι₂ (ι₂ × ι₂) L N K ↦
        ((c.1.site, c.1.dir), c.2))
      (fun q : (Σ i : Fin (K + 1), retainedBonds L N K Ω i) × (ι₂ × ι₂) ↦
        (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q ↦ (L : ℂ) ^ (Fintype.card ι₂ * (K - (q.1.1 : ℕ)))) →
    let w := fun l : LatticeLink X ι₂ ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
    let S := covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ w z.1 ^ 2)
      (fun _ ↦ sq_nonneg _)
    let Φ := fun z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (toFun z)
    let H := retainedLift S b (retainedBonds L N K Ω) H₀
    let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
    ∀ χ : ScaledSup S → ScaledSup S, χ = (fun z ↦ z - H (Dl z)) →
    let coords := fun (z : ScaledSup S) (c : I) ↦ b.ofSelfAdjoint.repr (toFun z ⟨c.1.1, c.1.2⟩) c.2
    let Y := FineField ι₂ A L N K
    let data := fun (y : Y) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord contourFamily W i y l.1
    let F := fun z ↦ weightedWilsonActionC (Pi.single · 1) τc (fun _ ↦ 1) W (toFun (χ z))
    let act := fun v ↦ plaquetteAction (Pi.single · 1) t univ (twistField W v)
    (0 < K → Ω = (fun _ ↦ univ) → ∃ d : I → ℝ, d ≠ 0 ∧ P *ᵥ (fun i ↦ (d i : ℂ)) = 0) ∧
    ∃ y : Y, y ≠ 0 ∧ twistField W y = 1 ∧
    IsMinimalConfiguration act data Set.univ (data y) y ∧
    IsCriticalConfiguration id act data Set.univ (data y) y ∧
    (∃ β ≥ (0 : ℝ), ∀ i l j, ‖b.repr (data y i l) j‖ ≤ β) ∧
    ∃ s > 0, 2 * s ≤ r ∧
    let u := ofFun S (fun l ↦ (y l : A))
    ‖u‖ < s ∧ R *ᵥ (Dᴴ *ᵥ coords u) = 0 ∧
    ∃ x : ScaledSup S,
    let z := coords x
    let f := fun c : I ↦ fderiv ℂ F x
      (ofFun S (Pi.single ⟨c.1.1, c.1.2⟩ (b c.2 : A))) - (M *ᵥ z) c
    (y ≠ 0 → x ≠ 0) ∧ ‖x‖ < 2 * s ∧ (∀ l, IsSelfAdjoint (toFun x l)) ∧
    R *ᵥ (Dᴴ *ᵥ z) = 0 ∧ χ x = u ∧ (∀ i l, (data y i l : A) = fderiv ℂ Φ 0 x i l) ∧
    (∀ v : ScaledSup S, ‖v‖ ≤ 2 * s → χ v = u → v = x) ∧
    ‖χ x - x‖ ≤ C * ‖x‖ ^ 2 ∧
    (∀ u : X × ι₂, ‖euclideanField f u‖ ≤ Cf * (α + ‖x‖) * (layerScale L K Ω u.1 ^ 3)⁻¹) ∧
    (∀ d, P *ᵥ d = 0 → star d ⬝ᵥ ((M + D * R * Dᴴ + Pᴴ * U * P) *ᵥ z + f) = 0) ∧
    (Ω 0 = univ → ∀ β : ℝ, 0 ≤ β →
      (∀ i l j, ‖b.repr (data y i l) j‖ ≤ β) → ∀ (u : X) (μ : ι₂),
      ‖euclideanField ((D₀ᴴ * D₀) *ᵥ fun q ↦ z ((q.1, μ), q.2)) u‖ ≤
        C₃ * (α + ‖x‖ + β) * (layerScale L K Ω u ^ 3)⁻¹) := by
  intro b τ τc t ht hb σ
  refine (exists_critical_preimage_of_landau (ι := ι₂) (n := ι₂)
    hL ha).elim fun ν h ↦ h.elim fun ϱ h ↦ h.elim fun ε he ↦ he.2.elim fun ρ hρ ↦
    hρ.2.elim fun C hC ↦ hC.2.elim fun Cf hf ↦ hf.2.elim fun C₃ h₃ ↦ ?_
  have hρ' := hρ.1
  refine ⟨ν, ϱ, ε, he.1, C, hC.1, Cf, hf.1, C₃, h₃.1, ?_⟩
  intro N K Mc _ ϱ' Ω hN hϱ hΩ X I J B α hα hε' r hr
  let s := min ρ r / 4
  have hs : 0 < s := by unfold s; positivity
  have hs' : 4 * s = min ρ r := mul_div_cancel₀ _ (by norm_num)
  have hsρ : 4 * s ≤ ρ := hs'.trans_le (min_le_left _ _)
  have hsr : 4 * s ≤ r := hs'.trans_le (min_le_right _ _)
  have hs₂ : 2 * s ≤ 4 * s := mul_le_mul_of_nonneg_right (by norm_num) hs.le
  refine (exists_nonflat_twistField_eq_one_pauli Ω hα hs).elim fun W hw ↦
    hw.2.2.elim fun y hy ↦ ⟨W, hw.1, hw.2.1, ?_⟩
  have hW := hw.2.1
  have htw := hy.2.2.2.1
  intro P U Q' D₀ D R M G Hπ H₀ hH₀ w S Φ H Dl χ hχ coords Y data F act
  let u := ofFun S (fun l ↦ (y l : A))
  have hD : Dᴴ *ᵥ coords u = 0 := funext fun z ↦ congrFun hy.2.2.2.2.1 z.1
  have hlan : R *ᵥ (Dᴴ *ᵥ coords u) = 0 := by rw [hD, mulVec_zero]
  have hm := hy.2.2.2.2.2 data
  refine ⟨?_, y, hy.1, htw, hm.1, hm.2, ?_, s, hs, hs₂.trans hsr, hy.2.1, hlan, ?_⟩
  · intro hK hfull
    have hvK : 2 < (L ^ K) ^ Fintype.card ι₂ := by
      have hl : 3 ≤ L ^ K := hL.trans (le_self_pow₀ (show 1 ≤ L by omega) hK.ne')
      rw [Fintype.card_fin]
      exact lt_of_lt_of_le (by norm_num : 2 < 3 ^ 2) (Nat.pow_le_pow_left hl 2)
    have hj : ∀ Q : Matrix J I ℂ, ∃ d : I → ℝ, d ≠ 0 ∧ Q *ᵥ (fun i ↦ (d i : ℂ)) = 0 := by
      unfold J
      rw [hfull]
      exact exists_ne_zero_mulVec_ofReal_eq_zero_of_levelBond
        (show L ^ K ∣ towerSize L N K by rw [towerSize_eq]; exact dvd_mul_right _ _) hvK
    exact hj P
  swap
  · exact h₃.2 hN hϱ hΩ W α hα.le hε' hW H₀ hH₀ χ hχ s hs hsρ y hy.2.1 hlan hm.2
  let v := fun q : (Σ i : Fin (K + 1), retainedBonds L N K Ω i) × (ι₂ × ι₂) ↦
    ‖b.repr (data y q.1.1 q.1.2) q.2‖
  obtain ⟨β, hβ⟩ := (Set.finite_range v).bddAbove
  refine ⟨max 0 β, le_max_left _ _, fun i l j ↦ ?_⟩
  exact (hβ (Set.mem_range_self (f := v) (⟨i, l⟩, j))).trans (le_max_right _ _)

/-- info:
'LatticeGauge.LargeField.exists_ne_zero_critical_curvedFibre_pauli'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ne_zero_critical_curvedFibre_pauli

end LatticeGauge.LargeField
