/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Reconstruction
public import GibbsMeasure.Model.ChamberDirac.BlockPenaltyTwist
public import GibbsMeasure.Model.ChamberDirac.BlockSupBound

/-!
# Constant connections in the chamber renormalization

The covariant phases obtained from the nested contour sums agree with the cell phases up to
the constant phase of the block centre. That phase cancels between the average and its reverse.
The reconstruction mean field therefore gives exactly the periodic coarse matrix whose twist
dependence is controlled by `BlockPenaltyTwist`. The fine reconstruction operator is
`blockTorusOperator` itself; its exponentially weighted `L²` inverse is uniformly bounded for
arbitrary real holonomy, nonnegative mass, mesh, level and volume, with the penalty in a fixed
positive interval. For mass between zero and one, the inverse also has a uniform weighted
block-majorant bound, obtained by smoothing on the covering lattice.

For doubled Hermitian Clifford spins in dimensions two and three,
`exists_abs_log_det_nestedBlock_le` proves positivity and bounds the log determinant ratio by
`C * -log (1 - exp (-κ μ J)) + 2 S₄ K J^(d-4) exp (-g J)`.
The constants are independent of the level `k ≥ 1`, coarse side `J`, mass `0 < μ ≤ 1`, and both
constant connections. The coefficient is `(1 - L⁻¹) / (1 - L⁻ᵏ)`, with fixed integer `L > 1`.
No separate level matrix is defined: the theorem uses `b - b Q H` with the existing `meanField`.
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AffineSignedPerm

section Phase

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [DecidableEq B]

/-- A common phase of the averaging frame cancels from the coarse operator. -/
theorem blockPenaltyDirac_mul_const_phase
    (p : (Fin (n + 1) → ℤ) →+ X) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (β : X × SignedPerm (Fin (n + 1)) → B) (φ : X × SignedPerm (Fin (n + 1)) → Circle)
    (γ : Fin (n + 1) → Matrix s s ℂ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (b : ℝ) (c : Circle) :
    blockPenaltyDirac p w ρ M β (fun v ↦ φ v * c) γ u b =
      blockPenaltyDirac p w ρ M β φ γ u b := by
  have hc : (c : ℂ) * starRingEnd ℂ c = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hQ : blockAverage (s := s) β (fun v ↦ φ v * c) = (c : ℂ) • blockAverage β φ := by
    ext a d
    simp only [blockAverage_apply, Circle.coe_mul, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hQ' : blockLift (s := s) β (fun v ↦ φ v * c) =
      starRingEnd ℂ c • blockLift β φ := by
    ext a d
    simp only [blockLift_apply, Circle.coe_mul, map_mul, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hP : blockMean (s := s) β (fun v ↦ φ v * c) = blockMean β φ :=
    blockMean_mul_comp β φ (fun _ ↦ c)
  simp only [blockPenaltyDirac, hP, hQ, hQ', Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm (starRingEnd ℂ c), hc, mul_one]

end Phase

section Reconstruction

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]

/-- The coarse matrix reconstructed from `H = meanField` equals the existing chamber coarse
operator, including the mesh scaling of both the hopping weights and the mass. -/
theorem smul_one_sub_smul_blockAverage_mul_meanField
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β : X → B) (φ : X → Circle) (η b μ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) :
    (b : ℂ) • 1 - (b : ℂ) •
      (blockAverage (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
        meanField p γ w ρ u β φ η b μ) =
      blockPenaltyDirac p (η⁻¹ • w) ρ (η⁻¹ * (ρ / 2 * ∑ i, w i) + μ)
        (fun v ↦ β v.1) (fun v ↦ φ v.1) γ u b := by
  rw [blockPenaltyDirac_eq_terminalCoarseMaps, ChamberDirac.terminalCoarseMaps,
    chamberDirac_smul_weights_add_mass, chamberDirac_eq_sum_bondDifference p γ w ρ u hw]
  simp only [Complex.ofReal_inv, meanField, meanFieldC, bondDifference,
    blockAverage, blockLift]

end Reconstruction

section Torus

variable {n L k J : ℕ} [NeZero L] [NeZero J]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J)))

/-- The nested path phase at a constant connection is the Bloch cell phase times the common
phase of the block centre. This includes every intermediate level, without a path hypothesis. -/
theorem exp_nestedContourSumₗ_eq_cellPhaseCircle (θ : Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ZMod (L ^ k * J)) (g : SignedPerm (Fin (n + 1))) :
    Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
      (fun l ↦ θ l.dir / (L ^ k : ℕ))) =
      cellPhaseCircle (L ^ k) θ ((ZMod.fineEquiv (L ^ k) J _ _) (x, g)).2 *
        Circle.exp (-((∑ ν, θ ν * ((L ^ k / 2 : ℕ) : ℝ)) / (L ^ k : ℕ))) := by
  rw [Abelian.nestedContourSumₗ_const p L k (fun ν ↦ ((x ν).val : ℤ))
    (fun ν ↦ θ ν / (L ^ k : ℕ)), cellPhaseCircle, ← Circle.exp_add]
  congr 1
  have hr (ν) :
      ((((ZMod.fineEquiv (L ^ k) J _ _) (x, g)).2.1 ν).val : ℝ) =
        (((x ν).val % L ^ k : ℕ) : ℝ) := by
    change (((((x ν).val % L ^ k : ℕ) : ZMod (L ^ k)).val) : ℝ) = _
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos (L ^ k))) ]
  simp only [LatticeGauge.blockOffset, Int.cast_sub, Int.cast_natCast,
    ← Int.natCast_emod, Int.cast_natCast, hr]
  simp only [mul_sub, sum_sub_distrib, div_mul_eq_mul_div, ← sum_div]
  ring

/-- For a constant connection, the actual nested-contour mean equals the mean in the lifted
linear gauge. The block-centre phase cancels separately on each block. -/
theorem blockMean_exp_nestedContourSumₗ_const
    {s : Type*} [DecidableEq s] (θ : Fin (n + 1) → ℝ) :
    blockMean (s := s)
      (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1)) ↦
        torusBlockIndex (L ^ k) J v.1)
      (fun v ↦ Circle.exp (Abelian.nestedContourSumₗ p L k
        (fun ν ↦ ((v.1 ν).val : ℤ)) (fun l ↦ θ l.dir / (L ^ k : ℕ)))) =
    blockMean (s := s)
      (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1)) ↦
        torusBlockIndex (L ^ k) J v.1)
      (fun v ↦ Circle.exp (∑ ν, θ ν / (L ^ k : ℕ) * (v.1 ν).val)) := by
  let β := torusBlockIndex (L ^ k) J (ι := Fin (n + 1))
  let χ := fun y : Fin (n + 1) → ZMod J ↦ Circle.exp
    (-(∑ ν, θ ν / (L ^ k : ℕ) *
      (blockCenter (L ^ k) (fun μ ↦ ((y μ).val : ℤ)) ν : ℝ)))
  have hphase (x : Fin (n + 1) → ZMod (L ^ k * J)) :
      Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
        (fun l ↦ θ l.dir / (L ^ k : ℕ))) =
      Circle.exp (∑ ν, θ ν / (L ^ k : ℕ) * (x ν).val) * χ (β x) := by
    have hindex : (fun ν ↦ ((β x ν).val : ℤ)) =
        blockIndex (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) := by
      funext ν
      simp [β, val_torusBlockIndex, blockIndex, Int.natCast_ediv]
    have hdecomp := blockCenter_blockIndex_add_blockOffset (L ^ k)
      (fun ν ↦ ((x ν).val : ℤ))
    rw [← hindex] at hdecomp
    rw [Abelian.nestedContourSumₗ_const p L k (fun ν ↦ ((x ν).val : ℤ))
      (fun ν ↦ θ ν / (L ^ k : ℕ))]
    change Circle.exp _ = Circle.exp _ * Circle.exp _
    rw [← Circle.exp_add]
    congr 1
    calc
      _ = ∑ ν, θ ν / (L ^ k : ℕ) *
          ((x ν).val - (blockCenter (L ^ k) (fun μ ↦ ((β x μ).val : ℤ)) ν : ℝ)) := by
        refine Finset.sum_congr rfl fun ν _ ↦ congrArg (fun r : ℝ ↦ θ ν / (L ^ k : ℕ) * r) ?_
        have he := congrFun hdecomp ν
        have he' :
            (blockCenter (L ^ k) (fun μ ↦ ((β x μ).val : ℤ)) ν : ℝ) +
              (blockOffset (L ^ k) (fun μ ↦ ((x μ).val : ℤ)) ν : ℝ) = (x ν).val := by
          exact_mod_cast he
        linarith
      _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [sub_eq_add_neg]
  simp_rw [hphase]
  exact blockMean_mul_comp _ _ χ

/-- The actual reconstruction operator at a constant connection is the block torus operator,
including the nested-contour phases and the physical mesh factor. -/
theorem blockedOperator_constant_eq_blockTorusOperator
    {s : Type*} [Fintype s] [DecidableEq s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (θ : Fin (n + 1) → ℝ) :
    blockedOperator p γ w ρ (constantLink fun ν ↦ θ ν / (L ^ k : ℕ))
      (torusBlockIndex (L ^ k) J)
      (fun x ↦ Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
        (fun l ↦ θ l.dir / (L ^ k : ℕ)))) (L ^ k : ℕ)⁻¹ b μ =
      blockTorusOperator p γ w ρ μ b θ := by
  rw [blockedOperator_eq, ← chamberDirac_eq_sum_bondDifference p γ w ρ _ hw]
  have hφ : (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1)) ↦
      Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((v.1 ν).val : ℤ))
        (fun l ↦ θ l.dir / (L ^ k : ℕ)))) =
      fun v ↦ cellPhaseCircle (L ^ k) θ ((ZMod.fineEquiv (L ^ k) J _ _) v).2 *
        Circle.exp (-((∑ ν, θ ν * ((L ^ k / 2 : ℕ) : ℝ)) / (L ^ k : ℕ))) :=
    funext fun v ↦ exp_nestedContourSumₗ_eq_cellPhaseCircle p θ v.1 v.2
  rw [hφ, blockMean_mul_comp _ _ (fun _ ↦
    Circle.exp (-((∑ ν, θ ν * ((L ^ k / 2 : ℕ) : ℝ)) / (L ^ k : ℕ))))]
  simp only [blockTorusOperator, Complex.ofReal_inv, inv_inv, Complex.ofReal_natCast,
    cellPhase_ofReal, blockMean]
  rfl

/-- The level matrix formed from the reconstruction mean field and the actual nested contour
phases is exactly the coarse periodic block matrix. -/
theorem smul_one_sub_smul_blockAverage_mul_meanField_constant
    {s : Type*} [Fintype s] [DecidableEq s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (θ : Fin (n + 1) → ℝ) :
    let φ := fun x : Fin (n + 1) → ZMod (L ^ k * J) ↦
      Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
        (fun l ↦ θ l.dir / (L ^ k : ℕ)))
    let β := torusBlockIndex (L ^ k) J (ι := Fin (n + 1))
    let e := ZMod.fineEquiv (L ^ k) J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
    (b : ℂ) • 1 - (b : ℂ) •
      (blockAverage (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) ×
        SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
        meanField p γ w ρ (constantLink fun ν ↦ θ ν / (L ^ k : ℕ)) β φ
          (L ^ k : ℕ)⁻¹ b μ) =
      blockPenaltyDirac p (((L ^ k : ℕ) : ℝ) • w) ρ ((L ^ k : ℕ) * (ρ / 2 * ∑ i, w i) + μ)
        (fun v ↦ (e v).1) (fun v ↦ cellPhaseCircle (L ^ k) θ (e v).2) γ
        (constantLink fun ν ↦ θ ν / (L ^ k : ℕ)) b := by
  dsimp only
  rw [smul_one_sub_smul_blockAverage_mul_meanField p γ w ρ
    (constantLink fun ν ↦ θ ν / (L ^ k : ℕ)) (torusBlockIndex (L ^ k) J)
    (fun x ↦ Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
      (fun l ↦ θ l.dir / (L ^ k : ℕ)))) ((L ^ k : ℕ) : ℝ)⁻¹ b μ hw, inv_inv]
  have hφ : (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1)) ↦
      Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((v.1 ν).val : ℤ))
        (fun l ↦ θ l.dir / (L ^ k : ℕ)))) =
      fun v ↦ cellPhaseCircle (L ^ k) θ ((ZMod.fineEquiv (L ^ k) J _ _) v).2 *
        Circle.exp (-((∑ ν, θ ν * ((L ^ k / 2 : ℕ) : ℝ)) / (L ^ k : ℕ))) :=
    funext fun v ↦ exp_nestedContourSumₗ_eq_cellPhaseCircle p θ v.1 v.2
  rw [hφ, blockPenaltyDirac_mul_const_phase]
  rfl

end Torus

section Bound

variable {n L : ℕ} [NeZero L] {s : Type*} [Fintype s] [DecidableEq s]

/-- The actual nested-contour reference is invertible and has a uniform exponentially weighted
`L²` inverse bound for every real constant connection. No restriction on torus holonomy, level,
volume, or nonnegative mass is needed. -/
theorem exists_isUnit_blockedOperator_constant_and_l2_opNorm_exp_conj_inv_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ a > 0, ∃ C > 0, ∀ (L : ℕ) [NeZero L] (k J : ℕ) [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ → bl ≤ b → b ≤ bu →
      let F := blockedOperator p γ w ρ (constantLink fun ν ↦ θ ν / (L ^ k : ℕ))
        (torusBlockIndex (L ^ k) J)
        (fun x ↦ Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ l.dir / (L ^ k : ℕ)))) (L ^ k : ℕ)⁻¹ b μ
      IsUnit F ∧ ∀ x₀ : Fin (n + 1) → ZMod (L ^ k * J),
        ‖diagonal (fun z : ((Fin (n + 1) → ZMod (L ^ k * J)) ×
            SignedPerm (Fin (n + 1))) × s ↦
          (Real.exp (a / (L ^ k : ℕ) * torusDist z.1.1 x₀) : ℂ)) * F⁻¹ *
          diagonal (fun z : ((Fin (n + 1) → ZMod (L ^ k * J)) ×
            SignedPerm (Fin (n + 1))) × s ↦
          (Real.exp (-(a / (L ^ k : ℕ) * torusDist z.1.1 x₀)) : ℂ))‖ ≤ C := by
  obtain ⟨a, ha, C, hC, hbound⟩ := exists_l2_opNorm_exp_conj_blockTorusOperator_inv_le
    (bu := bu) hγ hγγ hw hρ hw0 hbl
  refine ⟨a, ha, C, hC, fun L _ k J _ p hp θ μ b hμ hb hb' ↦ ?_⟩
  dsimp only
  rw [blockedOperator_constant_eq_blockTorusOperator p γ w ρ μ b hw θ]
  refine ⟨isUnit_blockTorusOperator p hp hγ hγγ hw hρ hw0 hμ (hbl.trans_le hb) θ,
    fun x₀ ↦ ?_⟩
  refine hbound (L ^ k) J p hp θ μ b hμ hb hb'
    (fun x ↦ a / (L ^ k : ℕ) * torusDist x x₀) ?_
  intro x y
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / (L ^ k : ℕ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := torusDist_triangle x y x₀
  have h2 := torusDist_triangle y x x₀
  rw [torusDist_comm y x] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The inverse of the actual nested-contour reference has a uniform weighted block-majorant
bound. The constants precede the level, mesh, volume, and arbitrary constant connection. -/
theorem exists_isUnit_blockedOperator_constant_and_blockMajorantNorm_inv_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hn : 1 ≤ n) (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ a > 0, ∃ K ≥ 1, ∀ (L : ℕ) [NeZero L] (k J : ℕ) [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ bu →
      let F := blockedOperator p γ w ρ (constantLink fun ν ↦ θ ν / (L ^ k : ℕ))
        (torusBlockIndex (L ^ k) J)
        (fun x ↦ Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ l.dir / (L ^ k : ℕ)))) (L ^ k : ℕ)⁻¹ b μ
      IsUnit F ∧ (blockMajorantNorm (expWeight a torusDist)
        (fun x : ((Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1))) × s ↦
          torusBlockIndex (L ^ k) J x.1.1) (fun x ↦ torusBlockIndex (L ^ k) J x.1.1)
        F⁻¹ : ℝ) ≤ K := by
  obtain ⟨a, ha, K, hK, hbound⟩ := exists_blockMajorantNorm_blockTorusOperator_inv_le
    (bu := bu) hn hγ hγγ hw hρ hw0 hbl
  refine ⟨a, ha, K, hK, fun L _ k J _ p hp θ μ b hμ hμ1 hb hb' ↦ ?_⟩
  dsimp only
  rw [blockedOperator_constant_eq_blockTorusOperator p γ w ρ μ b hw θ]
  exact ⟨isUnit_blockTorusOperator p hp hγ hγγ hw hρ hw0 hμ (hbl.trans_le hb) θ,
    hbound (L ^ k) J p hp θ μ b hμ hμ1 hb hb'⟩

/-- The determinant of the level operator with the nested covariant averages is positive, and
its real log-ratio is bounded uniformly in the level. The penalty is the explicit running
coefficient `(1 - L⁻¹) / (1 - L⁻ᵏ)`; no phase, scaling, or coefficient estimate is assumed. -/
theorem exists_abs_log_det_nestedBlock_le
    {σ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hσ : ∀ ν, (σ ν).IsHermitian)
    (hσσ : ∀ ν ξ, σ ν * σ ξ + σ ξ * σ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : 1 ≤ n) (hn' : n ≤ 2) (hL : 1 < L) :
    ∃ κ > 0, ∃ C ≥ 0, ∃ K > 0, ∃ g > 0, g ≤ 1 ∧
      ∀ (k J : ℕ) [NeZero J], 1 ≤ k →
      ∀ (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ θ θ' : Fin (n + 1) → ℝ,
      let Γ := fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)
      let b := (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)
      let β := torusBlockIndex (L ^ k) J (ι := Fin (n + 1))
      let φ := fun θ (x : Fin (n + 1) → ZMod (L ^ k * J)) ↦
        Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ l.dir / (L ^ k : ℕ)))
      let D : (Fin (n + 1) → ℝ) →
          Matrix ((Fin (n + 1) → ZMod J) × (s ⊕ s))
            ((Fin (n + 1) → ZMod J) × (s ⊕ s)) ℂ := fun θ ↦
        (b : ℂ) • 1 - (b : ℂ) •
        (blockAverage (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) ×
          SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ θ v.1) *
          meanField p Γ w ρ (constantLink fun ν ↦ θ ν / (L ^ k : ℕ)) β (φ θ)
            (L ^ k : ℕ)⁻¹ b μ)
      0 < (D θ).det ∧
        |Real.log ((D θ).det.re / (D θ').det.re)| ≤
          C * -Real.log (1 - Real.exp (-(κ * μ * J))) +
            2 * (∑' l : Fin (n + 1) → ℤ, ‖l‖ ^ (-4 : ℝ)) * K *
              (J : ℝ) ^ ((n + 1 : ℕ) - (4 : ℝ)) * Real.exp (-(g * J)) := by
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have ht0 : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have ht1 : (L : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hLr
  have hbl : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.mpr ht1
  obtain ⟨κ, hκ, C, hC, K, hK, g, hg, hg1, hbound⟩ :=
    exists_abs_log_det_blockPenaltyDirac_torus_div_le (bu := 1)
      hσ hσσ hw hρ hw0 hn hn' hbl
  refine ⟨κ, hκ, C, hC, K, hK, g, hg, hg1, ?_⟩
  intro k J _ hk p hp μ hμ hμ1 θ θ'
  let b := (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)
  have hpow : ((L : ℝ)⁻¹) ^ k ≤ (L : ℝ)⁻¹ := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]
    exact mul_le_of_le_one_left ht0 (pow_le_one₀ ht0 ht1.le)
  have hden : 0 < 1 - ((L : ℝ)⁻¹) ^ k := by linarith
  have hb : 1 - (L : ℝ)⁻¹ ≤ b := by
    apply (le_div_iff₀ hden).mpr
    have := pow_nonneg ht0 k
    nlinarith
  have hb1 : b ≤ 1 := by
    apply (div_le_one hden).mpr
    linarith
  have hpos : 0 < b := hbl.trans_le hb
  have hf := hbound (L ^ k) J p hp μ b hμ hμ1 hb hb1 θ θ'
  dsimp only at hf ⊢
  have hD (ζ) := smul_one_sub_smul_blockAverage_mul_meanField_constant p
    (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ μ b hw ζ
  dsimp only [b] at hD
  simp_rw [hD]
  refine ⟨?_, hf⟩
  apply det_blockPenaltyDirac_pos p _ ρ _ _ _ hσ hρ.le
    (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hw0 i).le) _ hpos
  simp only [← Finset.mul_sum]
  nlinarith

end Bound

end AffineSignedPerm
