/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CoarsePairing
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurved
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PosSemidefSubDiagonal

/-!
# The form of `Δ_π` at the lift of the coarse field

T. Bałaban, CMP 102 (1985), 277, (87)–(89); CMP 99 (1985), 389, (3.122), (3.126): at the lift
`h = H X` of a coarse field, the cross pairings `P(x, h)`, `P(h, x)` of the form of `Δ_π` vanish on
the kernel of the averages, and at a self-adjoint coarse field `Re P(h, h)` is bounded below by
the weights of the levels.

* `sq_norm_natCast_pow_mul_levelBondWeight`: `‖L^{d n}‖² a (L^n)^{-(d+4)} = a (L^n)^{d-4}`;
* `exists_pairing_retainedLift_eq_zero_and_neg_le_re_of_rows`: the two statements at the
  objects of `exists_linearizingMap_sub_regime_lift_of_rows`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- The weight of a bond of level `n` against the square of its normalisation `L^{d n}`. -/
theorem sq_norm_natCast_pow_mul_levelBondWeight {L : ℕ} [NeZero L] (d n : ℕ) (a : ℝ) :
    ‖(L : ℂ) ^ (d * n)‖ ^ 2 * levelBondWeight d L n a = a * ((L : ℝ) ^ n) ^ ((d : ℤ) - 4) := by
  have hx : (0 : ℝ) < (L : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) n
  have e1 : ‖(L : ℂ) ^ (d * n)‖ = ((L : ℝ) ^ n) ^ d := by
    rw [norm_pow, Complex.norm_natCast, mul_comm, pow_mul]
  rw [levelBondWeight, e1, zpow_sub₀ hx.ne', zpow_natCast, pow_add]
  field_simp

section Rows

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

include htr hb in
/-- **The form of `Δ_π` at the lift of a coarse field** (T. Bałaban, CMP 102 (1985), 277,
(87)–(89); CMP 99 (1985), 389, (3.122), (3.126)): at the objects of
`exists_linearizingMap_sub_regime_lift_of_rows`, with constants before the volume, for every
coarse field `X` and `h = H X`: `P(x, h) = P(h, x) = 0` whenever `Qb v(x) = 0`, and if `X` is
self-adjoint, `Re P(h, h) ≥ -a ∑ (L^{K-j})^{d-4} ‖c(X)‖²`, `c` the coordinates of `X`. -/
theorem exists_pairing_retainedLift_eq_zero_and_neg_le_re_of_rows
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ αs ϱs : ℝ, ∃ νs : ℕ, 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A)
        (P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ),
        (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
            fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          (∀ x : ScaledSup S, (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            P (T x) (T (H X)) = 0 ∧ P (T (H X)) (T x) = 0) ∧
          ((∀ j c, IsSelfAdjoint (X j c)) →
            -(a * ∑ p : Σ j : Fin (K + 1), retainedBonds L N K Ω j,
              ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) *
                ∑ i, ‖b.ofSelfAdjoint.repr (X p.1 p.2) i‖ ^ 2) ≤
              (P (T (H X)) (T (H X))).re) := by
  obtain ⟨ϱ₁, ε₁, ν₁, hε₁, H1⟩ :=
    exists_dotProduct_mulVec_repr_toFun_retainedLift_pullbackGauge_eq_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱ₂, ε₂, ν₂, hε₂, H2⟩ :=
    exists_pullbackGauge_coarse_eq_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱ₃, ε₃, ν₃, hε₃, H3⟩ :=
    exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  refine ⟨min ε₁ (min ε₂ ε₃), max ϱ₁ (max ϱ₂ ϱ₃), max ν₁ (max ν₂ ν₃),
    lt_min hε₁ (lt_min hε₂ hε₃),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S P hP ↦ ?_⟩
  intro T H X
  have hL1 : 1 ≤ L := by omega
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hle : ∀ ε : ℝ, α ≤ ε → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2 := fun ε hε p ↦
    (hWp p).trans (div_le_div_of_nonneg_right hε (sq_nonneg _))
  have hα1 : α ≤ ε₁ := hαα.trans (min_le_left _ _)
  have hα2 : α ≤ ε₂ := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα3 : α ≤ ε₃ := hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨S₀⟩ : Nonempty (ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A) :=
    ⟨⟨fun l ↦ layerScale L K Ω l.site,
      fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site,
      fun _ ↦ 0, fun _ ↦ le_rfl, 0⟩⟩
  have e := H1 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W
    (hle ε₁ hα1) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S₀
  have hG := (H2 N K (((le_max_left _ _).trans (le_max_right _ _)).trans hN) K Ω le_rfl
    hΩ.isMultiscaleGeometry ϱ (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ)
    hΩ.separated_of_one_le W (hle ε₂ hα2) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ _ rfl _ rfl).1
  have hU := ((H3 N K (((le_max_right _ _).trans (le_max_right _ _)).trans hN) K Ω le_rfl
    hΩ.isMultiscaleGeometry ϱ (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ)
    hΩ.separated_of_one_le W (hle ε₃ hα3) Qb hQb).2.2.2 _ rfl).2
  clear H1 H2 H3
  have hinj := Matrix.injective_vecMul_of_mul_eq_one (Matrix.mul_constrainedMinimizer hU)
  have hΛ := (hG.inv.mul_mul_conjTranspose_same hinj).inv
  have hTH : T (H X) = ScaledSup.toFun (retainedLift S₀ b (retainedBonds L N K Ω) H₀ X) :=
    funext fun l ↦ by
      change ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ X) l = _
      rw [retainedLift_apply, retainedLift_apply]
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun hX ↦ ?_⟩
  · rw [hP, hTH, (e (T x) X X).1, hx, zero_dotProduct]
  · rw [hP, hTH, (e (T x) X X).2.1, hx, zero_dotProduct]
  have hc : ∀ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
      starRingEnd ℂ (b.ofSelfAdjoint.repr (X q.1.1 q.1.2) q.2) =
        b.ofSelfAdjoint.repr (X q.1.1 q.1.2) q.2 := fun q ↦ by
    rw [← Module.Basis.ofSelfAdjoint_repr_star, (hX q.1.1 q.1.2).star_eq]
  have hm : ∀ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
      starRingEnd ℂ ((L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) =
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) := fun q ↦ by
    simp only [map_pow, map_natCast]
  have hg : Function.Injective fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
      (retainedLevelBond hΩ q.1.1 q.1.2, q.2) := fun q q' h ↦ by
    have h' : (retainedLevelBond hΩ q.1.1 q.1.2, q.2) =
        (retainedLevelBond hΩ q'.1.1 q'.1.2, q'.2) := h
    exact Prod.ext (retainedLevelBond_injective hΩ (Prod.mk.inj h').1)
      (Prod.mk.inj h').2
  have key := hΛ.posSemidef.neg_sum_le_re_dotProduct_diagonal_mul_submatrix_sub_mulVec
    (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ ↦
      levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) hg hm hc
  have hsum : ∑ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
      ‖(L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))‖ ^ 2 *
        levelBondWeight (Fintype.card ι) L (K - (q.1.1 : ℕ)) a *
          ‖b.ofSelfAdjoint.repr (X q.1.1 q.1.2) q.2‖ ^ 2 =
      a * ∑ p : Σ j : Fin (K + 1), retainedBonds L N K Ω j,
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) *
          ∑ i, ‖b.ofSelfAdjoint.repr (X p.1 p.2) i‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    dsimp only
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq_norm_natCast_pow_mul_levelBondWeight]
    ring
  subst hWb
  calc -(a * ∑ p : Σ j : Fin (K + 1), retainedBonds L N K Ω j,
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) *
          ∑ i, ‖b.ofSelfAdjoint.repr (X p.1 p.2) i‖ ^ 2) =
      -∑ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
        ‖(L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))‖ ^ 2 *
          levelBondWeight (Fintype.card ι) L (K - (q.1.1 : ℕ)) a *
            ‖b.ofSelfAdjoint.repr (X q.1.1 q.1.2) q.2‖ ^ 2 := by rw [hsum]
    _ ≤ (P (T (H X)) (T (H X))).re := by
      rw [hP, hTH, (e 0 X X).2.2]
      exact key

end Rows

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.sq_norm_natCast_pow_mul_levelBondWeight'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sq_norm_natCast_pow_mul_levelBondWeight

/-- info:
'LatticeGauge.Multiscale.exists_pairing_retainedLift_eq_zero_and_neg_le_re_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_pairing_retainedLift_eq_zero_and_neg_le_re_of_rows
