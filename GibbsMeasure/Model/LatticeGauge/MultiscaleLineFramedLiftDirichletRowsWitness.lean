/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineFramedLiftDirichletRows
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectSupWitness

/-!
# Curved witnesses of the right inverse of the rows of a domain and its line covariance

The hypotheses of
`IsLevelBondRowsOn.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le` hold
together on a domain `S ≠ univ` at the curved background of `exists_curved_domain_datum` (`2 × 2`
matrices with the adjoint representation, `ε` small), for a geometry of one layer (`Ω₁ = ∅`), where
every site is a cell corner and the covariant line sums of `S` with the cell sums are in the class.

* `exists_isLevelBondRowsOn_and_mul_eq_one_curved_witness`.
* `exists_blockNorm_inv_lineCovariance_on_curved_witness`: the same datum with `E = 1` for
  `blockNorm_inv_lineCovariance_multiscaleOneFormOperator_on_add_le`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

attribute [local instance] instDecidableEqLevelBondRows in
/-- **A curved joint witness of the right inverse of rows in the class on a domain**: at the
curved background `W` of `exists_curved_domain_datum` (a domain `S ≠ univ`, `2 × 2` matrices
curved at every plaquette of the `(μ₀, ν₀)` planes) with `ε` small, on the geometry of one layer
`Ω₁ = ∅` (every site a cell corner), the covariant line sums of `S` with the cell sums are in
`IsLevelBondRowsOn S` at `R = d + 1`, `q = 0`, `K_Q = 1`, the adjoint colour field has its
plaquettes within `κ₀` of `1`, `δ₁ < 1`, and the hypotheses of
`IsLevelBondRowsOn.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le` hold together
(`δ₂ = 0`), for every ordering.

Exercises: (i) premise satisfiability, jointly, including the class, the regime `δ₁ < 1` (met by
the smallness of `ε`) and the counting condition; (iii) `S ≠ univ`, the curvature at every
plaquette of the `(μ₀, ν₀)` planes and `κ₀ > 0` are stated in the same example. Not a geometry of
several layers: with `Ω₁ = ∅` the field `ward` of the class holds because every site is a cell
corner; at `Ω₁ ≠ ∅` the covariant line sums are not in the class at a curved field
(`not_isLevelBondRows_levelLineSumMatrix_curved_witness`), and the rows of the class there are the
print's. -/
theorem exists_isLevelBondRowsOn_and_mul_eq_one_curved_witness
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (κ₀ δ₁ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then ∅ else univ
      IsMultiscaleGeometry L 1 Ω ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧ 0 < κ₀ ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          κ₀ / layerScale L 1 Ω p.site ^ 2) ∧
      δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))) ∧ δ₁ < 1 ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      IsLevelBondRowsOn S L 1 Ω o (fun l ↦ 𝒜 (W l))
        (layerCellSumMatrix o L 1 Ω (fun l ↦ 𝒜 (W l))) a (Fintype.card ι + 1) 0 1
        (levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))) ∧
      ∃ T : Matrix (BondOn S κ) (LevelBond S L 1 Ω × κ) ℂ,
        (levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : BondOn S κ → _) * T = 1 ∧
        ∀ y : LevelBond S L 1 Ω × κ → ℂ,
          RCLike.re (star (T *ᵥ y) ⬝ᵥ
              (multiscaleOneFormOperator S L 1 Ω (fun l ↦ 𝒜 (W l))
                (layerCellSumMatrix o L 1 Ω (fun l ↦ 𝒜 (W l)))
                (levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))) a *ᵥ (T *ᵥ y))) ≤
            ((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + 0) ^ 2) * ((1 - (δ₁ + 0))⁻¹) ^ 2 *
            ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hL1 : 1 ≤ L := hL0
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hτ : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (x * y) = τᵣ (y * x) :=
    fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τᵣ‖ *
      ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
      (14 * Fintype.card ι * (L : ℝ) ^ 3) *
      (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (Fintype.card ι + 1) * L * (1 + L) *
      (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) * (14 * Fintype.card ι * (L : ℝ) ^ 3) :=
    ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  have hY0 : 0 ≤ Y := by
    rw [hY]
    positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (2 * (X + Y + 1)) := ⟨_, rfl⟩
  have hXY : 0 < 2 * (X + Y + 1) := by linarith
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have hXt : X * t ≤ 1 / 2 := by
    rw [ht, ← mul_div_assoc, mul_one, div_le_div_iff₀ hXY (by norm_num)]
    linarith
  have hYt : Y * t ≤ 1 / 2 := by
    rw [ht, ← mul_div_assoc, mul_one, div_le_div_iff₀ hXY (by norm_num)]
    linarith
  have hCρ1 : (0 : ℝ) < Cρ + 1 := by linarith
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, -, hgeom, -, -, hSne, -, hU, hcurv, -, -⟩ :=
    exists_curved_domain_datum b τ hb (L := L) hμν proj hproj 0 (div_pos ht0 hCρ1)
      (12 * L + 16 * Fintype.card ι + 16)
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = (Cρ + 1) * ε := ⟨_, rfl⟩
  have hκ₀0 : 0 < κ₀ := by
    rw [hκ₀]
    positivity
  have hκ₀t : κ₀ ≤ t := by
    rw [hκ₀]
    calc (Cρ + 1) * ε ≤ (Cρ + 1) * (t / (Cρ + 1)) := mul_le_mul_of_nonneg_left hεε hCρ1.le
      _ = t := by field_simp
  have hδ : √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))) < 1 := by
    have hA : ((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀)) = (X * κ₀) * (Y * κ₀) := by
      rw [hX, hY]
      ring
    have h1 : X * κ₀ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hκ₀t hX0).trans hXt
    have h2 : Y * κ₀ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hκ₀t hY0).trans hYt
    rw [hA, Real.sqrt_lt' one_pos]
    calc X * κ₀ * (Y * κ₀) ≤ 1 / 2 * (1 / 2) :=
          mul_le_mul h1 h2 (mul_nonneg hY0 hκ₀0.le) (by norm_num)
      _ < 1 ^ 2 := by norm_num
  -- the geometry of one layer
  have hgeom' : IsMultiscaleGeometry L 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ) :=
    ⟨hgeom.one_le, hgeom.pow_dvd, fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1),
      fun j h1 h2 x y _ hx ↦ by
        obtain rfl : j = 1 := le_antisymm h2 h1
        simp at hx⟩
  have hlayer : ∀ x : ι → ZMod (towerSize L (N + 1) 1), layer 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ) x = 0 :=
    fun x ↦ by
      rw [layer, Nat.findGreatest_eq_zero_iff]
      intro j hj hj1
      obtain rfl : j = 1 := le_antisymm hj1 hj
      simp
  have hcorner : ∀ x : ι → ZMod (towerSize L (N + 1) 1), layerCorner L 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ) x = x :=
    fun x ↦ by
      rw [layerCorner, hlayer x]
      funext μ
      simp [blockCorner]
  have hscale : ∀ x : ι → ZMod (towerSize L (N + 1) 1), layerScale L 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ) x = 1 :=
    fun x ↦ by rw [layerScale, hlayer x, pow_zero]
  have hUA : ∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L 1
          (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
          p.site ^ 2 := fun p ↦ by
    have h := map_plaquetteHolonomy (e := (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)))
      (selfAdjoint.adjointColour b τᵣ hτ hb) W p
    rw [show (fun l ↦ 𝒜 (W l)) = (selfAdjoint.adjointColour b τᵣ hτ hb) ∘ W from rfl, ← h,
      hscale, one_pow, div_one]
    refine (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb _).trans ?_
    rw [← hCρdef, hκ₀]
    exact mul_le_mul (by linarith) ((hU p).trans (div_le_self hε.le
      (one_le_pow₀ (one_le_layerScale hL1 _)))) (norm_nonneg _) hCρ1.le
  have hn := (le_towerSize_of_twelve_mul_add_le (L := L) (N := N + 1) (Fintype.card ι)
    (le_refl 1) hνN).2.2.2
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hr₂ : (0 : ℝ) ≤ 4 * Fintype.card ι * L := by positivity
  have hr₃ : (0 : ℝ) ≤ 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L := by positivity
  have hr₁ : (0 : ℝ) ≤ 2 * Fintype.card ι * ((L : ℝ) + 2) := by positivity
  have hr₄ : (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 2) * L := by positivity
  have hlog : (Fintype.card ι : ℝ) * Real.log L ≤ Fintype.card ι * L :=
    mul_le_mul_of_nonneg_left (Real.log_le_self hLpos.le) hd0
  refine ⟨N, S, W, κ₀, _, hgeom', fun x hx ↦ absurd hx (by simp), hSne, hκ₀0, hcurv, hUA, rfl,
    hδ, fun o ho ho' ↦ ?_⟩
  have hQ := (isLevelBondRowsOn_levelLineSumMatrix_iff hgeom' S o (fun l ↦ 𝒜 (W l))
    (layerCellSumMatrix o L 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
      (fun l ↦ 𝒜 (W l))) a).2
    (mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_forall_layerCorner_eq
      (fun x _ ↦ hcorner x) o (fun l ↦ 𝒜 (W l)) a _)
  exact ⟨hQ, hQ.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le ho ho' hgeom'
    (fun x hx ↦ absurd hx (by simp))
    (ϱ := 2 * Fintype.card ι * ((L : ℝ) + 2) + 3 + 4 * Fintype.card ι * L +
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L + 2 * ((Fintype.card ι : ℝ) + 2) * L +
      4 * Fintype.card ι * L)
    (by linarith) (by linarith) (by linarith)
    (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) hκ₀0.le hUA hn ha
    (by push_cast; linarith) (σ := 1) one_pos (by linarith) le_rfl rfl (δ₂ := 0)
    (zero_mul _).symm (by rw [add_zero]; exact hδ)⟩


attribute [local instance] instDecidableEqLevelBondRows in
/-- **A curved joint witness of the decay of the inverse line covariance of a domain**: at the
curved one-layer datum of `exists_isLevelBondRowsOn_and_mul_eq_one_curved_witness`, with the
covariant line sums of `S` as the rows, the cell sums as the averaging and `E = 1`, the hypotheses
of `blockNorm_inv_lineCovariance_multiscaleOneFormOperator_on_add_le` hold together at the rate
`ν = 1`: `h3` at `C = 1`, `hA` and `hY` at their own values plus one, and the right inverse of the
witness with the energy constant `‖G_S⁻¹ + 1‖ ‖T‖² L^{d+4} + 1`; so the blocks of the inverse of
the normalised line covariance decay at a rate `t > 0`.

Exercises: (i) premise satisfiability, jointly; (iii) `S ≠ univ` and the curvature at every
plaquette of the `(μ₀, ν₀)` planes are stated in the same example. Not (ii): the constants are
those of finite dimension, and `E = 1` makes the lower bound immediate. -/
theorem exists_blockNorm_inv_lineCovariance_on_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then ∅ else univ
      S ≠ univ ∧ (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∃ c t : ℝ, 0 < c ∧ 0 < t ∧ ∀ c₁ c₂ : LevelBond S L 1 Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond S L 1 Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            ((levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))).submatrix id
                (Subtype.val : BondOn S κ → _) *
              (multiscaleOneFormOperator S L 1 Ω (fun l ↦ 𝒜 (W l))
                  (layerCellSumMatrix o L 1 Ω (fun l ↦ 𝒜 (W l)))
                  (levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))) a +
                (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
                  (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ).submatrix
                  Subtype.val Subtype.val)⁻¹ *
              ((levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))).submatrix id
                (Subtype.val : BondOn S κ → _))ᴴ) *
            diagonal (fun r : LevelBond S L 1 Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
          2 * c * Real.exp (-(t *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (if layer 1 Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))
              (if layer 1 Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                  (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have hL0 : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  obtain ⟨N, S, W, κ₀, δ₁, hgeom', -, hSne, -, hcurv, -, -, -, hrest⟩ :=
    exists_isLevelBondRowsOn_and_mul_eq_one_curved_witness b τ htr hb hL hμν proj hproj ha
  refine ⟨N, S, W, hSne, hcurv, fun o ho ho' ↦ ?_⟩
  obtain ⟨-, T, hT, -⟩ := hrest o ho ho'
  have hscale : ∀ x : ι → ZMod (towerSize L (N + 1) 1), layerScale L 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ) x = 1 :=
    fun x ↦ by
      have hlayer : layer 1 (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
          else univ) x = 0 := by
        rw [layer, Nat.findGreatest_eq_zero_iff]
        intro j hj hj1
        obtain rfl : j = 1 := le_antisymm hj1 hj
        simp
      rw [layerScale, hlayer, pow_zero]
  -- the weights of the bonds are at least `L^{-(d+4)}`
  have hw : ∀ r : LevelBond S L 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ) × κ,
      1 ≤ ((L : ℝ) ^ 1) ^ (Fintype.card ι + 4) *
        levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 := fun r ↦ by
    rw [levelBondWeight, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ hL1 (by have := r.1.1.1.1.isLt; omega)) _
  have key := blockNorm_inv_lineCovariance_multiscaleOneFormOperator_on_add_le
    (U := fun l ↦ 𝒜 (W l)) (Q' := layerCellSumMatrix o L 1
        (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
        (fun l ↦ 𝒜 (W l)))
    (E := (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
      (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)) (C := 1) (ν := 1)
    (fun v ↦ by
      rw [one_mul, add_mulVec, dotProduct_add, map_add, submatrix_one _ Subtype.val_injective,
        one_mulVec, Matrix.re_star_dotProduct_self]
      simp only [hscale, one_pow, inv_one, one_mul]
      linarith [(posSemidef_multiscaleOneFormOperator S (fun l ↦ 𝒜 (W l))
        (layerCellSumMatrix o L 1
            (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
            (fun l ↦ 𝒜 (W l)))
        (levelLineSumMatrix S o L 1
            (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
            (fun l ↦ 𝒜 (W l))) ha).re_dotProduct_nonneg v])
    (le_add_of_nonneg_right zero_le_one) hgeom' one_pos ha isHermitian_one hT
    (c := ‖multiscaleOneFormOperator S L 1
        (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
        (fun l ↦ 𝒜 (W l))
        (layerCellSumMatrix o L 1
            (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
            (fun l ↦ 𝒜 (W l)))
        (levelLineSumMatrix S o L 1
            (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
            (fun l ↦ 𝒜 (W l))) a +
      (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val‖ *
      ‖T‖ ^ 2 * ((L : ℝ) ^ 1) ^ (Fintype.card ι + 4) + 1) (by positivity)
    (fun y ↦ by
      have h1 := norm_star_dotProduct_mulVec_le_l2_opNorm (multiscaleOneFormOperator S L 1
        (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
        (fun l ↦ 𝒜 (W l)) (layerCellSumMatrix o L 1
            (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
            (fun l ↦ 𝒜 (W l)))
        (levelLineSumMatrix S o L 1
            (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
            (fun l ↦ 𝒜 (W l))) a +
        (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val)
        (T *ᵥ y)
      have h2 := sum_norm_mulVec_sq_le T y
      have h3 : ∑ r, ‖y r‖ ^ 2 ≤ ((L : ℝ) ^ 1) ^ (Fintype.card ι + 4) *
          ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2 := by
        rw [mul_sum]
        exact sum_le_sum fun r _ ↦ by
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (sq_nonneg _) (hw r)
      have hS0 : 0 ≤ ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2 :=
        sum_nonneg fun r _ ↦ mul_nonneg (by unfold levelBondWeight; positivity) (sq_nonneg _)
      refine (RCLike.re_le_norm _).trans (h1.trans ?_)
      refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
        (sq_nonneg _))) (norm_nonneg _)).trans ?_
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hS0)
      ring)
    one_pos (le_add_of_nonneg_right zero_le_one)
  refine ⟨_, _, by positivity, lt_min (by norm_num) (div_pos (by positivity) ?_), key⟩
  exact mul_pos (mul_pos four_pos (by positivity))
    (mul_pos (pow_pos (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) one_pos) 2)
      (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) one_pos))

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_isLevelBondRowsOn_and_mul_eq_one_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isLevelBondRowsOn_and_mul_eq_one_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_on_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_on_curved_witness
