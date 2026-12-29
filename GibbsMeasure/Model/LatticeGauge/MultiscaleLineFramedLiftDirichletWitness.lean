/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineFramedLiftDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectSupWitness

/-!
# A curved witness of the right inverse of the rows of a domain

The hypotheses of `exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_of_plaquette` hold
together on a domain `S ≠ univ` at the curved datum of `exists_curved_domain_datum` (`2 × 2`
matrices with the adjoint representation, depth one, `ε` small), for the covariant line sums of `S`.

* `exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_curved_witness`.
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
/-- **A curved joint witness of the right inverse of the rows of a domain**: at the curved datum of
`exists_curved_domain_datum` (a domain `S ≠ univ` with `Ω₁ ⊆ S`, a background of `2 × 2` matrices
curved at every plaquette of the `(μ₀, ν₀)` planes) with `ε` small, the adjoint colour field has
its plaquettes within `κ₀ ℓ⁻²` of `1`, `δ₁ < 1`, and the hypotheses of
`exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_of_plaquette` hold together for the
covariant line sums of `S` as the rows (`W = 1`, `δ₂ = 0`), for every ordering and averaging.

Exercises: (i) premise satisfiability, jointly, including the regime `δ₁ < 1` (met by the smallness
of `ε`); (iii) `S ≠ univ`, `Ω₁ ⊆ S`, the curvature at every plaquette of the `(μ₀, ν₀)` planes and
`κ₀ > 0` are stated in the same example. Not (ii): the rows are the model rows themselves. -/
theorem exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε κ₀ δ₁ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      IsMultiscaleGeometry L 1 Ω ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧ 0 < ε ∧ 0 < κ₀ ∧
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
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      ∃ T : Matrix (BondOn S κ) (LevelBond S L 1 Ω × κ) ℂ,
        (levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : BondOn S κ → _) * T = 1 ∧
        ∀ y : LevelBond S L 1 Ω × κ → ℂ,
          RCLike.re (star (T *ᵥ y) ⬝ᵥ
              (multiscaleOneFormOperator S L 1 Ω (fun l ↦ 𝒜 (W l)) Q'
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
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, -, hgeom, -, hΩS, hSne, -, hU, hcurv, -, -⟩ :=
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
  have hUA : ∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L 1
          (fun j ↦ if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ)
          p.site ^ 2 := fun p ↦ by
    have h := map_plaquetteHolonomy (e := (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)))
      (selfAdjoint.adjointColour b τᵣ hτ hb) W p
    rw [show (fun l ↦ 𝒜 (W l)) = (selfAdjoint.adjointColour b τᵣ hτ hb) ∘ W from rfl, ← h]
    refine (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb _).trans ?_
    rw [← hCρdef, hκ₀, mul_div_assoc]
    exact mul_le_mul (by linarith) (hU p) (norm_nonneg _) hCρ1.le
  have hn := (le_towerSize_of_twelve_mul_add_le (L := L) (N := N + 1) (Fintype.card ι)
    (le_refl 1) hνN).2.2.2
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hr₂ : (0 : ℝ) ≤ 4 * Fintype.card ι * L := by positivity
  have hr₃ : (0 : ℝ) ≤ 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L := by positivity
  have hr₁ : (0 : ℝ) ≤ 2 * Fintype.card ι * ((L : ℝ) + 2) := by positivity
  exact ⟨N, S, W, ε, κ₀, _, hgeom, hΩS, hSne, hε, hκ₀0, hcurv, hUA, rfl, hδ,
    fun o ho ho' Q' ↦ exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_of_plaquette
      (o := o) ho ho' hgeom hΩS
      (fun q ↦ ((⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2.1, Or.inl (mem_univ _)⟩ :
        LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 _), q.2))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (ϱ := 2 * Fintype.card ι * ((L : ℝ) + 2) + 3 + 4 * Fintype.card ι * L +
        2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
      (by linarith) (by linarith) (by linarith)
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) (fun l ↦ 𝒜 (W l)) hκ₀0.le hUA hn Q'
      (levelLineSumMatrix S o L 1 _ (fun l ↦ 𝒜 (W l))) ha 1 (by simp) (fun y ↦ by simp)
      (δ₂ := 0) rfl le_rfl (by rw [add_zero]; exact hδ) (fun g z ↦ by simp)⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_curved_witness
