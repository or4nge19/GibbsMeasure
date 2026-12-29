/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDirichletUniform
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectSupWitness

/-!
# A curved joint witness of the uniform inverse line covariance of a domain

* `exists_lineCovariance_on_gaugeAverage_hypotheses_curved_witness`: the hypotheses of
  `exists_blockNorm_inv_lineCovariance_on_gaugeAverage_le` hold together at every choice of its
  constants, on a proper domain, at a curved background and a nonzero multiplier.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ)
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

omit [Fintype κ] in
include hb in
/-- **A curved joint witness of the uniform inverse line covariance of a domain**: for all
`ϱ₀`, `α, B_* > 0` and `ν_*`, every hypothesis of
`exists_blockNorm_inv_lineCovariance_on_gaugeAverage_le` holds at `ϱ = ϱ₀`, `k = K = 1`,
`B_φ = B_*` on a torus with base `N + 1 ≥ ν_*`. Exercises: (i) jointly; (iii) in the same
statement `S ≠ univ`, `Ω₁ ≠ ∅`, `W` curved on the `(μ₀, ν₀)` planes, `φ` nowhere zero. -/
theorem exists_lineCovariance_on_gaugeAverage_hypotheses_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (ϱ₀ : ℝ) {α Bs : ℝ} (hα : 0 < α) (hBs : 0 < Bs)
    (νs : ℕ) :
    ∃ (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (o : List ι),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      ∃ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ,
      IsMultiscaleGeometry L 1 Ω ∧ νs ≤ N + 1 ∧
      (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y : ℝ)) ∧
      o.Nodup ∧ (∀ μ, μ ∈ o) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω p.site ^ 2) ∧
      Ω 1 ⊆ S ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y : ℝ)) ∧
      (∀ c i, ‖φm c i‖ ≤ Bs * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) ∧ (∀ c i, star (φm c i) = φm c i) ∧
      S ≠ univ ∧ (Ω 1).Nonempty ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ ∀ c i, φm c i ≠ 0 := by
  obtain ⟨N, S, W, ε, εJ, hνN, -, hεα, -, hgeom, hΩne, hΩS, hSne, hSsep, hU, hcurv, -, -⟩ :=
    exists_curved_domain_datum b τ hb (L := L) hμν (ContinuousLinearMap.id ℂ _)
      (fun _ _ _ ↦ rfl) ϱ₀ hα νs
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  refine ⟨N, S, W, (univ : Finset ι).toList, fun c _ ↦ ((Bs * (((L : ℝ) ^ Fintype.card ι) ^
      (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ), hgeom, hνN,
    fun j h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1), nodup_toList _,
    fun μ ↦ mem_toList.2 (mem_univ μ),
    fun p ↦ (hU p).trans (div_le_div_of_nonneg_right hεα (sq_nonneg _)), hΩS, hSsep,
    fun c i ↦ (Complex.norm_of_nonneg (by positivity)).le,
    fun c i ↦ by rw [Complex.star_def, Complex.conj_ofReal], hSne, hΩne, hcurv,
    fun c i ↦ Complex.ofReal_ne_zero.2 (by positivity)⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_lineCovariance_on_gaugeAverage_hypotheses_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_lineCovariance_on_gaugeAverage_hypotheses_curved_witness
