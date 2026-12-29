/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbitUniqueness

/-!
# The orbit clause from uniqueness of normalised critical chart points

`LargeField.exists_gaugeTransform_eq_of_normaliser_of_normalised` is
`LargeField.exists_gaugeTransform_eq_of_normaliser` with the uniqueness of critical chart points
assumed only for gauges satisfying the normaliser condition at the lifts of the retained sites:
the form in which a uniqueness of critical points at a common datum applies.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **Reduction of the orbit clause to the uniqueness of normalised critical chart points**:
every critical configuration of (5) in (6) at `ε₀` with the data `Φ` is `v · W x`, `x ∈ B`, with
the normaliser condition `v(ŷ) a(W x)(y) = 1` at the lifts of `𝔅_k`; two such representations, both
with the normaliser condition, of critical configurations lie over the same field. Conclusion: every
critical configuration is `u · U` with `u = 1` at the lifts of `𝔅_k`. -/
theorem exists_gaugeTransform_eq_of_normaliser_of_normalised {K k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ε₀ : ℝ}
    {Φ : MixedField ι n L N K (truncatedDomains Ω k)} {X : Type*}
    (W : X → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (a : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary (Matrix n n ℂ)) (B : Set X)
    (hrep : ∀ U' : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U' →
      ∃ v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ, ∃ x ∈ B,
        toUnitaryLevelField U' =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Matrix.specialUnitaryGroup.toUnitary ∘ v) (W x) ∧
        ∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
          Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) * a (W x) i z = 1)
    (huniq : ∀ x ∈ B, ∀ x' ∈ B, ∀ (U₁ U₂ : LevelField ι n L N K)
        (v₁ v₂ : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ),
      toUnitaryLevelField U₁ =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Matrix.specialUnitaryGroup.toUnitary ∘ v₁) (W x) →
      (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
        Matrix.specialUnitaryGroup.toUnitary (v₁ (towerLift L N K i z)) * a (W x) i z = 1) →
      toUnitaryLevelField U₂ =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Matrix.specialUnitaryGroup.toUnitary ∘ v₂) (W x') →
      (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
        Matrix.specialUnitaryGroup.toUnitary (v₂ (towerLift L N K i z)) * a (W x') i z = 1) →
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U₁ →
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U₂ → W x = W x')
    {U : LevelField ι n L N K}
    (hU : IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U) :
    ∀ U' : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U' →
      ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
          u (towerLift L N K i z) = 1) ∧
        U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  intro U' hU'
  obtain ⟨v₀, x₀, hx₀, he₀, hn₀⟩ := hrep U hU
  obtain ⟨v₁, x₁, hx₁, he₁, hn₁⟩ := hrep U' hU'
  have hW : W x₀ = W x₁ := huniq x₀ hx₀ x₁ hx₁ U U' v₀ v₁ he₀ hn₀ he₁ hn₁ hU hU'
  refine ⟨v₁ * v₀⁻¹, fun i hi z hz ↦ ?_, ?_⟩
  · have h0 := hn₀ i hi z hz
    have h1 := hn₁ i hi z hz
    rw [hW] at h0
    have h3 : v₁ (towerLift L N K i z) = v₀ (towerLift L N K i z) :=
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
        (mul_right_cancel (h1.trans h0.symm))
    simp only [Pi.mul_apply, Pi.inv_apply, h3, mul_inv_cancel]
  · have hcomp : (Matrix.specialUnitaryGroup.toUnitary ∘ (v₁ * v₀⁻¹)) =
        (Matrix.specialUnitaryGroup.toUnitary ∘ v₁) *
          (Matrix.specialUnitaryGroup.toUnitary ∘ v₀)⁻¹ := by
      funext x
      simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv]
    have key : toUnitaryLevelField U' =
        toUnitaryLevelField
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (v₁ * v₀⁻¹) U) := by
      rw [toUnitaryLevelField_gaugeTransform, he₀, he₁, hW, hcomp, gaugeTransform_mul,
        gaugeTransform_inv_gaugeTransform]
    funext l
    exact Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective (congrFun key l)

/-- **A joint witness of `exists_gaugeTransform_eq_of_normaliser_of_normalised` at depth `0`**, at
the curved `SU(2)` field of `exists_minimalOrbit_and_unique_criticalOrbit_zero_curved_witness` on
`(ℤ/4)²` (`L = N = 2`, `K = 1`, the domains the torus). Exercises: (i) premise satisfiability, with
the curvature conjunct of (iii): the critical `U` has a plaquette holonomy `≠ 1`. At depth `0` the
data fix every link, so the chart is the point `U` with normaliser `1`. -/
theorem exists_gaugeTransform_eq_of_normaliser_of_normalised_zero_witness :
    ∃ (ε₀ : ℝ) (Φ : MixedField (Fin 2) (Fin 2) 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0))
      (U : LevelField (Fin 2) (Fin 2) 2 2 1),
      IsCriticalConfiguration
        (fun (W : LevelField (Fin 2) (Fin 2) 2 2 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
        (domainWilsonAction ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))
          : Set (Fin 2 → ZMod (towerSize 2 2 1))))
        (mixedData (truncatedDomains (fun _ ↦ Finset.univ) 0))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains (fun _ ↦ Finset.univ) 0) 0
          ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))
            : Set (Fin 2 → ZMod (towerSize 2 2 1)))).preimage toUnitaryLevelField) Φ U ∧
      (∀ U' : LevelField (Fin 2) (Fin 2) 2 2 1,
        IsCriticalConfiguration
          (fun (W : LevelField (Fin 2) (Fin 2) 2 2 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
          (domainWilsonAction ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))
            : Set (Fin 2 → ZMod (towerSize 2 2 1))))
          (mixedData (truncatedDomains (fun _ ↦ Finset.univ) 0))
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2
            (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains (fun _ ↦ Finset.univ) 0) 0
            ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))
              : Set (Fin 2 → ZMod (towerSize 2 2 1)))).preimage toUnitaryLevelField) Φ U' →
        ∃ u : (Fin 2 → ZMod (towerSize 2 2 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
          (∀ i ≤ 1, ∀ z ∈ levelSites 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0) i,
            u (towerLift 2 2 1 i z) = 1) ∧
          U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
  obtain ⟨ε₁, B₃, Φ, U, -, -, -, -, -, hmin, hcrit, hV⟩ :=
    exists_minimalOrbit_and_unique_criticalOrbit_zero_curved_witness
  have hU := hcrit (B₃ * ε₁) le_rfl
  have hfix : ∀ U' : LevelField (Fin 2) (Fin 2) 2 2 1,
      mixedData (truncatedDomains (fun _ ↦ Finset.univ) 0) U' = Φ → U' = U := fun U' hU' ↦ by
    funext b
    have hb : b ∈ retainedBonds 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0) (Fin.last 1) :=
      mem_retainedBonds_truncatedDomains_zero_last_of_meets
        (Or.inl (Finset.mem_coe.2 (Finset.mem_univ _)))
    have h1 := congrFun (congrFun hU' (Fin.last 1)) ⟨b, hb⟩
    have h2 := congrFun (congrFun hmin.2.1 (Fin.last 1)) ⟨b, hb⟩
    change finestAverage 2 2 1 U' b = Φ (Fin.last 1) ⟨b, hb⟩ at h1
    change finestAverage 2 2 1 U b = Φ (Fin.last 1) ⟨b, hb⟩ at h2
    rw [finestAverage_self_apply] at h1 h2
    exact h1.trans h2.symm
  have hone : (Matrix.specialUnitaryGroup.toUnitary ∘
      (1 : (Fin 2 → ZMod (towerSize 2 2 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ)) = 1 := by
    funext x
    simp
  refine ⟨B₃ * ε₁, Φ, U, hU, exists_gaugeTransform_eq_of_normaliser_of_normalised
    (Ω := fun _ ↦ Finset.univ) (k := 0) (fun _ : Unit ↦ toUnitaryLevelField U) (fun _ _ _ ↦ 1)
    Set.univ (fun U' hU' ↦ ⟨1, (), Set.mem_univ _, ?_, fun i _ z _ ↦ by simp⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ rfl) hU, hV⟩
  rw [hfix U' hU'.2.1, hone, gaugeTransform_one]

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_eq_of_normaliser_of_normalised'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_gaugeTransform_eq_of_normaliser_of_normalised

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_eq_of_normaliser_of_normalised_zero_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_gaugeTransform_eq_of_normaliser_of_normalised_zero_witness
