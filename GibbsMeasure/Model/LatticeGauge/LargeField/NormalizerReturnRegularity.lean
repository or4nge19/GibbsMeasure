/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormaliserReturn
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion

/-!
# The enlarged regularity cap of the normalizer return

The weighted twist estimate is applied on its full staple stencil before the return
gauge is applied. Gauge invariance then preserves exactly the cap produced by that estimate.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K : ℕ}

/-- The normalizer return of a weighted regular twist lies in the enlarged class
at `α₀ + 3 α₂`, as in Bałaban, CMP 99 (1985), pp. 99–100, (1.139)–(1.144).
The twist bounds are required on the full staple stencil. This statement gives the
enlarged cap, without an improvement of that cap after minimization. -/
theorem normalizerReturn_twistField_mem_domainRegularSet
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (proj : A →L[ℂ] A)
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    {η : ℝ} (hη : 0 < η) (hL : 1 ≤ L)
    {R : Set (ι → ZMod (towerSize L N K))} (hR : R ⊆ (Ω 0 : Set _))
    {Ξ : ℕ → Set (ι → ZMod (towerSize L N K))}
    (hΞ : ∀ j ≤ K, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.Meets (Pi.single · 1) (Ω j : Set _) → ∀ ν,
      l.site ∈ Ξ j ∧ l.site + Pi.single l.dir 1 ∈ Ξ j ∧
        l.site + Pi.single ν 1 ∈ Ξ j ∧ l.site - Pi.single ν 1 ∈ Ξ j ∧
        l.site + Pi.single l.dir 1 - Pi.single ν 1 ∈ Ξ j)
    (Y : FineField ι A L N K) {α₀ α₂ : ℝ}
    (hU₀ : U₀ ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1)
      L (fun _ ↦ α₀) (fun _ ↦ α₀) Ω K R)
    (hp : ∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.site ∈ Ξ j →
      ‖((plaquetteHolonomy (Pi.single · 1) U₀ p : unitary A) : A) - 1‖ ≤
        α₀ * ((L : ℝ) ^ j)⁻¹ ^ 2)
    (hY : ∀ j ≤ K, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.site ∈ Ξ j → ‖(Y l : A)‖ ≤ α₂ * ((L : ℝ) ^ j)⁻¹)
    (hg : ∀ j ≤ K, ∀ (ν : ι) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      l.site ∈ Ξ j →
      |η| * ‖covariantGrad (Pi.single · 1) η U₀ (fun l ↦ (Y l : A)) ν l‖ ≤
        α₂ * ((L : ℝ) ^ j)⁻¹ ^ 2)
    (hc : ∀ j ≤ K, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.Meets (Pi.single · 1) (Ω j : Set _) →
      ‖proj (covariantCurlCurl (Pi.single · 1) η U₀ Y l)‖ ≤
        α₂ * ((L : ℝ) ^ j * η)⁻¹ ^ 3)
    (hα₀ : 0 ≤ α₀) (hα₀' : α₀ ≤ 1 / 2) (hα₂ : 0 < α₂)
    (h₁ : 4 * α₀ + 12 * α₂ ≤ 1)
    (h₂ : ‖proj‖ * Fintype.card ι * (29 * α₂ ^ 2 + 54 * α₂ + 16 * α₀) ≤ 1) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (normalizerReturnGauge F U₀ Ω (twistField U₀ Y)) (twistField U₀ Y) ∈
      domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L
        (fun _ ↦ α₀ + 3 * α₂) (fun _ ↦ α₀ + 3 * α₂) Ω K R := by
  apply (gaugeTransform_mem_domainRegularSet_iff
    (e := fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
    (fun u U l ↦ norm_current_gaugeTransform proj 1 hproj u U l) _ _).2
  exact twistField_mem_domainRegularSet (Pi.single · 1) proj hη hL hR hΞ hU₀ hp
    hY hg hc hα₀ hα₀' hα₂ h₁ h₂

end LatticeGauge

/-- info:
'LatticeGauge.normalizerReturn_twistField_mem_domainRegularSet' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalizerReturn_twistField_mem_domainRegularSet
