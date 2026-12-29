/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant
public import GibbsMeasure.Model.ChamberDirac.Cluster
public import GibbsMeasure.Model.ChamberDirac.Gauge

/-!
# Photon differences and pure gauge fields in cubical calculus

The photon difference is the covariant cubical gradient for the circle action on complex
coefficients. The multiplicative gauge link is its Maurer--Cartan form; its connection is
the ordinary differential conjugated by the gauge function.
-/

@[expose] public section

open CubicalCell CubicalCochain

namespace AffineSignedPerm

variable {n : ℕ} {X s : Type*} [AddCommGroup X]

/-- Each spin component of the photon difference is the covariant cubical gradient. -/
theorem photonDiff_eq_covariantCoboundary (p : (Fin (n + 1) → ℤ) →+ X)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ξ : X × s → ℂ)
    (l : X × Fin (n + 1)) (a : s) :
    photonDiff p u ξ l a = covariantCoboundary (fun j ↦ p (Pi.single j 1)) u 0
      (fun c ↦ ξ (c.site, a)) (linkEquiv l) := rfl

/-- The multiplicative gauge link minus one is the normalized additive differential. -/
theorem gaugeLinkField_sub_one_eq_coboundary (p : (Fin (n + 1) → ℤ) →+ X)
    (g : X → Circle) (x : X) (j : Fin (n + 1)) :
    (gaugeLinkField p g (linkEquiv (x, j)) : ℂ) - 1 = (g x : ℂ)⁻¹ *
      coboundary (fun i ↦ p (Pi.single i 1)) 0 (fun c ↦ (g c.site : ℂ))
        (linkEquiv (x, j)) := by
  rw [gaugeLinkField_linkEquiv, coboundary_zero_apply]
  simp [mul_sub]

/-- A pure gauge covariant gradient is conjugate to the ordinary cubical gradient. -/
theorem covariantCoboundary_gaugeLinkField_zero (p : (Fin (n + 1) → ℤ) →+ X)
    (g : X → Circle) (u : CubicalCell X (Fin (n + 1)) 0 → ℂ) (x : X)
    (j : Fin (n + 1)) :
    covariantCoboundary (fun i ↦ p (Pi.single i 1)) (gaugeLinkField p g) 0 u
      (linkEquiv (x, j)) =
      (g x)⁻¹ • coboundary (fun i ↦ p (Pi.single i 1)) 0
        (fun c ↦ g c.site • u c) (linkEquiv (x, j)) := by
  rw [covariantCoboundary_zero_apply, coboundary_zero_apply, gaugeLinkField_linkEquiv]
  simp [smul_sub, mul_smul]

end AffineSignedPerm
