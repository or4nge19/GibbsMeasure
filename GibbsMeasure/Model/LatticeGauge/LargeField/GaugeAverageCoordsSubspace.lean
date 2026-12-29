/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.InvariantColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisExists
public import GibbsMeasure.Model.LatticeGauge.LargeField.ColourInclusion

/-!
# The two forms of the gauge averages on a colour subspace

* `towerGaugeAverage_coords_eq_cellKernelMatrix`: the averages `towerGaugeAverage` in the trace
  coordinates of an invariant subspace are the averages of the transports in its colour.

The identity was found and first proved in an independent review of the operators on a colour
subspace.
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {𝔤 : Submodule ℝ A}
  [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) {τ : A →L[ℝ] ℝ}
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b hτ hb

/-- **The trace coordinates of the gauge averages are the averages of the transports in the colour
of `𝔤`**: for every background `W` the matrix with the entry
`L^{d j} τ(b_i · Q'_j(W)(δ_x b_{i'})(y))` at the corner `y` of a cell of layer `j`, and `0`
elsewhere, is `cellKernelMatrix` of `gaugeAverageKernel` at the colour of `𝔤`. -/
theorem towerGaugeAverage_coords_eq_cellKernelMatrix [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τ ((x : A) * x))
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    (Matrix.of fun (r p : (ι → ZMod (towerSize L N K)) × κ) ↦
      if layerCorner L k Ω r.1 = r.1 then
        (L : ℂ) ^ (Fintype.card ι * layer k Ω r.1) *
          ((τ ((b r.2 : A) * (towerGaugeAverage F W (K - layer k Ω r.1)
            (Pi.single p.1 (Submodule.inclusion h𝔤 (b p.2)))
            (towerIndex L N K (K - layer k Ω r.1) r.1) : A)) : ℝ) : ℂ) else 0) =
      cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω W c z ρ𝔤) := by
  obtain ⟨η, _, _, B, hB⟩ := selfAdjoint.exists_basis_of_trace_mul_self_pos hτ hτ0
  obtain ⟨B', e, hB', he⟩ := Submodule.exists_basis_extension_of_trace_mul
    (b := b) (B := B) (τ := τ) h𝔤 hb hB
  let B₁ : Module.Basis η ℝ (selfAdjoint A) := B'
  have hbe (i : κ) : B₁ (e i) = Submodule.inclusion h𝔤 (b i) := Subtype.ext (he i)
  have hJ (u : unitary A) (v : EuclideanSpace ℂ κ) :=
    adjointColour_piLpExtendByZero b B₁ e he hτ hb hB' u
      (Submodule.IsUnitaryConjInvariant.le_comap u) v
  ext r p
  by_cases hr : layerCorner L k Ω r.1 = r.1
  · have h := cellKernelMatrix_gaugeAverageKernel_apply_corner B₁ hτ hB' hF hgeom hkK W
      (r.1, e r.2) (p.1, e p.2) hr
    simp only [hbe] at h
    rw [of_apply, ite_eq_left hr]
    refine Eq.trans h.symm ?_
    simp only [cellKernelMatrix, of_apply]
    split_ifs with hc
    · have h2 := contourFrame_apply_of_intertwines
        (LinearIsometry.piLpExtendByZero 2 ℂ ℂ e).toLinearMap (ρ := ρ𝔤)
        (σ := selfAdjoint.adjointColour B₁ τ hτ hB') hJ F W (layer k Ω r.1) p.1
        (EuclideanSpace.single p.2 1)
      have h3 : (LinearIsometry.piLpExtendByZero 2 ℂ ℂ e).toLinearMap
          (EuclideanSpace.single p.2 (1 : ℂ)) = EuclideanSpace.single (e p.2) 1 :=
        LinearIsometry.piLpExtendByZero_apply_single e p.2 1
      rw [h3] at h2
      refine (congrArg (fun v : EuclideanSpace ℂ η ↦ v (e r.2)) h2).trans ?_
      change (LinearIsometry.piLpExtendByZero 2 ℂ ℂ e _) (e r.2) = _
      rw [LinearIsometry.piLpExtendByZero_apply_ofLp, e.injective.extend_apply]
      rfl
    · rfl
  · rw [of_apply, ite_eq_right hr]
    symm
    by_contra hne
    have h := cellKernelMatrix_apply_ne_zero hne
    have h2 := layerCorner_layerCorner (Nat.pos_of_ne_zero (NeZero.ne L)) hgeom.nested hgeom.block
      p.1
    rw [h] at h2
    exact hr h2

end LatticeGauge.Multiscale
