/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionEntry
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLayeredWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary

/-!
# A curved witness for the local-part premises at the Hessian beyond the curl

`exists_curved_hessianCurlDefect_localPart`: at the colour algebra `A = ℂ` (the trace `τ = id`,
the basis `{1}` of `selfAdjoint ℂ`, orthonormal for the real part of `τ`), on every torus
`(ℤ/n)^ι`, `n ≥ 2`, with two directions `μ₀ < ν₀`, every multiscale geometry separated by
`ϱ ≥ 4 L` and every `κ₀ > 0`, a CURVED field `W` (a unitary `u ≠ 1` on the link `⟨0, μ₀⟩`, `1`
elsewhere, so the plaquette at the origin in the plane `(μ₀, ν₀)` is `u ≠ 1`) meets the plaquette
hypothesis `‖W(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` of `norm_hessianCurlDefect_apply_le_of_plaquette`, and at it
the two premises on the local part of `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local`
hold for `Δ'` (`sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_of_plaquette`,
`layerDist_layerCorner_le_of_hessianCurlDefect_apply_ne_zero`, i.e. the sup form of `Δ'`
fed to `sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup` and
`layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup`).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- **The local-part premises at `Δ'` hold at a curved field** (Exercises: (i) PREMISE
SATISFIABILITY of the plaquette hypothesis of `norm_hessianCurlDefect_apply_le_of_plaquette` at
every `κ₀ > 0`, jointly with the data `b`, `τ` of `hessianCurlDefect` and the two conclusions that
discharge the premises of the reductions
`sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup` and
`layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup` at `E = Δ'`; (iii)
NON-DEGENERACY: the field is curved, its plaquette at the origin in the plane `(μ₀, ν₀)` is not
`1`, stated in the same theorem). At `A = ℂ`, `τ = id`, `b = {1}`; `W` is `u` on `⟨0, μ₀⟩` and `1`
elsewhere, `‖u - 1‖ = min (κ₀ / (8 (L^k)²)) 1` (`exists_unitary_complex_norm_sub_one_eq`), its
plaquettes within `4 ‖u - 1‖` of `1` (`norm_plaquetteHolonomy_ite_sub_one_le`), and `ℓ ≤ L^k`.
REGIME-DEPENDENT: `ϱ ≥ 4 L` (a premise: the separation of the class) and the size `κ₀` of the
plaquettes (any `κ₀ > 0`). Not shown: a non-commutative algebra (at `A = ℂ` the colour field
`Ad W` is `1`); that `Δ' ≠ 0` at this field; a geometry (taken as a premise). -/
theorem exists_curved_hessianCurlDefect_localPart {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {n : ℕ} [NeZero n] (hn : 2 ≤ n) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ (b : Module.Basis (Fin 1) ℝ (selfAdjoint ℂ)) (τ : ℂ →ₚ[ℂ] ℂ)
      (htr : ∀ x y, τ (x * y) = τ (y * x))
      (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : ℂ →L[ℂ] ℂ)) ((b c : ℂ) * b c') =
          if c = c' then 1 else 0)
      (W : LatticeLink (ι → ZMod n) ι → unitary ℂ),
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary ℂ) : ℂ) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) W ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      (∀ r : ((ι → ZMod n) × ι) × Fin 1,
        ∑ r', ‖hessianCurlDefect b τ htr hb W r r'‖ * layerScale L k Ω r'.1.1 ^ 2 ≤
          √(Fintype.card (Fin 1)) * (L : ℝ) ^ 2 *
            (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₀ *
              (Fintype.card (Fin 1) * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
                2 ^ Fintype.card ι))))) ∧
      ∀ r r' : ((ι → ZMod n) × ι) × Fin 1, hessianCurlDefect b τ htr hb W r r' ≠ 0 →
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω (layerCorner L k Ω r.1.1) (layerCorner L k Ω r'.1.1) ≤
            2 * L + 2 * Fintype.card ι := by
  classical
  have hL : 1 ≤ L := hgeom.one_le
  let b : Module.Basis (Fin 1) ℝ (selfAdjoint ℂ) :=
    (Module.Basis.singleton (Fin 1) ℝ).map Complex.selfAdjointEquiv.symm
  have hb1 (c : Fin 1) : ((b c : selfAdjoint ℂ) : ℂ) = 1 := by
    simp [b, Module.Basis.map_apply, Module.Basis.singleton_apply]
  let τ : ℂ →ₚ[ℂ] ℂ := PositiveLinearMap.id ℂ ℂ
  have htr : ∀ x y, τ (x * y) = τ (y * x) := fun x y ↦ mul_comm x y
  have hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : ℂ →L[ℂ] ℂ)) ((b c : ℂ) * b c') =
        if c = c' then 1 else 0 := by
    intro c c'
    obtain rfl := Subsingleton.elim c c'
    rw [hb1, mul_one]
    simp [τ]
  have hLk : (0 : ℝ) < ((L : ℝ) ^ k) ^ 2 := by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  obtain ⟨u, hu⟩ := exists_unitary_complex_norm_sub_one_eq
    (a := min (κ₀ / (8 * ((L : ℝ) ^ k) ^ 2)) 1) (le_min (by positivity) zero_le_one)
    ((min_le_right _ _).trans one_le_two)
  have ha : 0 < min (κ₀ / (8 * ((L : ℝ) ^ k) ^ 2)) 1 := lt_min (by positivity) one_pos
  have : Fact (1 < n) := ⟨hn⟩
  have he : (Pi.single ν₀ (1 : ZMod n) : ι → ZMod n) ≠ 0 := fun h ↦ by
    have h' := congrFun h ν₀
    rw [Pi.single_eq_same, Pi.zero_apply] at h'
    exact one_ne_zero h'
  let W : LatticeLink (ι → ZMod n) ι → unitary ℂ := fun l ↦ if l = ⟨0, μ₀⟩ then u else 1
  have hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary ℂ) : ℂ) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2 := by
    intro p
    have h := norm_plaquetteHolonomy_ite_sub_one_le (MonoidHom.id (unitary ℂ))
      (Pi.single · (1 : ZMod n)) (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) u p
    have hℓ : layerScale L k Ω p.site ^ 2 ≤ ((L : ℝ) ^ k) ^ 2 := by
      have h0 : 0 ≤ layerScale L k Ω p.site := (layerScale_pos (by omega) p.site).le
      refine pow_le_pow_left₀ h0 ?_ 2
      exact pow_le_pow_right₀ (by exact_mod_cast hL) (layer_le k Ω p.site)
    have hm : min (κ₀ / (8 * ((L : ℝ) ^ k) ^ 2)) 1 ≤ κ₀ / (8 * ((L : ℝ) ^ k) ^ 2) :=
      min_le_left _ _
    calc ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary ℂ) : ℂ) - 1‖
        ≤ 4 * ‖(u : ℂ) - 1‖ := h
      _ ≤ 4 * (κ₀ / (8 * ((L : ℝ) ^ k) ^ 2)) := by rw [hu]; linarith
      _ ≤ κ₀ / ((L : ℝ) ^ k) ^ 2 := by
          have e : 4 * (κ₀ / (8 * ((L : ℝ) ^ k) ^ 2)) = κ₀ / ((L : ℝ) ^ k) ^ 2 / 2 := by ring
          rw [e]
          exact half_le_self (div_nonneg hκ₀.le hLk.le)
      _ ≤ κ₀ / layerScale L k Ω p.site ^ 2 :=
          div_le_div_of_nonneg_left hκ₀.le (pow_pos (layerScale_pos (by omega) p.site) 2) hℓ
  have hcurv : plaquetteHolonomy (Pi.single · 1) W ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 := by
    rw [plaquetteHolonomy_ite_eq _ hμν he 0 u]
    intro h1
    rw [h1, OneMemClass.coe_one, sub_self, norm_zero] at hu
    exact ha.ne hu
  exact ⟨b, τ, htr, hb, W, hW, hcurv,
    fun r ↦ sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_of_plaquette L k Ω b τ htr hb
      W hκ₀.le hL hgeom.nested hsep hϱ hW r,
    fun r r' h ↦ layerDist_layerCorner_le_of_hessianCurlDefect_apply_ne_zero L k Ω b τ htr hb W
      hgeom hκ₀.le hsep hϱ hW r r' h⟩

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_curved_hessianCurlDefect_localPart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_curved_hessianCurlDefect_localPart
