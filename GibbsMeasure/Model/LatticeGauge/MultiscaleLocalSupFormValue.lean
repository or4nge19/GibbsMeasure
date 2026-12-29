/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocalSupForm

/-!
# Matrices in the sup form on weighted sup norms

A matrix `E` on the links of the torus in the sup form
`‖(E v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖` sends link fields of size
`A ℓ^q e^{-λ D(·, c₀)}` to link fields of size `L^{|q|} e^{λ R L} e A ℓ^{q-2} e^{-λ D(·, c₀)}`.

* `Multiscale.layerScale_zpow_le_of_layer_le_add_one`: scales of layers at most one apart.
* `Multiscale.norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] {n : ℕ} [NeZero n]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [LinearOrder ι] [NeZero n] in
theorem layerScale_zpow_le_of_layer_le_add_one (hL : 1 ≤ L) {x y : ι → ZMod n}
    (h₁ : layer k Ω x ≤ layer k Ω y + 1) (h₂ : layer k Ω y ≤ layer k Ω x + 1) (q : ℤ) :
    layerScale L k Ω y ^ q ≤ (L : ℝ) ^ q.natAbs * layerScale L k Ω x ^ q := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hx := layerScale_pos (k := k) (Ω := Ω) hL x
  have hy := layerScale_pos (k := k) (Ω := Ω) hL y
  have hyx : layerScale L k Ω y ≤ L * layerScale L k Ω x := by
    simp only [layerScale]
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL1 h₂
  have hxy : layerScale L k Ω x ≤ L * layerScale L k Ω y := by
    simp only [layerScale]
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL1 h₁
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · rw [Int.natAbs_natCast, _root_.zpow_natCast, _root_.zpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ hy.le hyx m
  · rw [Int.natAbs_neg, Int.natAbs_natCast, _root_.zpow_neg, _root_.zpow_neg,
      _root_.zpow_natCast, _root_.zpow_natCast]
    have h3 : layerScale L k Ω x ^ m ≤ layerScale L k Ω y ^ m * (L : ℝ) ^ m := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ hx.le hxy m).trans_eq (by ring)
    rw [show (L : ℝ) ^ m * (layerScale L k Ω x ^ m)⁻¹ = (L : ℝ) ^ m / layerScale L k Ω x ^ m by
        ring, le_div_iff₀ (pow_pos hx m), inv_mul_le_iff₀ (pow_pos hy m)]
    exact h3

/-- **A matrix in the sup form on weighted sup norms**: on nested domains separated by
`ϱ ≥ 2 R L`, if `‖(E v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖` and
`‖v(y)‖ ≤ A ℓ(y)^q e^{-λ D(y, c₀)}` at every link, then
`‖(E v)(x)‖ ≤ L^{|q|} e^{λ R L} e A ℓ(x)^{q-2} e^{-λ D(x, c₀)}`. -/
theorem norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup
    {ϱ R e : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (he : 0 ≤ e)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖)
    (q : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ι → ZMod n) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    {A : ℝ} (hA : 0 ≤ A)
    (hv : ∀ y : (ι → ZMod n) × ι, ‖euclideanField v y‖ ≤
      A * layerScale L k Ω y.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y.1 c₀)))
    (x : (ι → ZMod n) × ι) :
    ‖euclideanField (E *ᵥ v) x‖ ≤ (L : ℝ) ^ q.natAbs * Real.exp (lam * (R * L)) * e * A *
      layerScale L k Ω x.1 ^ (q - 2) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x.1 c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hx := layerScale_pos (k := k) (Ω := Ω) hL1 x.1
  have hK : 0 ≤ (L : ℝ) ^ q.natAbs * Real.exp (lam * (R * L)) * A *
      layerScale L k Ω x.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x.1 c₀)) := by
    have := (zpow_pos hx q).le
    positivity
  have hy : ∀ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1},
      ‖euclideanField v y.1‖ ≤ (L : ℝ) ^ q.natAbs * Real.exp (lam * (R * L)) * A *
        layerScale L k Ω x.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x.1 c₀)) := by
    rintro ⟨⟨y, μ⟩, hyx⟩
    have ht : torusDist x.1 y ≤ R * (L : ℝ) ^ layer k Ω x.1 := by
      rw [torusDist_eq_dist, SimpleGraph.dist_comm]
      exact hyx
    obtain ⟨h₁, h₂, hd⟩ := local_layers_radius hL1 hgeom.nested hsep hR hϱ ht
    have hs := layerScale_zpow_le_of_layer_le_add_one hL1 (by omega) h₂ q
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x.1 y c₀
    have he2 : Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) ≤
        Real.exp (lam * (R * L)) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x.1 c₀)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left hd hlam, mul_le_mul_of_nonneg_left htri hlam]
    calc ‖euclideanField v (y, μ)‖ ≤
          A * layerScale L k Ω y ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) :=
          hv (y, μ)
      _ ≤ A * ((L : ℝ) ^ q.natAbs * layerScale L k Ω x.1 ^ q) *
          (Real.exp (lam * (R * L)) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x.1 c₀))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs hA) he2 (Real.exp_pos _).le
            (mul_nonneg hA (by positivity))
      _ = _ := by ring
  have hsup := Real.iSup_le hy hK
  have hsub : layerScale L k Ω x.1 ^ (q - 2) =
      layerScale L k Ω x.1 ^ q / layerScale L k Ω x.1 ^ 2 := by
    rw [zpow_sub₀ hx.ne', zpow_two, sq]
  calc ‖euclideanField (E *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖ := hE v x
    _ ≤ e / layerScale L k Ω x.1 ^ 2 * ((L : ℝ) ^ q.natAbs * Real.exp (lam * (R * L)) * A *
        layerScale L k Ω x.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x.1 c₀))) :=
        mul_le_mul_of_nonneg_left hsup (div_nonneg he (by positivity))
    _ = _ := by
        rw [hsub]
        ring

end LatticeGauge.Multiscale

/-- info: 'LatticeGauge.Multiscale.layerScale_zpow_le_of_layer_le_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerScale_zpow_le_of_layer_le_add_one

/-- info: 'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup
