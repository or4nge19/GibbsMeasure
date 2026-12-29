/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionSubstitutionLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity

/-!
# The Hölder quotients of the constant mode vanish

QED3_supplement.tex 4c4750b, Proposition 6.3, proof, Step 2 (l.5010): the transports carry the
constant mode `f` of the constant antiperiodic field onto itself, `U_{Ω_k}(x, x') f(x') = f(x)`
for every pair, so the Hölder quotients of `f` vanish, `δ_{α,Ω_k} f = 0 = δ_{α,-Ω_k} f̄`. On the
torus `(ℤ/T)³`, for a direction-constant link field `β` with `e^{i q β_μ T} = -1` in every
direction and the seam of an antiperiodic character `α_χ` (`e^{i q α_χ} = -1`), this file owns:

* `AbelianGauge.Extraction.exp_sum_val_latticeProj`: the phase `e^{-i q ∑ β_μ (y_μ - c)}` at the
  residues `y` of a lift `z` is the phase at `z` times the antiperiodic sign of `z`;
* `AbelianGauge.Extraction.pairTransport_dirConst_add_seam_mul_exp`: the transport of a pair
  `(x, y)` without a tie (`2 |x_μ - y_μ| < T`) carries the phase at `y` to the phase at `x`;
* `AbelianGauge.chamberPairQuotient_mulVec_constMode_eq_zero`: at sup distance `s_c` with
  `2 s_c < T`, the Hölder quotients of the fine constant mode `e^{-i q ∑ β_μ (x_μ - c)} v` vanish at
  every pair leg.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3, proof, Step 2 (l.4997–5013).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Extraction

open OddCover CubicalCochain ZMod

/-- **The phase of the residues of a lift** (the fine constant mode read on a lift): for a
direction-constant `β` with `e^{i q β_μ T} = -1` in every direction, a real `c` and every
`z : ℤ³`, `e^{-i q ∑ β_μ ((z_μ mod T) - c)} = e^{-i q ∑ β_μ (z_μ - c)} sgn(z)`, `sgn` the
antiperiodic sign `latticeFermionSign T`. -/
theorem exp_sum_val_latticeProj {T : ℕ} [NeZero T] {q : ℝ} (β : Fin 3 → ℝ)
    (hβ : ∀ μ, Complex.exp (Complex.I * q * β μ * T) = -1) (c₀ : ℝ) (z : Fin 3 → ℤ) :
    Complex.exp (-(Complex.I *
        ((q * ∑ μ, β μ * (((latticeProj T z μ).val : ℝ) - c₀) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((q * ∑ μ, β μ * ((z μ : ℝ) - c₀) : ℝ) : ℂ))) *
        latticeFermionSign T z := by
  have hval : ∀ μ, ((latticeProj T z μ).val : ℝ) =
      (z μ : ℝ) - T * ((z μ / (T : ℤ) : ℤ) : ℝ) := by
    intro μ
    have h1 : ((latticeProj T z μ).val : ℤ) = z μ - T * (z μ / (T : ℤ)) := by
      rw [show latticeProj T z μ = ((z μ : ℤ) : ZMod T) from rfl, ZMod.val_intCast,
        Int.emod_def]
    have h2 := congrArg (fun n : ℤ ↦ (n : ℝ)) h1
    push_cast at h2
    exact h2
  rw [Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Complex.exp_sum,
    Complex.exp_sum, latticeFermionSign, Int.negOnePow_sum, Units.coe_prod, Int.cast_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [← exp_mul_intCast_of_exp_eq_neg_one (hβ μ), ← Complex.exp_add, hval μ]
  congr 1
  push_cast
  ring

/-- **The transport of the constant antiperiodic field carries the constant mode onto itself**
(QED3_supplement.tex 4c4750b l.5010, `U_{Ω_k}(x, x') f(x') = f(x)`): for a direction-constant
link field `β` with `e^{i q β_μ T} = -1`, the seam of a character `α_χ` with `e^{i q α_χ} = -1`,
a real `c` and a pair `(x, y)` of the torus `(ℤ/T)³` with `2 |x_μ - y_μ| < T` in the periodic
offset, `U_{β + A_χ}(x, y) e^{-i q ∑ β_μ (y_μ - c)} = e^{-i q ∑ β_μ (x_μ - c)}`. On the cover the
transport of `β` is `e^{i q ∑ β_μ d_μ}` along the offset `d` (`contourSumₗ_const`), the seam's is
the product of the antiperiodic signs (`pairTransport_seam_latticeProj`), and the residues carry
the sign (`exp_sum_val_latticeProj`). -/
theorem pairTransport_dirConst_add_seam_mul_exp {T : ℕ} [NeZero T] {q : ℝ} (β : Fin 3 → ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hβ : ∀ μ, Complex.exp (Complex.I * q * β μ * T) = -1) (c₀ : ℝ) {x y : Fin 3 → ZMod T}
    (hxy : ∀ μ, 2 * (x μ - y μ).valMinAbs.natAbs < T) :
    pairTransport q ((fun l ↦ ((β l.dir : ℝ) : ℂ)) + chamberSeamField T αχ) x y *
        Complex.exp (-(Complex.I * ((q * ∑ μ, β μ * (((y μ).val : ℝ) - c₀) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((q * ∑ μ, β μ * (((x μ).val : ℝ) - c₀) : ℝ) : ℂ))) := by
  have h : ∀ μ, 2 * (y μ - x μ).valMinAbs.natAbs < T := fun μ ↦ by
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
    exact hxy μ
  obtain ⟨z, rfl⟩ : ∃ z, latticeProj T z = x := ⟨torusLift x, torusCast_torusLift T x⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d : Fin 3 → ℤ, (∀ μ, 2 * |d μ| < T) ∧
      latticeProj T (z + d) = y := by
    refine ⟨torusOffset (latticeProj T z) y, fun μ ↦ ?_, ?_⟩
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast h μ
    · funext μ
      simp [latticeProj, torusOffset, ZMod.coe_valMinAbs]
  have hd' : ∀ μ, 2 * |(z + d) μ - z μ| < T := fun μ ↦ by
    simpa only [Pi.add_apply, add_sub_cancel_left] using hd μ
  have hC : pairTransport q (fun l ↦ ((β l.dir : ℝ) : ℂ)) (latticeProj T z)
      (latticeProj T (z + d)) =
        Complex.exp (Complex.I * ((q * ∑ ν, β ν * (d ν : ℝ) : ℝ) : ℂ)) := by
    rw [pairTransport_latticeProj q _ hd', LinearMap.complexExtend_apply, add_sub_cancel_left]
    simp only [linkLatticeProj, Complex.ofReal_re, Complex.ofReal_im]
    rw [show (fun _ : LatticeLink (Fin 3 → ℤ) (Fin 3) ↦ (0 : ℝ)) = 0 from rfl, map_zero,
      contourSumₗ_const]
    congr 1
    push_cast
    ring
  have hS := pairTransport_seam_latticeProj (K := T) (q := q) hχ hd'
  have hE : Complex.exp (Complex.I * ((q * ∑ ν, β ν * (d ν : ℝ) : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((q * ∑ μ, β μ * ((((z + d) μ : ℤ) : ℝ) - c₀) : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * ((q * ∑ μ, β μ * (((z μ : ℤ) : ℝ) - c₀) : ℝ) : ℂ))) := by
    have hsum : ∑ μ, β μ * ((((z + d) μ : ℤ) : ℝ) - c₀) =
        ∑ μ, β μ * (((z μ : ℤ) : ℝ) - c₀) + ∑ ν, β ν * (d ν : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [Pi.add_apply, Int.cast_add]
      ring
    rw [← Complex.exp_add, hsum]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_add]
    ring
  have key : ∀ (a b c s' s : ℂ), a * b = c → s' * s' = 1 → a * (s' * s) * (b * s') = c * s :=
    fun a b c s' s h1 h2 ↦ by linear_combination (s' * s' * s) * h1 + c * s * h2
  rw [pairTransport_add, hC]
  rw [show chamberSeamField T αχ = fun l ↦
      ((seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) from rfl, hS,
    exp_sum_val_latticeProj β hβ c₀ (z + d), exp_sum_val_latticeProj β hβ c₀ z]
  exact key _ _ _ _ _ hE (latticeFermionSign_mul_self T (z + d))

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction

/-- **The Hölder quotients of the constant mode vanish** (QED3_supplement.tex 4c4750b l.5010,
`δ_{α,Ω_k} f = 0`, and its barred twin `δ_{α,-Ω_k} f̄ = 0` at the reversed field): for a
direction-constant link field `β` with `e^{i q β_μ T} = -1`, a character `α_χ` with
`e^{i q α_χ} = -1`, the field `B = β + A_χ`, a real `c`, every spinor `v` and a cutoff `s_c` with
`2 s_c < T`, the covariant Hölder quotients `chamberPairQuotient` of the fine constant mode
`x ↦ e^{-i q ∑ β_μ (x_μ - c)} v` vanish at every pair leg, at every exponent `α`. -/
theorem chamberPairQuotient_mulVec_constMode_eq_zero (L : ℕ) [NeZero L] (k : ℕ) {T : ℕ}
    [NeZero T] {sc : ℕ} (hsc : 2 * sc < T) (q α : ℝ) (β : Fin 3 → ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hβ : ∀ μ, Complex.exp (Complex.I * q * β μ * T) = -1) (c₀ : ℝ)
    {B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ}
    (hB : B = (fun l ↦ ((β l.dir : ℝ) : ℂ)) + chamberSeamField T αχ)
    (v : Fin 2 ⊕ Fin 2 → ℂ) :
    chamberPairQuotient L k sc q α B *ᵥ
        (diagonal (fun a : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
          (((Circle.toUnits (Circle.exp (q * ∑ μ, β μ * (((a.1.1 μ).val : ℝ) - c₀))))⁻¹ :
            ℂˣ) : ℂ)) *ᵥ fun a ↦ v a.2) = 0 := by
  subst hB
  have hc : ∀ θ : ℝ, (((Circle.toUnits (Circle.exp θ))⁻¹ : ℂˣ) : ℂ) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := fun θ ↦ by
    rw [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp,
      ← Complex.exp_neg, mul_comm]
  funext p
  obtain ⟨⟨⟨x, x'⟩, -, hdist⟩, σ⟩ := p
  rw [chamberPairQuotient, Matrix.holderQuotient_mulVec_apply, Pi.zero_apply]
  simp only [mulVec_diagonal, hc]
  rw [div_eq_zero_iff]
  refine Or.inl (sub_eq_zero.2 ?_)
  have hxy : ∀ μ, 2 * (x.1 μ - x'.1 μ).valMinAbs.natAbs < T := fun μ ↦ by
    have h1 : (x.1 μ - x'.1 μ).valMinAbs.natAbs ≤ sc := (ZMod.torusSupDist_le_iff.1 hdist) μ
    omega
  rw [← mul_assoc, pairTransport_dirConst_add_seam_mul_exp β hχ hβ c₀ hxy]

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.exp_sum_val_latticeProj' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.exp_sum_val_latticeProj

/-- info:
'AbelianGauge.Extraction.pairTransport_dirConst_add_seam_mul_exp' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.pairTransport_dirConst_add_seam_mul_exp

/-- info:
'AbelianGauge.chamberPairQuotient_mulVec_constMode_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberPairQuotient_mulVec_constMode_eq_zero
