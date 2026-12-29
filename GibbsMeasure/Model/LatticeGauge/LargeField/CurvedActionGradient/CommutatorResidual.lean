/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.DualBound
public import GibbsMeasure.Model.LatticeGauge.HolomorphicCubicCut

/-!
# The remainder of the split (39) of the action: the separate estimate (90)

T. Bałaban, CMP 102 (1985), 277, (39)–(40), (90), pp. 284, 291: the action beyond its quadratic
part is the commutator term `½ tr (DA)(p) ∑ i[A′(b₁), A′(b₂)]` plus a remainder `V₀′`, and the
functional derivative of `V₀′` at `χ = A′ - H D(A′)`, tested on `δ_l u - H D′(A′) δ_l u`, is
`O(1) ε₃² (ε₁ + ε₃) (L^j η)⁻³`. Here the remainder is
`𝒜′(Z) - 𝒜′(0) - 𝒜″(0) Z + F₃′(Z)`, `F₃` the flat-form cubic of the covariant generators
read from the base site of each plaquette (the carrier's cut) or, as in the print, from the
opposite corner (`HolomorphicCubicCut`).

* `norm_apply_le_sum_of_stencil_covariantGrad`: a functional with the local stencil bound of the
  remainder has the dual `(-3)` bound `K (α + r) r²` on a domain sequence;
* `norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_le_sum_covariantGrad`: the remainder at the
  carrier's cut;
* `exists_norm_apply_sub_retainedLift_fderiv_linearizingMap_le_of_dual_covariantGrad`: the
  transfer of a dual `(-3)` bound through `1 - H D′(A′)` at the lift of `H_π`;
* `exists_norm_apply_fderiv_linearizingMap_le_of_stencil_covariantGrad`: (90) at the lift for
  every functional with the stencil bound, `‖T(χ)(…)‖ ≤ K κ (ε + ‖A′‖) ‖A′‖² ℓ(l)⁻³ ‖u‖`;

The instances at the action are in `CurvedActionGradient.ResidualLift`.
-/

@[expose] public section

namespace LatticeGauge

open Finset Multiscale
open scoped _root_.Matrix ComplexOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- The coefficient of the stencil bound of the remainder of (39) at the layered sizes
`a = L r t`, `δ = α L² t²`, `0 ≤ t ≤ 1`, is at most `c L⁴ (16 α + (64/3) r e^{4 L r}) r² t³`. -/
theorem residual_coefficient_le_mul_pow_three {c L r t α : ℝ} (hc : 0 ≤ c) (hL1 : 1 ≤ L)
    (hr : 0 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hα : 0 ≤ α) :
    16 * c * (α * L ^ 2 * t ^ 2) * (L * r * t) ^ 2 +
      64 / 3 * c * (L * r * t) ^ 3 * Real.exp (4 * (L * r * t)) ≤
      c * L ^ 4 * (16 * α + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 * t ^ 3 := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have ht4 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
  have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hLr : 0 ≤ L * r := mul_nonneg hL0 hr
  have hE : Real.exp (4 * (L * r * t)) ≤ Real.exp (4 * L * r) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_of_le_one_right hLr ht1
    linarith
  have e3 : α * L ^ 4 * t ^ 4 ≤ α * L ^ 4 * t ^ 3 :=
    mul_le_mul_of_nonneg_left ht4 (mul_nonneg hα (pow_nonneg hL0 4))
  have e4 : L ^ 3 * r * t ^ 3 * Real.exp (4 * (L * r * t)) ≤
      L ^ 4 * r * t ^ 3 * Real.exp (4 * L * r) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL34 hr) ht3) hE
      (Real.exp_pos _).le (mul_nonneg (mul_nonneg (pow_nonneg hL0 4) hr) ht3)
  have hb : 16 * (α * L ^ 4 * t ^ 4) + 64 / 3 * (L ^ 3 * r * t ^ 3 * Real.exp (4 * (L * r * t))) ≤
      16 * (α * L ^ 4 * t ^ 3) + 64 / 3 * (L ^ 4 * r * t ^ 3 * Real.exp (4 * L * r)) := by
    linarith
  calc _ = c * r ^ 2 * (16 * (α * L ^ 4 * t ^ 4) +
        64 / 3 * (L ^ 3 * r * t ^ 3 * Real.exp (4 * (L * r * t)))) := by ring
    _ ≤ c * r ^ 2 * (16 * (α * L ^ 4 * t ^ 3) +
        64 / 3 * (L ^ 4 * r * t ^ 3 * Real.exp (4 * L * r))) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hc (sq_nonneg r))
    _ = _ := by ring

/-- **A dual `(-3)` bound from the local stencil bound of the remainder of (39)**: on a domain
sequence separated by `ϱ ≥ 4 L`, at a background with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` and a field `Z` of
covariant jet norm at most `r` (value weights `≥ ℓ`, difference weights `≥ ℓ²`), a functional `T`
with `‖T (z δ_b)‖ ≤ κ ‖z‖ (16 c δ a² + (64/3) c a³ e^{4a})` whenever `Z` is at most `a` on the links
of the plaquettes through `b` and their defects are at most `δ` satisfies
`‖T h‖ ≤ κ c L⁴ (16 α + (64/3) r e^{4 L r}) r² ∑_l ℓ(l)⁻³ ‖h(l)‖`. -/
theorem norm_apply_le_sum_of_stencil_covariantGrad
    {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / Multiscale.layerScale L K Ω p.site ^ 2)
    {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hwl : ∀ l, Multiscale.layerScale L K Ω l.site ≤ w l)
    (hwl' : ∀ k, Multiscale.layerScale L K Ω k.1.site ^ 2 ≤ w' k)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ}
    (hZ : ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w hw w' hw') Z‖ ≤ r)
    {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (T : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ)
    (hT : ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a δ : ℝ), 0 ≤ a → 0 ≤ δ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        b ∈ pathLinks (Pi.single · 1) p.site (squareWord p) →
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), ‖Z l‖ ≤ a) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        b ∈ pathLinks (Pi.single · 1) p.site (squareWord p) →
          ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ) →
      ∀ z, ‖T (Pi.single b z)‖ ≤
        κ * ‖z‖ * (16 * c * δ * a ^ 2 + 64 / 3 * c * a ^ 3 * Real.exp (4 * a)))
    (h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    ‖T h‖ ≤ κ * c * (L : ℝ) ^ 4 * (16 * α + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 *
      ∑ l, (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 NeZero.one_le
  have hL0 : (0 : ℝ) ≤ L := zero_le_one.trans hL1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hZ
  have hsingle (x : ι → ZMod (towerSize L N K)) (μ : ι) (z : A) :
      ‖T (Pi.single ⟨x, μ⟩ z)‖ ≤ κ * c * (L : ℝ) ^ 4 *
        (16 * α + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 *
          ((Multiscale.layerScale L K Ω x ^ 3)⁻¹ * ‖z‖) := by
    have hone : 1 ≤ Multiscale.layerScale L K Ω x :=
      Multiscale.one_le_layerScale NeZero.one_le x
    have ht0 : 0 ≤ (Multiscale.layerScale L K Ω x)⁻¹ := inv_nonneg.2 (zero_le_one.trans hone)
    have hval (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (hl : torusDist x l.site ≤ 2) :
        ‖Z l‖ ≤ L * r * (Multiscale.layerScale L K Ω x)⁻¹ :=
      (norm_le_and_norm_unitaryConj_sub_le_of_torusDist_le_two hΩ hϱ W hw hw' hwl hwl' Z hZ
        hl).1
    have hxp (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
        (hb : (⟨x, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p)) : torusDist x p.site ≤ 2 :=
      (torusDist_link_site_le_one_of_mem_pathLinks_squareWord hb).trans one_le_two
    have ha0 : 0 ≤ L * r * (Multiscale.layerScale L K Ω x)⁻¹ :=
      mul_nonneg (mul_nonneg hL0 hr0) ht0
    have hδ0 : 0 ≤ α * L ^ 2 * ((Multiscale.layerScale L K Ω x)⁻¹) ^ 2 :=
      mul_nonneg (mul_nonneg hα (pow_nonneg hL0 2)) (pow_nonneg ht0 2)
    have h1 := hT ⟨x, μ⟩ _ _ ha0 hδ0
      (fun p hb l hl ↦ hval l (torusDist_link_site_le_two_of_mem_pathLinks_squareWord hb hl))
      (fun p hb ↦ norm_plaquetteHolonomy_sub_one_le_of_torusDist_le_two hΩ hϱ W hα hW (hxp p hb))
      z
    have key := residual_coefficient_le_mul_pow_three hc hL1 hr0 ht0
      (inv_le_one_of_one_le₀ hone) hα
    have hκz : 0 ≤ κ * ‖z‖ := mul_nonneg hκ (norm_nonneg _)
    refine (h1.trans (mul_le_mul_of_nonneg_left key hκz)).trans_eq ?_
    rw [inv_pow]
    ring
  have hs : T h = ∑ l, T (Pi.single l (h l)) := by
    conv_lhs => rw [← Finset.univ_sum_single h]
    exact map_sum T _ _
  rw [hs, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  exact hsingle l.site l.dir (h l)

/-- **The dual `(-3)` bound of the derivative of the remainder of (39)** (CMP 102, (39)–(40),
(90), pp. 284, 291, at the carrier's cut): on a domain sequence separated by `ϱ ≥ 4 L`, at a
background with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` and a field `Z` of covariant jet norm at most `r`, the
action `𝒜` at unit weights and its flat-form cubic `F₃` satisfy, for every `h`,
`‖𝒜′(Z) h - 𝒜′(0) h - 𝒜″(0) Z h + F₃′(Z) h‖ ≤ K (α + r) r² ∑_l ℓ(l)⁻³ ‖h(l)‖` in the form
`K (α + r) = ‖τ‖ (d - 1) L⁴ (16 α + (64/3) r e^{4 L r})`. -/
theorem norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_le_sum_covariantGrad
    {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / Multiscale.layerScale L K Ω p.site ^ 2)
    (τ : A →L[ℂ] ℂ)
    {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hwl : ∀ l, Multiscale.layerScale L K Ω l.site ≤ w l)
    (hwl' : ∀ k, Multiscale.layerScale L K Ω k.1.site ^ 2 ≤ w' k)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ}
    (hZ : ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w hw w' hw') Z‖ ≤ r)
    (h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) Z h -
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0 h -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W)) 0 Z h +
        fderiv ℂ (fun V : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ ∑ p, (2 : ℂ)⁻¹ *
          (τ (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V p.site (squareWord p)).map
              (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens (Pi.single · 1) W V p.site
                (squareWord p)).map (Complex.I • ·))) +
            τ (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                ((covPathGens (Pi.single · 1) W V p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·))))) Z h‖ ≤
      ‖τ‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
          (16 * α + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 *
        ∑ l, (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ := by
  have key := norm_apply_le_sum_of_stencil_covariantGrad hΩ hϱ W hα hW hw hw' hwl hwl' Z hZ
    (norm_nonneg τ) (Nat.cast_nonneg (Fintype.card ι - 1))
    (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) Z -
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0 -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W)) 0 Z +
        fderiv ℂ (fun V : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ ∑ p, (2 : ℂ)⁻¹ *
          (τ (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V p.site (squareWord p)).map
              (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens (Pi.single · 1) W V p.site
                (squareWord p)).map (Complex.I • ·))) +
            τ (List.expProdTaylor 4 ((covPathGens (Pi.single · 1) W V p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                ((covPathGens (Pi.single · 1) W V p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·))))) Z)
    (fun b a δ ha0 hδ0 ha hδ z ↦ by
      simpa only [_root_.add_apply, _root_.sub_apply] using
        norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_single_le_of_stencil_univ
          (Pi.single · 1) W τ Z b ha0 hδ0 ha hδ z) h
  simpa only [_root_.add_apply, _root_.sub_apply] using key

/-- **Transfer of a dual `(-3)` bound through `1 - H D′(A′)` at the lift of `H_π`** (the form in
which CMP 102, (89)–(90), p. 291, applies the transposed lift): with the constants chosen before
the volume, for the lift `H` of `H_π` on the covariant jet space `S` of (43) and its linearising map
`D`, every `A′` of norm `< ρ` has `‖A′ - H D(A′)‖ ≤ c₁ ‖A′‖`, and every functional `f` with
`‖f h‖ ≤ ε₁ ∑_l ℓ(l)⁻³ ‖h(l)‖` satisfies `‖f (δ_l u - H D′(A′) δ_l u)‖ ≤ c_T ε₁ ℓ(l)⁻³ ‖u‖`.
Proof: the chart `exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette` and the
reduction `exists_norm_apply_sub_toFun_fderiv_linearizingMap_le_of_dual`. -/
theorem exists_norm_apply_sub_retainedLift_fderiv_linearizingMap_le_of_dual_covariantGrad
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
    ∃ c₁ ρ cT εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ c₁ ∧ 0 < ρ ∧ 0 ≤ cT ∧ 0 < εs ∧ 0 < εJs ∧
    4 * (L : ℝ) ≤ ϱs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = Matrix.diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) ρ,
          ‖A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ ≤ c₁ * ‖A'‖ ∧
          ∀ (f : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) (ε₁ : ℝ), 0 ≤ ε₁ →
          (∀ h, ‖f h‖ ≤ ε₁ * ∑ l', (layerScale L K Ω l'.site ^ 3)⁻¹ * ‖h l'‖) →
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖f (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) -
              ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀
                (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
            cT * ε₁ * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun C₂ h ↦ h.elim fun Cc h ↦
        h.elim fun rc h ↦ h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦
          h.elim fun νc HC ↦ ?_
  obtain ⟨hμ0, hB₀, hB₁, hη₀, hη₁, hC₂, -, hrc, hεc, hεJc, HC⟩ := HC
  obtain ⟨α₀, hα₀, C, hC, ν₁, ϱ₁, R90⟩ :=
    exists_norm_apply_sub_toFun_fderiv_linearizingMap_le_of_dual (ι := ι) (A := A) hL2
  have hC0 : 0 ≤ C := hC
  have hμ : 0 < μ / 8 / 32 := by positivity
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = η₀ + η₁ * εJc + (B₀ + B₁ * εJc) + 1 := ⟨_, rfl⟩
  have hBb0 : 0 < Bb := by
    have h1 := mul_nonneg hη₁ hεJc.le
    have h2 := mul_nonneg hB₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hB₀, hη₀]
  obtain ⟨a₉, ha₉, HA⟩ := R90 Bb hBb0 (μ / 8 / 32 / 2) (μ / 8 / 32 / 4) (by positivity)
    (by positivity)
  obtain ⟨ϱ₂, H2⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι) (A := A) (L := L)
    (δ := μ / 8 / 32 / 2) (by positivity) ((Fintype.card ι : ℤ) - 4)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min a₉ rc := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min ha₉ hrc
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 1 + Bb * (4 * C₂ * ρ) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  obtain ⟨εm, hεm⟩ : ∃ εm : ℝ, εm = min εc α₀ := ⟨_, rfl⟩
  have hεm0 : 0 < εm := hεm ▸ lt_min hεc hα₀
  obtain ⟨cR, hcR⟩ : ∃ cR : ℝ, cR = (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (μ / 8 / 32 / 2 / 2 / 2)) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2 / 2 / 2 / 4)))) *
      (4 * L * C * Real.exp (μ / 8 / 32 / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L +
        Fintype.card ι))) *
      (Bb * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2)) := ⟨_, rfl⟩
  have hcR0 : 0 ≤ cR := by
    have h1 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2 / 2 / 2 / 4)
    have h2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2)
    rw [hcR]
    positivity
  refine ⟨c₁, ρ, 1 + cR * ρ, εm, εJc,
    max (max ϱc ϱ₁) (max (4 * L) (max ϱ₂
      (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32)))),
    max νc ν₁, hc₁0, hρ0, by nlinarith [mul_nonneg hcR0 hρ0.le], hεm0, hεJc,
    (le_max_left _ _).trans (le_max_right _ _),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl A' hA'
  -- the thresholds
  have hεc' : ε ≤ εc := hεs.trans (hεm ▸ min_le_left _ _)
  have hεα : ε ≤ α₀ := hεs.trans (hεm ▸ min_le_right _ _)
  have hNc : νc ≤ N := (le_max_left _ _).trans hN
  have hN1 : ν₁ ≤ N := (le_max_right _ _).trans hN
  have hϱc : ϱc ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ1 : ϱ₁ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hϱ
  have hρ1 : 2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32) ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hA'n : ‖A'‖ < ρ := mem_ball_zero_iff.1 hA'
  have hA9 : ‖A'‖ < a₉ := hA'n.trans_le (hρ ▸ min_le_left _ _)
  have hAc : A' ∈ Metric.ball (0 : ScaledSup S) rc :=
    mem_ball_zero_iff.2 (hA'n.trans_le (hρ ▸ min_le_right _ _))
  -- the chart at the lift, in the norm (43)
  have hp := HC N K Mc hNc ϱ Ω hΩ hϱc W ε hε0 hεc' hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS
  have hBk : B₀ + B₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs hB₁
    have h2 := mul_nonneg hη₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hη₀]
  have hηB : η₀ + η₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs hη₁
    have h2 := mul_nonneg hB₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hB₀]
  have hker : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
      (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j c ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l'‖ ≤
        Bb * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (layerCorner L K Ω l'.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := fun p w l' ↦
    (hp.2.2.2.1 p w l').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBk (Real.exp_pos _).le)
      (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) _))) (norm_nonneg w))
  have hHn : ‖retainedLift S b (retainedBonds L N K Ω) H₀‖ ≤ Bb := hp.2.2.1.trans hηB
  have hDA : ‖Dl A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 := (hp.2.2.2.2.2.1 A' hAc).2.1
  have hrate := Multiscale.div_sub_one_le_rates_of_two_add_le hd hlog hμ hρ1
  have h2 := H2 ϱ hϱ2
  have hu1 : 0 < ϱ - 1 := by linarith [h2.1]
  have hkey : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L ≤ (ϱ - 1) * (μ / 8 / 32) := by
    have h1 : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32) ≤ ϱ - 1 := by
      linarith
    exact (div_le_iff₀ hμ).1 h1
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hlog
  have hν1 : μ / 8 / 32 / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤
      μ / 8 / 32 := by
    have h1 : ((Fintype.card ι : ℝ) + 3) * Real.log L ≤ μ / 8 / 32 / 2 * (ϱ - 1) := by
      linarith
    have h3 := (div_le_iff₀ hu1).2 h1
    rw [mul_div_assoc] at h3
    linarith
  have hν2 : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 32 / 2 / 2 * (ϱ - 1) := by
    linarith
  have hSw : ∀ l', layerScale L K Ω l'.site ≤ S.weight l' := fun l' ↦ by
    rw [hS]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l'
  -- the size of `χ = A′ - H D(A′)` in the norm (43)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ :=
    ⟨_, rfl⟩
  have hrc' : r ≤ c₁ * ‖A'‖ := by
    have h1 : ‖retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ ≤
        Bb * (4 * C₂ * ‖A'‖ ^ 2) :=
      ((retainedLift S b (retainedBonds L N K Ω) H₀).le_opNorm _).trans
        (mul_le_mul hHn hDA (norm_nonneg _) hBb0.le)
    have h2 : ‖A'‖ ^ 2 ≤ ρ * ‖A'‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hA'n.le (norm_nonneg _)
    have h3 : Bb * (4 * C₂ * ‖A'‖ ^ 2) ≤ Bb * (4 * C₂ * ρ) * ‖A'‖ := by
      have h4 : 0 ≤ Bb * (4 * C₂) := mul_nonneg hBb0.le (by positivity)
      calc Bb * (4 * C₂ * ‖A'‖ ^ 2) = Bb * (4 * C₂) * ‖A'‖ ^ 2 := by ring
        _ ≤ Bb * (4 * C₂) * (ρ * ‖A'‖) := mul_le_mul_of_nonneg_left h2 h4
        _ = Bb * (4 * C₂ * ρ) * ‖A'‖ := by ring
    rw [hr, hc₁]
    calc ‖A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ ≤
          ‖A'‖ + ‖retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ := norm_sub_le _ _
      _ ≤ (1 + Bb * (4 * C₂ * ρ)) * ‖A'‖ := by linarith
  refine ⟨hr.symm.trans_le hrc', fun f ε₁ hε₁ hdual l u ↦ ?_⟩
  have hR := HA N K Mc hN1 ϱ Ω hΩ hϱ1 W ε hε0 hεα hW
    (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S hSw
    (retainedLift S b (retainedBonds L N K Ω) H₀) hp.1 hHn (μ / 8 / 32) hker hrate.1
    hrate.2.1 hrate.2.2 (μ / 8 / 32 / 2 / 2) (by positivity) h2.2.1 h2.2.2.1 h2.2.2.2.1
    (μ / 8 / 32 / 2) (by positivity) hν1 hν2 A' hA9 f ε₁ hε₁ hdual l u
  have hR' := hR.trans_eq (c := (1 + cR * ‖A'‖) * ε₁ *
    (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) (by rw [hcR])
  have hinv : 0 ≤ (layerScale L K Ω l.site ^ 3)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le 3)
  have h1 : 1 + cR * ‖A'‖ ≤ 1 + cR * ρ := by
    have := mul_le_mul_of_nonneg_left hA'n.le hcR0
    linarith
  exact hR'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hε₁) hinv) (norm_nonneg u))

/-- **The estimate (90) at the chart of the lift of `H_π` for a functional with the stencil
bound of the remainder of (39)**: with the constants chosen before the volume, for the lift `H` of
`H_π` on the covariant jet space `S` of (43), its linearising map `D` and `χ = A′ - H D(A′)`, every
family `T` of functionals with the local stencil bound
`‖T(Z)(z δ_b)‖ ≤ κ ‖z‖ (16 (d - 1) δ a² + (64/3)(d - 1) a³ e^{4a})` satisfies
`‖T(χ)(δ_l u - H D′(A′) δ_l u)‖ ≤ K κ (ε + ‖A′‖) ‖A′‖² ℓ(l)⁻³ ‖u‖`, `ε` the background bound. -/
theorem exists_norm_apply_fderiv_linearizingMap_le_of_stencil_covariantGrad
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
    ∃ K₉₀ r₉₀ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₉₀ ∧ 0 < r₉₀ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = Matrix.diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ κ₀ : ℝ, 0 ≤ κ₀ →
        ∀ T : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
        (∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
          (l₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a₀ δ₀ : ℝ), 0 ≤ a₀ → 0 ≤ δ₀ →
          (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            l₀ ∈ pathLinks (Pi.single · 1) p.site (squareWord p) →
              ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), ‖Z l‖ ≤ a₀) →
          (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            l₀ ∈ pathLinks (Pi.single · 1) p.site (squareWord p) →
              ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ₀) →
          ∀ z, ‖T Z (Pi.single l₀ z)‖ ≤ κ₀ * ‖z‖ *
            (16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ₀ * a₀ ^ 2 +
              64 / 3 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a₀ ^ 3 * Real.exp (4 * a₀))) →
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₉₀,
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖T (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')))
            (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) -
              ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀
                (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
            K₉₀ * κ₀ * (ε + ‖A'‖) * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  refine (exists_norm_apply_sub_retainedLift_fderiv_linearizingMap_le_of_dual_covariantGrad
    (ι := ι) (κ := κ) b τ
    htr hb hL ha proj hproj).elim fun c₁ h ↦ h.elim fun ρ h ↦ h.elim fun cT h ↦
      h.elim fun εs h ↦ h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  obtain ⟨hc₁, hρ, hcT, hεs, hεJs, hϱs, H⟩ := H
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 16 + 64 / 3 * c₁ * Real.exp (4 * L * (c₁ * ρ)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ 64 / 3 * c₁ * Real.exp (4 * L * (c₁ * ρ)) := by positivity
  have hM16 : 16 ≤ M := by linarith
  have hD0 : (0 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 := by positivity
  refine ⟨cT * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 * M * c₁ ^ 2), ρ, εs, εJs, ϱs,
    νs, mul_nonneg hcT (mul_nonneg (mul_nonneg hD0 (by linarith)) (sq_nonneg _)), hρ, hεs,
    hεJs, fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεsε hW εJ hεJ0 hεJsε hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl κ₀ hκ₀ T hT A' hA' l u
  have HH := H N K Mc hN ϱ Ω hΩ hϱ W ε hε0 hεsε hW εJ hεJ0 hεJsε hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS A' hA'
  have hϱL : 4 * (L : ℝ) ≤ ϱ := hϱs.trans hϱ
  have hA'n : ‖A'‖ < ρ := mem_ball_zero_iff.1 hA'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ :=
    ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ norm_nonneg _
  have hrc : r ≤ c₁ * ‖A'‖ := hr ▸ HH.1
  have hrρ : r ≤ c₁ * ρ := hrc.trans (mul_le_mul_of_nonneg_left hA'n.le hc₁)
  -- the coefficient of the dual bound at `χ`
  have hcoef : κ₀ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
      (16 * ε + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 ≤
      κ₀ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 * M * c₁ ^ 2) * (ε + ‖A'‖) *
        ‖A'‖ ^ 2 := by
    have hLr : 4 * (L : ℝ) * r ≤ 4 * L * (c₁ * ρ) :=
      mul_le_mul_of_nonneg_left hrρ (by positivity)
    have hexp : Real.exp (4 * L * r) ≤ Real.exp (4 * L * (c₁ * ρ)) := Real.exp_le_exp.2 hLr
    have hb2 : r ^ 2 ≤ c₁ ^ 2 * ‖A'‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hr0 hrc 2
    have hA0 : 0 ≤ ‖A'‖ := norm_nonneg _
    have h1 : 16 * ε * r ^ 2 ≤ M * c₁ ^ 2 * (ε * ‖A'‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hb2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hε0)
      have h2 : 16 * ε * (c₁ ^ 2 * ‖A'‖ ^ 2) ≤ M * ε * (c₁ ^ 2 * ‖A'‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM16 hε0) (by positivity)
      calc 16 * ε * r ^ 2 ≤ 16 * ε * (c₁ ^ 2 * ‖A'‖ ^ 2) := this
        _ ≤ M * ε * (c₁ ^ 2 * ‖A'‖ ^ 2) := h2
        _ = M * c₁ ^ 2 * (ε * ‖A'‖ ^ 2) := by ring
    have h2 : 64 / 3 * r * Real.exp (4 * L * r) * r ^ 2 ≤ M * c₁ ^ 2 * (‖A'‖ * ‖A'‖ ^ 2) := by
      have e1 : r * Real.exp (4 * L * r) ≤ c₁ * ‖A'‖ * Real.exp (4 * L * (c₁ * ρ)) :=
        mul_le_mul hrc hexp (Real.exp_pos _).le (mul_nonneg hc₁ hA0)
      have e2 : 64 / 3 * (r * Real.exp (4 * L * r)) * r ^ 2 ≤
          64 / 3 * (c₁ * ‖A'‖ * Real.exp (4 * L * (c₁ * ρ))) * (c₁ ^ 2 * ‖A'‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e1 (by norm_num)) hb2 (sq_nonneg _)
          (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc₁ hA0) (Real.exp_pos _).le))
      have e3 : 64 / 3 * c₁ * Real.exp (4 * L * (c₁ * ρ)) ≤ M := by linarith
      calc 64 / 3 * r * Real.exp (4 * L * r) * r ^ 2 =
            64 / 3 * (r * Real.exp (4 * L * r)) * r ^ 2 := by ring
        _ ≤ 64 / 3 * (c₁ * ‖A'‖ * Real.exp (4 * L * (c₁ * ρ))) * (c₁ ^ 2 * ‖A'‖ ^ 2) := e2
        _ = (64 / 3 * c₁ * Real.exp (4 * L * (c₁ * ρ))) * c₁ ^ 2 * (‖A'‖ * ‖A'‖ ^ 2) := by ring
        _ ≤ M * c₁ ^ 2 * (‖A'‖ * ‖A'‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e3 (sq_nonneg _))
            (mul_nonneg hA0 (sq_nonneg _))
    have hτD : 0 ≤ κ₀ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4) :=
      mul_nonneg hκ₀ hD0
    calc κ₀ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
          (16 * ε + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 =
          κ₀ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4) *
            (16 * ε * r ^ 2 + 64 / 3 * r * Real.exp (4 * L * r) * r ^ 2) := by ring
      _ ≤ κ₀ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4) *
            (M * c₁ ^ 2 * (ε * ‖A'‖ ^ 2) + M * c₁ ^ 2 * (‖A'‖ * ‖A'‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hτD
      _ = _ := by ring
  have hε₁ : 0 ≤ κ₀ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 * M * c₁ ^ 2) *
      (ε + ‖A'‖) * ‖A'‖ ^ 2 := by
    have hM0 : 0 ≤ M := by linarith
    have hεA : 0 ≤ ε + ‖A'‖ := add_nonneg hε0 (norm_nonneg _)
    exact mul_nonneg (mul_nonneg (mul_nonneg hκ₀ (mul_nonneg (mul_nonneg hD0 hM0) (sq_nonneg _)))
      hεA) (sq_nonneg _)
  -- the dual bound at `χ`
  have hdual := fun h ↦ (norm_apply_le_sum_of_stencil_covariantGrad hΩ hϱL W hε0 hW
    (w := fun l' ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
      K Ω l') (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
    (w' := fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
      K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    (fun l' ↦ layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l')
    (fun k ↦ pow_le_pow_left₀ (layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le
      (layerScale_le_pow_linkLayer (NeZero.pos L) K Ω k.1) 2)
    (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))) (r := r)
    (by subst hS; exact hr.symm.le) hκ₀ (Nat.cast_nonneg (Fintype.card ι - 1))
    (T (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))))
    (hT _) h).trans (mul_le_mul_of_nonneg_right hcoef
      (Finset.sum_nonneg fun l' _ ↦ mul_nonneg (inv_nonneg.2 (pow_nonneg
        (layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le 3)) (norm_nonneg _)))
  -- the term (90) through the transposed lift
  refine (HH.2 _ _ hε₁ hdual l u).trans_eq ?_
  ring


/-- info: 'LatticeGauge.residual_coefficient_le_mul_pow_three'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.residual_coefficient_le_mul_pow_three

/-- info: 'LatticeGauge.norm_apply_le_sum_of_stencil_covariantGrad'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_apply_le_sum_of_stencil_covariantGrad

/-- info: 'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_le_sum_covariantGrad'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_flatCubic_le_sum_covariantGrad

/-- info:
'LatticeGauge.exists_norm_apply_sub_retainedLift_fderiv_linearizingMap_le_of_dual_covariantGrad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_apply_sub_retainedLift_fderiv_linearizingMap_le_of_dual_covariantGrad

/-- info: 'LatticeGauge.exists_norm_apply_fderiv_linearizingMap_le_of_stencil_covariantGrad'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_apply_fderiv_linearizingMap_le_of_stencil_covariantGrad

end LatticeGauge
