/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedHolder
public import GibbsMeasure.Model.ChamberDirac.BlockedSmallField
public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderQuotient

/-!
# The Hölder quotients of the blocked chamber inverse

FBM1 (zero-row-bounds), second half, and Proposition 3.2 (`prop:small-connection-inverse`), the
Hölder bound, in three dimensions and lattice units at mesh `1/ℓ₁`. The short pairs are any
family `Q` of pairs of chamber sites at torus distance at most `ℓ₁` (one unit block), with the
physical separation `d_X(q) = max(d, 1)/ℓ₁` and the Hölder quotient
`(δ_U v)(q) = (U q v(snd q) - v(fst q)) / d_X(q)^α` (`Matrix.holderQuotient` with scales
`D = d_X^α`).

* `exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le` (FBM1
  (zero-row-bounds), `N_γ(δ_{α,0} F_y(0)⁻¹) ≤ a'`): at zero field the row norm of `δ_1 F⁻¹`, from
  the first point of the pair and weighted by `exp ((ϑ/ℓ₁) d)`, is at most `C ℓ₁`; from the
  pointwise Hölder bound `exists_norm_blockedChamberDirac_inv_mulVec_sub_le_holder` through the
  block sources (`weightedRowNorm_le_of_norm_mulVec_le`).
* `exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small` (FBM1
  (small-row-bounds), the Hölder bound): for link fields and phases within `δ` of the zero
  field with `C_V δ C ℓ₁ ≤ 1/2`, and pair phases with `|U - 1| ≤ θ d_X^α`, the Hölder quotient
  of the perturbed inverse has row norm at most `(2 + 2 θ e^ϑ) C ℓ₁`
  (`Matrix.weightedRowNorm_holderQuotient_mul_inv_add_le`; FBM1's `18 a'` with `θ = 1/4`).

The pair phases enter as arbitrary functions with `|U - 1| ≤ θ d_X^α`; FBM1's covariant phases
`U_A = exp(i e η τA)` of the path means satisfy this with `θ = 3 δ e^{3δ}`, which is not formalized
here.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1 (zero-row-bounds) and §3.2,
  Proposition 3.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- The physical separation `d_X = max(d, 1)/ℓ₁` of a pair of chamber sites. -/
theorem max_torusDist_one_div_pos {N : ℕ} (ℓ₁ : ℕ) [NeZero ℓ₁]
    (x x' : (Fin 3 → ZMod N) × SignedPerm (Fin 3)) : 0 < max (torusDist x.1 x'.1) 1 / ℓ₁ := by
  have : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  exact div_pos (lt_max_of_lt_right one_pos) this

/-- **FBM1 (zero-row-bounds), the Hölder half**: at zero field, for every family `Q` of short
pairs (torus distance at most `ℓ₁`), the Hölder quotient `δ_1 F⁻¹` of the blocked inverse, with
separations `d_X = max(d, 1)/ℓ₁`, has row norm weighted by `exp ((ϑ/ℓ₁) d(fst q, x'))` at most
`C ℓ₁`, uniformly in the torus, the mesh, the mass, the penalties and the phases. -/
theorem exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, torusDist (fst q).1 (snd q).1 ≤ ℓ₁) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (holderQuotient (s := s) fst snd
            (fun q ↦ (max (torusDist (fst q).1 (snd q).1) 1 / ℓ₁) ^ α) 1 *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹) : ℝ) ≤
        C * ℓ₁ := by
  obtain ⟨a₀, ha₀, C₀, hC₀, hhol⟩ := exists_norm_blockedChamberDirac_inv_mulVec_sub_le_holder γ w ρ
    hγ hγγ hw hρ hw0 L hb hκ (s := s) (B := B) (B₁ := B₁) hα0 hα1
  set a₁ := min a₀ 1 with ha₁def
  have ha₁0 : 0 < a₁ := lt_min ha₀ one_pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set C := C₀ * Real.exp (2 * (2 + 1)) * (8 * L / a₁) ^ (2 + 1) with hCdef
  refine ⟨a₁ / (2 * L), by positivity, C, by positivity, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁
    hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 Q _ fst snd hshort ↦ ?_⟩
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hFdef
  set d := fun q ↦ max (torusDist (fst q).1 (snd q).1) 1 / (ℓ₁ : ℝ) with hddef
  have hT : ∀ ψ : (Fin 3 → ZMod N) → ℝ,
      (∀ x μ, |ψ (x + Pi.single μ 1) - ψ x| ≤ a₀ / ((L : ℝ) * ℓ₁)) →
      ∀ (e : B₁) (f : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s → ℂ),
      (∀ z, β₁ z.1.1 ≠ e → f z = 0) → ∀ S : ℝ, (∀ z, Real.exp (ψ z.1.1) * ‖f z‖ ≤ S) →
      ∀ r : Q × s, ‖((holderQuotient (s := s) fst snd (fun q ↦ d q ^ α) 1 * F⁻¹) *ᵥ f) r‖ ≤
        C₀ * ℓ₁ * Real.exp (-ψ (fst r.1).1) * S := by
    intro ψ hψ e f hf S hS r
    have h := hhol N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 ψ
      hψ e f hf S hS (fst r.1) (snd r.1) r.2 (hshort r.1)
    have hdpos : 0 < d r.1 := max_torusDist_one_div_pos ℓ₁ _ _
    have hdα : 0 < d r.1 ^ α := Real.rpow_pos_of_pos hdpos α
    rw [← mulVec_mulVec, holderQuotient_mulVec_apply, Pi.one_apply, one_mul, norm_div,
      RCLike.norm_ofReal, abs_of_pos hdα, norm_sub_rev, div_le_iff₀ hdα]
    calc ‖(F⁻¹ *ᵥ f) (fst r.1, r.2) - (F⁻¹ *ᵥ f) (snd r.1, r.2)‖
        ≤ C₀ * ℓ₁ * (max (torusDist (fst r.1).1 (snd r.1).1) 1 / ℓ₁) ^ α *
            Real.exp (-ψ (fst r.1).1) * S := h
      _ = C₀ * ℓ₁ * Real.exp (-ψ (fst r.1).1) * S * d r.1 ^ α := by
          rw [hddef]
          ring
  have hK : (0 : ℝ) ≤ C₀ * ℓ₁ := by positivity
  have h := weightedRowNorm_le_of_norm_mulVec_le hp L ℓ₁ hβ₁ (fun r : Q × s ↦ (fst r.1).1) _ ha₀
    hK hT
  refine h.trans (le_of_eq ?_)
  rw [hCdef]
  push_cast
  ring

/-- **FBM1 Proposition 3.2, the Hölder bound** (small-row-bounds, `N_γ(δ_{α,B} F_y(B)⁻¹) ≤ 18 a'`):
in the setting of `exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`, for link fields
and phases within `δ` of the zero field with `C_V δ C ℓ₁ ≤ 1/2`, every family `Q` of short pairs
and pair phases `U` with `|U - 1| ≤ θ d_X^α`, the blocked operator `F'` is invertible and the
Hölder quotient `δ_U F'⁻¹` has row norm at most `(2 + 2 θ e^ϑ) C ℓ₁`. -/
theorem exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧ ∃ CV, 0 ≤ CV ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) → (∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ δ) →
      (∀ v, ‖(φL v : ℂ) - 1‖ ≤ δ) → CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, torusDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ q, ‖U q - 1‖ ≤ θ * (max (torusDist (fst q).1 (snd q).1) 1 / ℓ₁) ^ α) →
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c).det ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (holderQuotient (s := s) fst snd
            (fun q ↦ (max (torusDist (fst q).1 (snd q).1) 1 / ℓ₁) ^ α) U *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹) : ℝ) ≤
        (2 + 2 * θ * Real.exp ϑ) * (C * ℓ₁) := by
  obtain ⟨ϑ₀, hϑ₀, C₀, hC₀, hrow⟩ := exists_weightedRowNorm_blockedChamberDirac_inv_le γ w ρ
    (by norm_num) hγ hγγ hw hρ hw0 L hb hκ (s := s) (B := B) (B₁ := B₁)
  obtain ⟨ϑ₁, hϑ₁, C₁, hC₁, CV, hCV, hsf⟩ :=
    exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small γ w ρ (by norm_num) hγ hγγ hw hρ hw0
      L hb hκ (s := s) (B := B) (B₁ := B₁)
  obtain ⟨ϑ₂, hϑ₂, C₂, hC₂, hhol⟩ :=
    exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le γ w ρ hγ hγγ hw hρ hw0 L
      hb hκ (s := s) (B := B) (B₁ := B₁) hα0 hα1
  set ϑ := min ϑ₀ (min ϑ₁ ϑ₂) with hϑdef
  have hϑ : 0 < ϑ := lt_min hϑ₀ (lt_min hϑ₁ hϑ₂)
  set C := max C₀ (max C₁ C₂) with hCdef
  refine ⟨ϑ, hϑ, C, le_max_of_le_left hC₀, CV, hCV, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ
    hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall Q _ fst snd hshort U θ
    hU ↦ ?_⟩
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hC₁C : C₁ ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC₂C : C₂ ≤ C := le_max_of_le_right (le_max_right _ _)
  have hdist0 : ∀ x y : Fin 3 → ZMod N, 0 ≤ torusDist x y := fun x y ↦
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  set F₀ := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hF₀def
  set F' := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hF'def
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (r : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst r.1).1 x'.1.1) with hω'def
  have hrate : ∀ ϑ', ϑ ≤ ϑ' → ϑ / ℓ₁ ≤ ϑ' / ℓ₁ := fun ϑ' h ↦ div_le_div_of_nonneg_right h hℓ₁0.le
  -- the three inputs in the common weight
  have hF₀ : (weightedRowNorm ω F₀⁻¹ : ℝ) ≤ C * ℓ₁ :=
    (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le (hrate _ (min_le_left _ _))
      (fun _ _ ↦ hdist0 _ _) _)).trans ((hrow N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk
        hfine hcoarse m hm0 hm1).trans (mul_le_mul_of_nonneg_right hC₀C hℓ₁0.le))
  have hsmall₁ : CV * δ * (C₁ * ℓ₁) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hC₁C hℓ₁0.le) (by positivity)).trans hsmall
  obtain ⟨-, -, hV₁⟩ := hsf N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall₁
  have hV : (weightedRowNorm ω (F' - F₀) : ℝ) ≤ CV * δ :=
    (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
      (hrate _ ((min_le_right _ _).trans (min_le_left _ _))) (fun _ _ ↦ hdist0 _ _) _)).trans hV₁
  have hδ₁ : (weightedRowNorm ω' (holderQuotient (s := s) fst snd
      (fun q ↦ (max (torusDist (fst q).1 (snd q).1) 1 / ℓ₁) ^ α) 1 * F₀⁻¹) : ℝ) ≤ C * ℓ₁ :=
    (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
      (hrate _ ((min_le_right _ _).trans (min_le_right _ _))) (fun _ _ ↦ hdist0 _ _) _)).trans
      ((hhol N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 Q fst snd
        hshort).trans (mul_le_mul_of_nonneg_right hC₂C hℓ₁0.le))
  -- the abstract perturbation bound
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hω'm : ∀ q b c, ω' q c ≤ ω' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  have hK : ∀ q b, ω' q b ≤ (Real.exp ϑ).toNNReal * ω (snd q.1, q.2) b := fun q b ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le,
      coe_expWeight, coe_expWeight, ← Real.exp_add, Real.exp_le_exp]
    have h1 := torusDist_triangle (fst q.1).1 (snd q.1).1 b.1.1
    have h2 : ϑ / ℓ₁ * torusDist (fst q.1).1 (snd q.1).1 ≤ ϑ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hℓ₁0]
      exact mul_le_mul_of_nonneg_left (hshort q.1) hϑ.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hϑℓ]
  have hF₀u : IsUnit F₀.det := by
    obtain ⟨hU₀, -, -⟩ := hsf N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
      hm0 hm1 (fun _ ↦ 1) φ₁ 1 0 le_rfl (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
      (by simp)
    exact (isUnit_iff_isUnit_det _).1 hU₀
  have hVF : weightedRowNorm ω (F' - F₀) * weightedRowNorm ω F₀⁻¹ ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    push_cast
    calc (weightedRowNorm ω (F' - F₀) : ℝ) * weightedRowNorm ω F₀⁻¹ ≤ CV * δ * (C * ℓ₁) :=
          mul_le_mul hV hF₀ (NNReal.coe_nonneg _) (by positivity)
      _ ≤ 1 / 2 := hsmall
  have hdpos : ∀ q, 0 < (max (torusDist (fst q).1 (snd q).1) 1 / (ℓ₁ : ℝ)) ^ α := fun q ↦
    Real.rpow_pos_of_pos (max_torusDist_one_div_pos ℓ₁ _ _) α
  obtain ⟨hunit, hN⟩ := weightedRowNorm_holderQuotient_mul_inv_add_le hω0 hωm hω'm hdpos hU hK
    hF₀u hVF
  rw [add_sub_cancel] at hunit hN
  refine ⟨hunit, (NNReal.coe_le_coe.2 hN).trans ?_⟩
  push_cast
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hθ := NNReal.coe_nonneg θ
  have hE := (Real.exp_pos ϑ).le
  nlinarith [mul_le_mul_of_nonneg_left hF₀ (mul_nonneg (mul_nonneg zero_le_two hθ) hE)]

end AffineSignedPerm
