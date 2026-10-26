/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedSupBound
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm

/-!
# The blocked chamber operator at zero field: the weighted row norm of the inverse

FBM1 (zero-row-bounds), first half: `N_γ(F_y(0)⁻¹) ≤ a'`. In lattice units at mesh `1/ℓ₁` the
row norm of `F⁻¹` weighted by `exp ((ϑ/ℓ₁) d(x, x'))`, `d` the `ℓ¹` distance of the torus
between the photon sites (`LatticeGauge.torusDist`), is at most `C ℓ₁`
(`exists_weightedRowNorm_blockedChamberDirac_inv_le`); in physical units this is
`N(F_phys⁻¹) ≤ C`, uniformly in the torus, the mesh, the mass, the penalties and the phases.

The weighted row norm here is the entrywise one of `Mathlib/Analysis/Matrix/WeightedNorm`
(`Matrix.weightedRowNorm`, `Matrix.expWeight`): it is submultiplicative for the exponential
weight of a pseudometric, the norm of the Neumann and walk expansions
(`Matrix.isUnit_and_weightedRowNorm_ringInverse_le`, `Mathlib/Analysis/Matrix/Parametrix`).

The proof follows FBM1: the row of `F⁻¹` over one unit block is `F⁻¹` applied to a source on
that block (the conjugate signs of the row), which the sup bound
`exists_norm_blockedChamberDirac_inv_mulVec_le` controls with the weight `ψ = (a₀/(L ℓ₁)) d(·, z₀)`;
the sum over the blocks is a sum over the sites of the torus divided by the block size
`ℓ₁^(n+1)`, and `∑_t e^{-α d(x,t)} ≤ (2/(1 - e^{-α}))^(n+1) ≤ (4/α)^(n+1)`
(`LatticeGauge.sum_exp_neg_mul_torusDist_le`).

The argument is general (`weightedRowNorm_le_of_norm_mulVec_le`): any matrix from the fine
spinors whose action on block sources obeys the weighted sup bound has the weighted row norm; this
gives the Hölder half of (zero-row-bounds) as well (`Model/ChamberDirac/BlockedSmallHolder`).

## References

* FBM1: *Chamber fermion locality and local integration*, §3.2, (zero-row-bounds).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-- `z (z̄ / |z|) = |z|`. -/
theorem mul_conj_div_norm (z : ℂ) : z * (starRingEnd ℂ z / (‖z‖ : ℂ)) = ‖z‖ := by
  rcases eq_or_ne ‖z‖ 0 with h | h
  · rw [norm_eq_zero.1 h]
    simp
  · rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp

/-- `1 - e^{-α} ≥ α / 2` for `0 ≤ α ≤ 1`. -/
theorem div_two_le_one_sub_exp_neg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α / 2 ≤ 1 - Real.exp (-α) := by
  have h := Real.add_one_le_exp α
  have he : Real.exp (-α) = (Real.exp α)⁻¹ := Real.exp_neg α
  have hpos := Real.exp_pos α
  rw [he]
  rw [show 1 - (Real.exp α)⁻¹ = (Real.exp α - 1) / Real.exp α by field_simp]
  rw [le_div_iff₀ hpos]
  nlinarith

/-- The torus distance changes by at most one along a unit step. -/
theorem abs_torusDist_add_single_sub_le {n N : ℕ} [NeZero N] (z₀ t : Fin (n + 1) → ZMod N)
    (μ : Fin (n + 1)) : |torusDist (t + Pi.single μ 1) z₀ - torusDist t z₀| ≤ 1 := by
  have h1 := torusDist_add_single_le t μ
  have h2 := torusDist_triangle t (t + Pi.single μ 1) z₀
  have h3 := torusDist_triangle (t + Pi.single μ 1) t z₀
  rw [torusDist_comm (t + Pi.single μ 1) t] at h3
  rw [abs_le]
  constructor <;> linarith

/-- Two sites of an embedded cube of side `ℓ` are at torus distance at most `(n + 1) ℓ`. -/
theorem torusDist_le_of_mem_photonCube {n N : ℕ} [NeZero N]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {k₀ x x' : Fin (n + 1) → ZMod N} {ℓ : ℕ}
    (hx : x ∈ photonCube p k₀ ℓ) (hx' : x' ∈ photonCube p k₀ ℓ) :
    torusDist x x' ≤ (n + 1) * ℓ := by
  obtain ⟨v, hv, hvs⟩ := exists_eq_add_of_mem_photonCube p hx hx'
  rw [hv, torusDist]
  refine le_trans (sum_le_sum fun ν _ ↦ ?_) hvs
  have h : (((-v ν : ℤ)) : ZMod N) = x ν - (x + p v) ν := by
    rw [apply_eq_intCast_of_single hp]
    simp
  have := natAbs_valMinAbs_le_of_intCast_eq h
  calc (((x ν - (x + p v) ν).valMinAbs.natAbs : ℕ) : ℝ) ≤ (((-v ν).natAbs : ℕ) : ℝ) := by
        exact_mod_cast this
    _ = |(v ν : ℝ)| := by rw [Int.natAbs_neg, Nat.cast_natAbs, Int.cast_abs]

/-- **Averaging over a block**: if every `t` in a set `T` of `K` elements has `d₀ ≤ d t + D`,
then `e^{-α d₀} ≤ K⁻¹ e^{α D} ∑_{t ∈ T} e^{-α d t}`. -/
theorem exp_neg_le_inv_mul_sum {ι : Type*} {T : Finset ι} {d : ι → ℝ} {d₀ α D : ℝ} (hα : 0 ≤ α)
    (hT : 0 < #T) (h : ∀ t ∈ T, d t ≤ d₀ + D) :
    Real.exp (-(α * d₀)) ≤ (#T : ℝ)⁻¹ * (Real.exp (α * D) * ∑ t ∈ T, Real.exp (-(α * d t))) := by
  have hK : (0 : ℝ) < #T := by exact_mod_cast hT
  rw [le_inv_mul_iff₀ hK]
  calc (#T : ℝ) * Real.exp (-(α * d₀)) = ∑ _t ∈ T, Real.exp (-(α * d₀)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ T, Real.exp (α * D) * Real.exp (-(α * d t)) := sum_le_sum fun t ht ↦ by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [h t ht])
    _ = Real.exp (α * D) * ∑ t ∈ T, Real.exp (-(α * d t)) := by rw [mul_sum]

/-- **Row norms from block sources** (FBM1 (zero-row-bounds), the argument): if a matrix `T` from
the fine spinors sends every source `f` on one unit block with `e^ψ |f| ≤ S`, for every weight
`ψ` changing by at most `a₀/(L ℓ₁)` per step, to `|(T f)(r)| ≤ K₀ e^{-ψ(site r)} S`, then the row
norm of `T` weighted by `exp ((a₁/(2L)/ℓ₁) d(site r, x'))`, `a₁ = min a₀ 1`, is at most
`K₀ e^{2(n+1)} (8 L/a₁)^(n+1)`: the row over one unit block is `T` applied to the conjugate signs
of the row, with `ψ = (a₁/(L ℓ₁)) d(·, z₀)`, and `∑_t e^{-α d(x, t)} ≤ (4/α)^(n+1)`. -/
theorem weightedRowNorm_le_of_norm_mulVec_le {n N : ℕ} [NeZero N] {s : Type*} [Fintype s]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (L : ℕ) [NeZero L] (ℓ₁ : ℕ) [NeZero ℓ₁] {B₁ : Type*} [DecidableEq B₁]
    {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ₁ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
      ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁)
    {R' : Type*} [Fintype R'] (site : R' → Fin (n + 1) → ZMod N)
    (T : Matrix R' (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) {a₀ K₀ : ℝ}
    (ha₀ : 0 < a₀) (hK₀ : 0 ≤ K₀)
    (hT : ∀ ψ : (Fin (n + 1) → ZMod N) → ℝ,
      (∀ x μ, |ψ (x + Pi.single μ 1) - ψ x| ≤ a₀ / ((L : ℝ) * ℓ₁)) →
      ∀ (e : B₁) (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ),
      (∀ z, β₁ z.1.1 ≠ e → f z = 0) → ∀ S : ℝ, (∀ z, Real.exp (ψ z.1.1) * ‖f z‖ ≤ S) →
      ∀ r, ‖(T *ᵥ f) r‖ ≤ K₀ * Real.exp (-ψ (site r)) * S) :
    (weightedRowNorm (expWeight (min a₀ 1 / (2 * L) / ℓ₁)
      (fun r x' ↦ torusDist (site r) x'.1.1)) T : ℝ) ≤
        K₀ * Real.exp (2 * (n + 1)) * (8 * L / min a₀ 1) ^ (n + 1) := by
  set a₁ := min a₀ 1 with ha₁def
  have ha₁0 : 0 < a₁ := lt_min ha₀ one_pos
  have ha₁ : a₁ ≤ a₀ := min_le_left _ _
  have ha₁1 : a₁ ≤ 1 := min_le_right _ _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  set α := a₁ / (2 * L) / ℓ₁ with hαdef
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by
    rw [hαdef]
    exact (div_le_self (by positivity) hℓ₁1).trans ((div_le_self ha₁0.le (by linarith)).trans
      ha₁1)
  have hαℓ : α * ℓ₁ = a₁ / (2 * L) := by rw [hαdef]; field_simp
  set K := K₀ * Real.exp (2 * (n + 1)) * ((ℓ₁ : ℝ) ^ (n + 1))⁻¹ with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hblock : ∀ (x : R') (z₀ : Fin (n + 1) → ZMod N),
      ∑ x' ∈ univ with β₁ x'.1.1 = β₁ z₀, Real.exp (α * torusDist (site x) x'.1.1) * ‖T x x'‖ ≤
        K * ∑ t ∈ univ with β₁ t = β₁ z₀, Real.exp (-(α * torusDist (site x) t)) := by
    intro x z₀
    obtain ⟨k₀, hinj, hk⟩ := hβ₁ z₀
    have hmem : ∀ t, β₁ t = β₁ z₀ → t ∈ photonCube p k₀ ℓ₁ := fun t ht ↦ by
      rw [← hk]
      simp [ht]
    have hdiam : ∀ t, β₁ t = β₁ z₀ → torusDist t z₀ ≤ (n + 1) * ℓ₁ := fun t ht ↦
      torusDist_le_of_mem_photonCube hp (hmem t ht) (hmem z₀ rfl)
    have hcard : #({t | β₁ t = β₁ z₀} : Finset (Fin (n + 1) → ZMod N)) = ℓ₁ ^ (n + 1) := by
      rw [hk, card_photonCube p hinj]
    set ψ : (Fin (n + 1) → ZMod N) → ℝ := fun t ↦ a₁ / (L * ℓ₁) * torusDist t z₀ with hψdef
    have hψ : ∀ t μ, |ψ (t + Pi.single μ 1) - ψ t| ≤ a₀ / ((L : ℝ) * ℓ₁) := fun t μ ↦ by
      simp only [hψdef]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      calc a₁ / (L * ℓ₁) * |torusDist (t + Pi.single μ 1) z₀ - torusDist t z₀|
          ≤ a₁ / (L * ℓ₁) * 1 :=
            mul_le_mul_of_nonneg_left (abs_torusDist_add_single_sub_le z₀ t μ) (by positivity)
        _ ≤ a₀ / (L * ℓ₁) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_right ha₁ (by positivity)
    set f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ := fun x' ↦
      if β₁ x'.1.1 = β₁ z₀ then (Real.exp (α * torusDist (site x) x'.1.1) : ℂ) *
        (starRingEnd ℂ (T x x') / (‖T x x'‖ : ℂ)) else 0 with hfdef
    have hf : ∀ z, β₁ z.1.1 ≠ β₁ z₀ → f z = 0 := fun z hz ↦ by
      simp only [hfdef, ite_eq_right_iff]
      exact fun h ↦ (hz h).elim
    set S := Real.exp (a₁ * (n + 1) / L) * Real.exp (α * (torusDist (site x) z₀ + (n + 1) * ℓ₁))
      with hSdef
    have hS : ∀ z, Real.exp (ψ z.1.1) * ‖f z‖ ≤ S := fun z ↦ by
      by_cases hz : β₁ z.1.1 = β₁ z₀
      · have hfz : ‖f z‖ ≤ Real.exp (α * torusDist (site x) z.1.1) := by
          simp only [hfdef, hz, ite_true, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
          rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
          exact div_self_le_one _
        have h1 : ψ z.1.1 ≤ a₁ * (n + 1) / L := by
          simp only [hψdef]
          calc a₁ / (L * ℓ₁) * torusDist z.1.1 z₀ ≤ a₁ / (L * ℓ₁) * ((n + 1) * ℓ₁) :=
                mul_le_mul_of_nonneg_left (hdiam _ hz) (by positivity)
            _ = a₁ * (n + 1) / L := by field_simp
        have h2 : torusDist (site x) z.1.1 ≤ torusDist (site x) z₀ + (n + 1) * ℓ₁ := by
          have := torusDist_triangle (site x) z₀ z.1.1
          rw [torusDist_comm z₀] at this
          linarith [hdiam _ hz]
        calc Real.exp (ψ z.1.1) * ‖f z‖ ≤
            Real.exp (a₁ * (n + 1) / L) * Real.exp (α * torusDist (site x) z.1.1) :=
              mul_le_mul (Real.exp_le_exp.2 h1) hfz (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ S := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
              (mul_le_mul_of_nonneg_left h2 hα0.le)) (Real.exp_pos _).le
      · rw [hf z hz, norm_zero, mul_zero]
        positivity
    have hv := hT ψ hψ (β₁ z₀) f hf S hS x
    have hrow : (T *ᵥ f) x = ((∑ x' ∈ univ with β₁ x'.1.1 = β₁ z₀,
        Real.exp (α * torusDist (site x) x'.1.1) * ‖T x x'‖ : ℝ) : ℂ) := by
      rw [mulVec, dotProduct, Complex.ofReal_sum, sum_filter]
      refine sum_congr rfl fun x' _ ↦ ?_
      simp only [hfdef]
      split_ifs
      · rw [mul_left_comm, mul_conj_div_norm]
        push_cast
        ring
      · simp
    rw [hrow, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ by positivity)] at hv
    have havg := exp_neg_le_inv_mul_sum (T := ({t | β₁ t = β₁ z₀} : Finset (Fin (n + 1) → ZMod N)))
      (d := fun t ↦ torusDist (site x) t) (d₀ := torusDist (site x) z₀) (D := (n + 1) * ℓ₁) hα0.le
      (by rw [hcard]; exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne ℓ₁)) _) (fun t ht ↦ by
        simp only [mem_filter, mem_univ, true_and] at ht
        have := torusDist_triangle (site x) z₀ t
        linarith [hdiam t ht, torusDist_comm t z₀])
    rw [hcard] at havg
    push_cast at havg
    have hψx : ψ (site x) = 2 * α * torusDist (site x) z₀ := by
      simp only [hψdef]
      rw [hαdef]
      field_simp
    have hexp : a₁ * (n + 1) / L + α * ((n + 1) * ℓ₁) + α * ((n + 1) * ℓ₁) ≤ 2 * (n + 1) := by
      have h1 : α * ((n + 1) * ℓ₁) = a₁ * (n + 1) / (2 * L) := by
        calc α * ((n + 1) * ℓ₁) = (α * ℓ₁) * (n + 1) := by ring
          _ = a₁ / (2 * L) * (n + 1) := by rw [hαℓ]
          _ = a₁ * (n + 1) / (2 * L) := by ring
      rw [h1]
      have h2 : a₁ * (n + 1) / L ≤ n + 1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h3 : a₁ * (n + 1) / (2 * L) = a₁ * (n + 1) / L / 2 := by ring
      rw [h3]
      linarith
    calc ∑ x' ∈ univ with β₁ x'.1.1 = β₁ z₀, Real.exp (α * torusDist (site x) x'.1.1) * ‖T x x'‖
        ≤ K₀ * Real.exp (-ψ (site x)) * S := hv
      _ = K₀ * Real.exp (a₁ * (n + 1) / L + α * ((n + 1) * ℓ₁)) *
          Real.exp (-(α * torusDist (site x) z₀)) := by
          rw [hSdef, hψx]
          simp only [mul_assoc, ← Real.exp_add]
          congr 2
          ring_nf
      _ ≤ K₀ * Real.exp (a₁ * (n + 1) / L + α * ((n + 1) * ℓ₁)) *
          (((ℓ₁ : ℝ) ^ (n + 1))⁻¹ * (Real.exp (α * ((n + 1) * ℓ₁)) *
            ∑ t ∈ univ with β₁ t = β₁ z₀, Real.exp (-(α * torusDist (site x) t)))) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ = K₀ * Real.exp (a₁ * (n + 1) / L + α * ((n + 1) * ℓ₁) + α * ((n + 1) * ℓ₁)) *
          ((ℓ₁ : ℝ) ^ (n + 1))⁻¹ *
            ∑ t ∈ univ with β₁ t = β₁ z₀, Real.exp (-(α * torusDist (site x) t)) := by
          rw [Real.exp_add (a₁ * (n + 1) / L + α * ((n + 1) * ℓ₁)) (α * ((n + 1) * ℓ₁))]
          ring
      _ ≤ K * ∑ t ∈ univ with β₁ t = β₁ z₀, Real.exp (-(α * torusDist (site x) t)) := by
          rw [hKdef]
          gcongr
  have key : ∀ x, ∑ x', Real.exp (α * torusDist (site x) x'.1.1) * ‖T x x'‖ ≤
      K₀ * Real.exp (2 * (n + 1)) * (8 * L / a₁) ^ (n + 1) := by
    intro x
    have hmaps : ∀ x' ∈ (univ : Finset (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)),
        β₁ x'.1.1 ∈ univ.image β₁ := fun x' _ ↦ mem_image_of_mem _ (mem_univ _)
    have hmaps' : ∀ t ∈ (univ : Finset (Fin (n + 1) → ZMod N)), β₁ t ∈ univ.image β₁ :=
      fun t _ ↦ mem_image_of_mem _ (mem_univ _)
    have hsum := sum_exp_neg_mul_torusDist_le (site x) hα0
    rw [Fintype.card_fin] at hsum
    have hden : α / 2 ≤ 1 - Real.exp (-α) := div_two_le_one_sub_exp_neg hα0.le hα1
    have h2 : 2 / (1 - Real.exp (-α)) ≤ 8 * L * ℓ₁ / a₁ := by
      calc 2 / (1 - Real.exp (-α)) ≤ 2 / (α / 2) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hden
        _ = 8 * L * ℓ₁ / a₁ := by
            rw [hαdef]
            field_simp
            ring
    calc ∑ x', Real.exp (α * torusDist (site x) x'.1.1) * ‖T x x'‖
        = ∑ e ∈ univ.image β₁, ∑ x' ∈ univ with β₁ x'.1.1 = e,
            Real.exp (α * torusDist (site x) x'.1.1) * ‖T x x'‖ :=
          (sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ e ∈ univ.image β₁, K * ∑ t ∈ univ with β₁ t = e,
            Real.exp (-(α * torusDist (site x) t)) := sum_le_sum fun e he ↦ by
          obtain ⟨z₀, -, rfl⟩ := mem_image.1 he
          exact hblock x z₀
      _ = K * ∑ t, Real.exp (-(α * torusDist (site x) t)) := by
          rw [← mul_sum, sum_fiberwise_of_maps_to hmaps']
      _ ≤ K * (2 / (1 - Real.exp (-α))) ^ (n + 1) := mul_le_mul_of_nonneg_left hsum hK0
      _ ≤ K * (8 * L * ℓ₁ / a₁) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg zero_le_two
            (by linarith)) h2 _) hK0
      _ = K₀ * Real.exp (2 * (n + 1)) * (8 * L / a₁) ^ (n + 1) := by
          rw [hKdef]
          field_simp
          ring
  have hC0 : 0 ≤ K₀ * Real.exp (2 * (n + 1)) * (8 * L / a₁) ^ (n + 1) := by positivity
  have h : weightedRowNorm (expWeight α (fun r x' ↦ torusDist (site r) x'.1.1)) T ≤
      (K₀ * Real.exp (2 * (n + 1)) * (8 * L / a₁) ^ (n + 1)).toNNReal := by
    refine weightedRowNorm_le_iff.2 fun x ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC0, NNReal.coe_sum]
    simpa only [NNReal.coe_mul, coe_expWeight, coe_nnnorm] using key x
  calc _ ≤ ((K₀ * Real.exp (2 * (n + 1)) * (8 * L / a₁) ^ (n + 1)).toNNReal : ℝ) :=
        NNReal.coe_le_coe.2 h
    _ = _ := Real.coe_toNNReal _ hC0


section RowNorm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 (zero-row-bounds), the row norm of the zero-field blocked inverse**: in the setting of
`exists_norm_blockedChamberDirac_inv_mulVec_le`, the row norm of `F⁻¹` weighted by
`exp ((ϑ/ℓ₁) d(x, x'))`, `d` the `ℓ¹` distance of the torus between the photon sites, is at most
`C ℓ₁` (`N_γ(F_phys⁻¹) ≤ C` in physical units), with `ϑ > 0` and `C` depending only on the
dimension, the spin matrices, the weights, `ρ`, `L`, `b` and `κ`. In particular the same
constants work as the block index types and the torus size vary. -/
theorem exists_weightedRowNorm_blockedChamberDirac_inv_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ : ℝ) ≤
        C * ℓ₁ := by
  obtain ⟨a₀, ha₀, C₀, hC₀, hsup⟩ := exists_norm_blockedChamberDirac_inv_mulVec_le γ w ρ hn hγ
    hγγ hw hρ hw0 L hb hκ (s := s)
  set a₁ := min a₀ 1 with ha₁def
  have ha₁0 : 0 < a₁ := lt_min ha₀ one_pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set C := C₀ * Real.exp (2 * (n + 1)) * (8 * L / a₁) ^ (n + 1) with hCdef
  have hC : 0 ≤ C := by positivity
  refine ⟨a₁ / (2 * L), by positivity, C, hC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 ↦ ?_⟩
  have h := weightedRowNorm_le_of_norm_mulVec_le hp L ℓ₁ hβ₁
    (fun x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ x.1.1) _ ha₀
    (by positivity : (0 : ℝ) ≤ C₀ * ℓ₁) fun ψ hψ e f hf S hS x ↦
      hsup N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 ψ hψ e f hf
        S hS x
  refine h.trans (le_of_eq ?_)
  rw [hCdef]
  ring

end RowNorm

end AffineSignedPerm
