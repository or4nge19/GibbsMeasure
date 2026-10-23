/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedSupBound
public import GibbsMeasure.Model.ChamberDirac.InteriorHolder
public import GibbsMeasure.Model.LatticeGauge.ParameterCube

/-!
# The blocked chamber inverse, the Hölder bound

FBM1 Proposition 3.1 (zero-blocked-holder), the Hölder half, in three dimensions and lattice
units at mesh `1/ℓ₁`: for `v = F⁻¹ f` with `f` on one unit block and `e^ψ |f| ≤ S`, two chamber
sites `x, x̃` at torus distance `d ≤ ℓ₁` and every spin component,

  `|v(x) - v(x̃)| ≤ C ℓ₁ (max(d, 1)/ℓ₁)^α e^{-ψ(x)} S`

(`exists_norm_blockedChamberDirac_inv_mulVec_sub_le_holder`). This includes pairs in one
cluster (`d = 0`). Together with the sup bound `exists_norm_blockedChamberDirac_inv_mulVec_le`
it is FBM1 (zero-blocked-holder) in lattice units. The proof is FBM1's: the interior Hölder
estimate (`exists_norm_sub_le_interior_holder`) at the lift of `x` with `r = L ℓ₁ / 4`, fed by
the cover bounds (`exists_blockedChamberDirac_inv_cover_bounds`); small blocks and separations
beyond `r/4` are controlled by the two sup bounds.

## Main results

* `abs_sub_le_mul_torusDist_of_step`: a weight changing by at most `δ` along the unit steps
  changes by at most `δ d` over torus distance `d`.
* `exists_norm_blockedChamberDirac_inv_mulVec_sub_le_holder`: the Hölder bound.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1, Prop. 3.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge
open scoped Kronecker

namespace AffineSignedPerm

/-- **A weight changing by at most `δ` along the unit steps** changes by at most `δ d(x, y)`
between two torus sites, `d` the torus `ℓ¹` distance. -/
theorem abs_sub_le_mul_torusDist_of_step {d N : ℕ} {p : (Fin d → ℤ) →+ (Fin d → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {ψ : (Fin d → ZMod N) → ℝ} {δ : ℝ}
    (h : ∀ x μ, |ψ (x + Pi.single μ 1) - ψ x| ≤ δ) (x y : Fin d → ZMod N) :
    |ψ y - ψ x| ≤ δ * torusDist y x := by
  have hy : x + p (fun μ ↦ (y μ - x μ).valMinAbs) = y := by
    rw [apply_eq_intCast_of_single hp]
    funext μ
    simp [ZMod.coe_valMinAbs]
  have h' := abs_sub_le_mul_sum_abs_of_step p (fun x μ ↦ by rw [hp]; exact h x μ) x
    (fun μ ↦ (y μ - x μ).valMinAbs)
  rwa [hy, sum_abs_valMinAbs_eq_torusDist] at h'

/-- The sup norm of an integer vector is at most the sum of the absolute values of its
entries. -/
theorem norm_le_sum_abs {d : ℕ} (v : Fin d → ℤ) : ‖v‖ ≤ ∑ μ, |(v μ : ℝ)| :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ by
    rw [Int.norm_eq_abs]
    exact single_le_sum (f := fun μ ↦ |(v μ : ℝ)|) (fun _ _ ↦ abs_nonneg _) (mem_univ μ)

/-- For `0 ≤ α ≤ 1` and `0 < c ≤ min(t, 1)`, `c ≤ t^α`. -/
theorem le_rpow_of_le {c t α : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hct : c ≤ t) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : c ≤ t ^ α :=
  calc c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
    _ ≤ c ^ α := Real.rpow_le_rpow_of_exponent_ge hc0 hc1 hα1
    _ ≤ t ^ α := Real.rpow_le_rpow hc0.le hct hα0

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 3.1, the Hölder bound** (zero-blocked-holder, the second term): in the
setting of `exists_norm_blockedChamberDirac_inv_mulVec_le` in three dimensions, for `0 ≤ α < 1`
and two chamber sites `x, x̃` at torus distance `d ≤ ℓ₁`, every spin component of `v = F⁻¹ f`
satisfies `|v(x) - v(x̃)| ≤ C ℓ₁ (max(d, 1)/ℓ₁)^α e^{-ψ(x)} S`, with `a₀ > 0` and `C`
depending only on the spin matrices, the weights, `ρ`, `L`, `b`, `κ` and `α`. -/
theorem exists_norm_blockedChamberDirac_inv_mulVec_sub_le_holder
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ a₀ > 0, ∃ C, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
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
      ∀ ψ : (Fin 3 → ZMod N) → ℝ,
      (∀ x μ, |ψ (x + Pi.single μ 1) - ψ x| ≤ a₀ / ((L : ℝ) * ℓ₁)) →
      ∀ (e : B₁) (f : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s → ℂ),
      (∀ z, β₁ z.1.1 ≠ e → f z = 0) → ∀ S : ℝ, (∀ z, Real.exp (ψ z.1.1) * ‖f z‖ ≤ S) →
      ∀ (x x' : (Fin 3 → ZMod N) × SignedPerm (Fin 3)) (σ : s), torusDist x.1 x'.1 ≤ ℓ₁ →
        ‖((blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ *ᵥ f) (x, σ) -
          ((blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ *ᵥ f) (x', σ)‖ ≤
        C * ℓ₁ * (max (torusDist x.1 x'.1) 1 / ℓ₁) ^ α * Real.exp (-ψ x.1) * S := by
  obtain ⟨a₁, ha₁, Cs, hCs0, hsup⟩ := exists_norm_blockedChamberDirac_inv_mulVec_le (n := 2)
    γ w ρ (by norm_num) hγ hγγ hw hρ hw0 L hb hκ (s := s) (B := B) (B₁ := B₁)
  obtain ⟨a₂, ha₂, CA, KH, KB, hCA, hKH, hKB, hcov⟩ :=
    exists_blockedChamberDirac_inv_cover_bounds (n := 2) γ w ρ hγ hγγ hw hρ hw0 L hb hκ
      (s := s) (B := B) (B₁ := B₁)
  obtain ⟨Ch, hCh0, hhol⟩ := exists_norm_sub_le_interior_holder γ w ρ hγ hγγ hw hρ hw0 hα0 hα1
  set C := 64 * Real.exp 1 * Cs + 8 * Ch * ((L / 4) * KH + 8 ^ ((((2 : ℕ) : ℝ) + 1) / 2) * KB)
    with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨min (min a₁ a₂) 1, lt_min (lt_min ha₁ ha₂) one_pos, C, hC0, fun N _ p hp ℓ₁ _ β hβ β₁
    hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 ψ hψ e f hf S hS x x' σ hd ↦ ?_⟩
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hψa : ∀ a, min (min a₁ a₂) 1 ≤ a → ∀ x μ, |ψ (x + Pi.single μ 1) - ψ x| ≤
      a / ((L : ℝ) * ℓ₁) := fun a ha x μ ↦
    (hψ x μ).trans (div_le_div_of_nonneg_right ha (by positivity))
  have hψ1 := hψa a₁ ((min_le_left _ _).trans (min_le_left _ _))
  have hψ2 := hψa a₂ ((min_le_left _ _).trans (min_le_right _ _))
  have hψ3 := hψa 1 (min_le_right _ _)
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hFdef
  set v := F⁻¹ *ᵥ f with hvdef
  set d := torusDist x.1 x'.1 with hddef
  set Ex := Real.exp (-ψ x.1) with hExdef
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (hS (x, σ))
  have hEx : 0 < Ex := Real.exp_pos _
  have hd0 : 0 ≤ d := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  -- the weight at `x'`
  have hEx' : Real.exp (-ψ x'.1) ≤ Real.exp 1 * Ex := by
    have h := abs_sub_le_mul_torusDist_of_step hp hψ3 x.1 x'.1
    rw [torusDist_comm, ← hddef] at h
    have h1 : 1 / ((L : ℝ) * ℓ₁) * d ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact hd.trans (le_mul_of_one_le_left hℓ₁0.le hL1)
    rw [hExdef, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).1, (abs_le.1 h).2])
  -- the two sup bounds
  have hsupx := hsup N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1
    ψ hψ1 e f hf S hS (x, σ)
  have hsupx' := hsup N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0
    hm1 ψ hψ1 e f hf S hS (x', σ)
  have hfar : 1 / 32 ≤ max d 1 / ℓ₁ → ‖v (x, σ) - v (x', σ)‖ ≤
      C * ℓ₁ * (max d 1 / ℓ₁) ^ α * Ex * S := by
    intro h32
    have hpow : 1 / 32 ≤ (max d 1 / ℓ₁) ^ α :=
      le_rpow_of_le (by norm_num) (by norm_num) h32 hα0 hα1.le
    calc ‖v (x, σ) - v (x', σ)‖ ≤ ‖v (x, σ)‖ + ‖v (x', σ)‖ := norm_sub_le _ _
      _ ≤ Cs * ℓ₁ * Ex * S + Cs * ℓ₁ * (Real.exp 1 * Ex) * S := by
          refine add_le_add hsupx (hsupx'.trans ?_)
          gcongr
      _ ≤ 2 * Real.exp 1 * Cs * ℓ₁ * Ex * S := by
          have : Cs * ℓ₁ * Ex * S ≤ Real.exp 1 * (Cs * ℓ₁ * Ex * S) :=
            le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)
          linarith
      _ = 64 * Real.exp 1 * Cs * ℓ₁ * (1 / 32) * Ex * S := by ring
      _ ≤ 64 * Real.exp 1 * Cs * ℓ₁ * (max d 1 / ℓ₁) ^ α * Ex * S := by gcongr
      _ ≤ C * ℓ₁ * (max d 1 / ℓ₁) ^ α * Ex * S := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  by_cases hsmall : L * ℓ₁ < 32
  · -- small blocks
    refine hfar ?_
    have h32 : (ℓ₁ : ℝ) ≤ 32 := by
      have : ℓ₁ ≤ 32 := (Nat.le_mul_of_pos_left ℓ₁ (Nat.pos_of_ne_zero (NeZero.ne L))).trans
        hsmall.le
      exact_mod_cast this
    rw [le_div_iff₀ hℓ₁0]
    calc 1 / 32 * (ℓ₁ : ℝ) ≤ 1 := by linarith
      _ ≤ max d 1 := le_max_right _ _
  have hℓ32 : 32 ≤ L * ℓ₁ := by omega
  set r : ℕ := L * ℓ₁ / 4 with hrdef
  have hr8 : 8 ≤ r := by omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr4' : (r : ℝ) ≤ (L : ℝ) * ℓ₁ / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : r * 4 ≤ L * ℓ₁)
  have hr8' : (L : ℝ) * ℓ₁ ≤ 8 * r := by
    have h2 : ((L * ℓ₁ : ℕ) : ℝ) ≤ 8 * r := by exact_mod_cast (by omega : L * ℓ₁ ≤ 8 * r)
    push_cast at h2
    exact h2
  have hℓ₁8 : (ℓ₁ : ℝ) ≤ 8 * r := (le_mul_of_one_le_left hℓ₁0.le hL1).trans hr8'
  by_cases hnear : d ≤ r / 4
  swap
  · -- separations beyond `r/4`
    refine hfar ?_
    rw [le_div_iff₀ hℓ₁0]
    calc 1 / 32 * (ℓ₁ : ℝ) ≤ r / 4 := by linarith
      _ ≤ d := (not_le.1 hnear).le
      _ ≤ max d 1 := le_max_left _ _
  -- the interior Hölder estimate at the lift of `x`
  obtain ⟨-, hB⟩ := hcov N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 ψ hψ2 e f hf S hS (x, σ)
  obtain ⟨hH, hbox⟩ := hB hℓ32
  set c₀ : Fin 3 → ℤ := fun i ↦ ((x.1 i).val : ℤ) with hc₀def
  set δ : Fin 3 → ℤ := fun μ ↦ (x'.1 μ - x.1 μ).valMinAbs with hδdef
  have hc₀ : p c₀ = x.1 := by
    rw [apply_eq_intCast_of_single hp]
    funext i
    simp [c₀]
  have hc₀δ : p (c₀ + δ) = x'.1 := by
    rw [map_add, hc₀, apply_eq_intCast_of_single hp]
    funext μ
    simp [δ, ZMod.coe_valMinAbs]
  have hδd : ‖δ‖ ≤ d := by
    refine (norm_le_sum_abs δ).trans (le_of_eq ?_)
    rw [hddef, torusDist_comm]
    exact sum_abs_valMinAbs_eq_torusDist x.1 x'.1
  have hm1' : m ≤ 1 := hm1.trans (div_le_one_of_le₀ hℓ₁1 hℓ₁0.le)
  have hI := hhol m hm0 hm1' c₀ r hr8 (fun z ↦ v ((p z.1.1, z.1.2), z.2)) (KH * Ex * S) hH
    (c₀, x.2) (c₀ + δ, x'.2) σ (by
      rw [sub_self, norm_zero]
      positivity) (by
      rw [add_sub_cancel_left]
      exact hδd.trans hnear)
  simp only [hc₀, hc₀δ] at hI
  rw [sub_add_cancel_left, norm_neg] at hI
  have hrhs := mul_add_rpow_neg_mul_le (n := 2) hrpos (Nat.cast_nonneg ℓ₁) hr4' hℓ₁8 hKH hKB
    hEx.le hS0 le_rfl hbox
  have hdr : (max ‖δ‖ 1 / r) ^ α ≤ 8 * (max d 1 / ℓ₁) ^ α := by
    calc (max ‖δ‖ 1 / r) ^ α ≤ (8 * (max d 1 / ℓ₁)) ^ α := by
          refine Real.rpow_le_rpow (by positivity) ?_ hα0
          rw [div_le_iff₀ hrpos]
          calc max ‖δ‖ 1 ≤ max d 1 := max_le_max hδd le_rfl
            _ = 8 * (max d 1 / ℓ₁) * (ℓ₁ / 8) := by field_simp
            _ ≤ 8 * (max d 1 / ℓ₁) * r := by gcongr; linarith
      _ = 8 ^ α * (max d 1 / ℓ₁) ^ α := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 8 * (max d 1 / ℓ₁) ^ α := by
          gcongr
          calc (8 : ℝ) ^ α ≤ 8 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
            _ = 8 := Real.rpow_one 8
  calc ‖v (x, σ) - v (x', σ)‖ ≤ Ch * (max ‖δ‖ 1 / r) ^ α * (r * (KH * Ex * S) +
        (r : ℝ) ^ (-((2 : ℝ) + 1) / 2) *
          √(∑ z ∈ chamberBox s c₀ (r + 2), ‖v ((p z.1.1, z.1.2), z.2)‖ ^ 2)) := hI
    _ ≤ Ch * (8 * (max d 1 / ℓ₁) ^ α) *
        (((L : ℝ) / 4 * KH + 8 ^ ((((2 : ℕ) : ℝ) + 1) / 2) * KB) * ℓ₁ * Ex * S) := by
        gcongr
        exact_mod_cast hrhs
    _ = 8 * Ch * ((L / 4) * KH + 8 ^ ((((2 : ℕ) : ℝ) + 1) / 2) * KB) * ℓ₁ *
        (max d 1 / ℓ₁) ^ α * Ex * S := by ring
    _ ≤ C * ℓ₁ * (max d 1 / ℓ₁) ^ α * Ex * S := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

end AffineSignedPerm
