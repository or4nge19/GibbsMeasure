/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariantCorrector
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGlue

/-!
# The covariant gluing of local gauge functions across the layers

The covariant model of the averages, weaker than T. Bałaban, CMP 99 (1985), 389 in the object
(the print's `Q_j(U)`, `Q'_j(U)` are those of the chain of averaging operations). On the torus
`(ℤ/n)^ι` with a multiscale geometry (`L^k < n`, separated by `ϱ ≥ 4 d L`, layers jumping by at
most one along a bond) and a gauge field `U` with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`,
`2 d⁴ L⁴ κ₀² ≤ 1/2`, let `χ_p` be a partition of unity of total variation `β / ℓ` and `λ_p` local
gauge functions whose covariant cell sums `∑_{cell c} T(x) λ_p(x)` vanish on the cells they cover
(`T = layerTransport`, the axial frame of the cells): an `IsPatchCover` of the framed fields
`T λ_p`. Then
(`IsPatchCover.exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le`)
there is `Λ` with vanishing covariant sums on every cell and

  `∑_{μ, x} ℓ(x)⁻² ‖v(x, μ) - D_U Λ(x, μ)‖² ≤ 12 K ∑_p ∑_{near bonds of p} ℓ(x)⁻² ‖v - D_U λ_p‖²`,

`D_U f(x, μ) = U(x, μ) f(x + e_μ) - f(x)`, `K = layerGlueConst d L β m` (the constant of the flat
gluing, `IsPatchCover.exists_sum_layer_eq_zero_and_sum_div_norm_sub_grad_sq_le`), depending on
`d`, `L`, `β` and `m` only (not on the colour space): `Λ = ∑_p χ_p λ_p - T⁻¹ P g`, `g` the framed
cell sums of `∑_p χ_p λ_p` and `P` the profile corrector of the cells. The pieces:

* `IsPatchCover.norm_sub_covariantGrad_sq_le`: the Leibniz bound of the flat gluing with the
  covariant difference (the links are unitary, so the differences of local fields keep their
  norms);
* `IsPatchCover.sum_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero`: the differences of two
  local fields on a covered cell, by the covariant cell Poincaré inequality
  (`sum_norm_sub_sq_le_of_sum_layerTransport_eq_zero`, constant `8 d`);
* `IsPatchCover.div_norm_sum_cell_layerTransport_sq_le`: the framed cell sums of the glued field;
* `IsPatchCover.sum_mul_sum_ite_add_ref_le`, `sum_ite_div_covariantCellError_le`: the count of the
  covering patches;
* the covariant profile corrector `sum_sum_div_norm_covariantCorrector_sub_sq_le`.

This is the covariant glue of item 2 of the CMP 99b block at a regular background (route R3); the
slice `hP` at `U` is not yet a theorem (the local fields of the patches are owed). The hypothesis on
the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`
(`MultiscaleLevelLineDefectWitness`, a central `U(1)` background).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The covariant cell errors of a local field are part of its error on its near bonds**: the
twin of `sum_ite_div_cellError_le` for the covariant difference `U(x, μ) f(x + e_μ) - f(x)`. -/
theorem sum_ite_div_covariantCellError_le (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : ι → (ι → ZMod n) → 𝔼)
    (f : (ι → ZMod n) → 𝔼) (Cov : (ι → ZMod n) → Prop) [DecidablePred Cov]
    (NB : (ι → ZMod n) → ι → Prop) [∀ x μ, Decidable (NB x μ)]
    (hNB : ∀ c x μ, layerCorner L k Ω c = c → Cov c → layerCorner L k Ω x = c →
      layerCorner L k Ω (x + Pi.single μ 1) = c → NB x μ) :
    ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c),
        (if Cov c then (layerScale L k Ω c ^ 2)⁻¹ * ∑ μ, ∑ x,
          (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
            ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)‖ ^ 2 else 0)
          else 0) ≤
      ∑ μ, ∑ x, (if NB x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x)‖ ^ 2 else 0) := by
  have h := sum_ite_div_cellError_le hgeom (fun μ x ↦ v μ x + f (x + Pi.single μ 1) -
    (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1))) f Cov NB hNB
  have e : ∀ μ x, v μ x + f (x + Pi.single μ 1) - (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) -
      (f (x + Pi.single μ 1) - f x) =
        v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (f (x + Pi.single μ 1)) - f x) := fun μ x ↦ by abel
  simp only [cellError, e] at h
  exact h

section Cover

variable {π : Type*} [Fintype π] {χ : π → (ι → ZMod n) → ℝ} {β : ℝ}
  {Cov : π → (ι → ZMod n) → Prop} [∀ p c, Decidable (Cov p c)] {m : ℕ}

/-- **The count of the covering patches**: for nonnegative cell errors `E p c` and weights `w c`,
if each patch has `∑_{c covered by p} w c E p c ≤ S p`, then the errors of the covering patches
and of the reference patches of the cells sum to at most `(1 + m) ∑_p S p`. -/
theorem IsPatchCover.sum_mul_sum_ite_add_ref_le {lamF : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β lamF Cov m) (w : (ι → ZMod n) → ℝ) (hw : ∀ c, 0 ≤ w c)
    (E : π → (ι → ZMod n) → ℝ) (hE : ∀ p c, 0 ≤ E p c) (S : π → ℝ)
    (hS : ∀ p, ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c),
      (if Cov p c then w c * E p c else 0) ≤ S p) :
    ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c),
        w c * ∑ p, (if Cov p c then E p c + E (hP.ref c) c else 0) ≤ (1 + m) * ∑ p, S p := by
  set C := univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c) with hC
  have h1 : ∑ c ∈ C, ∑ p, (if Cov p c then w c * E p c else 0) ≤ ∑ p, S p := by
    rw [sum_comm]
    exact sum_le_sum fun p _ ↦ hS p
  have h2 : ∑ c ∈ C, ∑ p, (if Cov p c then w c * E (hP.ref c) c else 0) ≤ m * ∑ p, S p := by
    calc _ = ∑ c ∈ C, ((univ.filter fun p ↦ Cov p c).card : ℝ) * (w c * E (hP.ref c) c) := by
          refine sum_congr rfl fun c _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ C, (m : ℝ) * (w c * E (hP.ref c) c) := by
          refine sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hw c) (hE _ _))
          exact_mod_cast hP.card_le c
      _ = m * ∑ c ∈ C, w c * E (hP.ref c) c := by rw [mul_sum]
      _ ≤ m * ∑ c ∈ C, ∑ p, (if Cov p c then w c * E p c else 0) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun c hc ↦ ?_) (Nat.cast_nonneg _)
          refine le_trans (le_of_eq ?_) (single_le_sum
            (f := fun p ↦ if Cov p c then w c * E p c else 0)
            (fun p _ ↦ by split_ifs <;> [exact mul_nonneg (hw c) (hE _ _); exact le_rfl])
            (mem_univ (hP.ref c)))
          rw [ite_eq_left (hP.ref_cov (mem_filter.1 hc).2)]
      _ ≤ m * ∑ p, S p := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  calc ∑ c ∈ C, w c * ∑ p, (if Cov p c then E p c + E (hP.ref c) c else 0)
      = ∑ c ∈ C, ∑ p, (if Cov p c then w c * E p c else 0) +
          ∑ c ∈ C, ∑ p, (if Cov p c then w c * E (hP.ref c) c else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ p, S p + m * ∑ p, S p := add_le_add h1 h2
    _ = (1 + m) * ∑ p, S p := by ring

/-- **The pointwise bound of the covariant glued error**: for `Λ = ∑_p χ_p λ_p - Q`, any field
`Q`, and the reference patch `r` of the cell of `x + e μ`, the weighted covariant error on the bond
is at most four times the convex combination of the local covariant errors, plus
`4 β² L⁴ ℓ(x + e μ)^{-4}` times the differences of the local fields at `x + e μ`, plus twice the
covariant difference of `Q`. Only the bumps of the cover enter. -/
theorem IsPatchCover.norm_sub_covariantGrad_sq_le {lamF : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β lamF Cov m) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : ι → (ι → ZMod n) → 𝔼)
    (lam : π → (ι → ZMod n) → 𝔼) (Q : (ι → ZMod n) → 𝔼) (NB : π → (ι → ZMod n) → ι → Prop)
    [∀ p x μ, Decidable (NB p x μ)] (hNB1 : ∀ p x μ, χ p x ≠ 0 → NB p x μ) (x : ι → ZMod n)
    (μ : ι) (r : π) :
    (layerScale L k Ω x ^ 2)⁻¹ * ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        (∑ p, χ p (x + Pi.single μ 1) • lam p (x + Pi.single μ 1) - Q (x + Pi.single μ 1)) -
          (∑ p, χ p x • lam p x - Q x))‖ ^ 2 ≤
      4 * ∑ p, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2 else 0) +
      4 * (β ^ 2 * (L : ℝ) ^ 4) * ((layerScale L k Ω (x + Pi.single μ 1) ^ 4)⁻¹ *
        ∑ p, (if Cov p (layerCorner L k Ω (x + Pi.single μ 1)) then
          ‖lam p (x + Pi.single μ 1) - lam r (x + Pi.single μ 1)‖ ^ 2 else 0)) +
      2 * ((layerScale L k Ω x ^ 2)⁻¹ *
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (Q (x + Pi.single μ 1)) - Q x‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hℓ0 : ∀ x, 0 < layerScale L k Ω x := layerScale_pos hL
  set y := x + Pi.single μ 1 with hy
  set V : 𝔼 →L[ℂ] 𝔼 := (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) with hV
  set N := ∑ p, (if Cov p (layerCorner L k Ω y) then ‖lam p y - lam r y‖ ^ 2 else 0) with hN
  have hN0 : 0 ≤ N := sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hw0 : 0 ≤ (layerScale L k Ω x ^ 2)⁻¹ := by have := hℓ0 x; positivity
  have hident : v μ x - (V (∑ p, χ p y • lam p y - Q y) - (∑ p, χ p x • lam p x - Q x)) =
      ((∑ p, χ p x • (v μ x - (V (lam p y) - lam p x))) -
        ∑ p, (χ p y - χ p x) • V (lam p y - lam r y)) + (V (Q y) - Q x) := by
    have e1 : ∑ p, χ p x • v μ x = v μ x := by rw [← sum_smul, hP.sum_eq_one, one_smul]
    have e2 : ∑ p, χ p y • V (lam r y) = ∑ p, χ p x • V (lam r y) := by
      rw [← sum_smul, ← sum_smul, hP.sum_eq_one, hP.sum_eq_one]
    have e3 : V (∑ p, χ p y • lam p y) = ∑ p, χ p y • V (lam p y) := by
      rw [map_sum]
      exact sum_congr rfl fun p _ ↦ LinearMapClass.map_smul_of_tower V _ _
    simp only [map_sub, e3, smul_sub, sub_smul, sum_sub_distrib, e1, e2]
    abel
  have hn3 : ∀ a b c : 𝔼, ‖a - b + c‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    intro a b c
    have h1 := norm_add_sq_le_two_mul (a - b) c
    have h2 := norm_add_sq_le_two_mul a (-b)
    rw [← sub_eq_add_neg, norm_neg] at h2
    linarith
  have hT1 := hP.norm_sum_smul_sq_le_ite x (fun p ↦ v μ x - (V (lam p y) - lam p x))
    (fun p ↦ NB p x μ) fun p h ↦ hNB1 p x μ h
  set B := β * (layerScale L k Ω x)⁻¹ with hB
  have hB0 : 0 ≤ B := mul_nonneg hP.beta_nonneg (inv_nonneg.2 (hℓ0 x).le)
  have hT2 : ‖∑ p, (χ p y - χ p x) • V (lam p y - lam r y)‖ ^ 2 ≤ B ^ 2 * N := by
    refine (Multiscale.norm_sum_smul_sq_le univ _ _).trans ?_
    have hsumΔ := hP.sum_abs_sub_le x μ
    have hcovy : ∀ p, χ p y - χ p x ≠ 0 → Cov p (layerCorner L k Ω y) := fun p hp ↦ by
      by_cases hx : χ p x = 0
      · have : χ p y ≠ 0 := fun h ↦ hp (by rw [h, hx, sub_self])
        exact (hP.cov p y this).1
      · exact (hP.cov p x hx).2 μ
    have h2 : ∑ p, |χ p y - χ p x| * ‖V (lam p y - lam r y)‖ ^ 2 ≤ B * N := by
      rw [hN, mul_sum]
      refine sum_le_sum fun p _ ↦ ?_
      rw [hV, Unitary.norm_map]
      by_cases hp : χ p y - χ p x = 0
      · rw [hp, abs_zero, zero_mul]; split_ifs <;> positivity
      · rw [ite_eq_left (hcovy p hp)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (single_le_sum (fun q _ ↦ abs_nonneg (χ q y - χ q x)) (mem_univ p)).trans hsumΔ
    calc _ ≤ B * (B * N) := mul_le_mul hsumΔ h2 (sum_nonneg fun _ _ ↦ by positivity) hB0
      _ = B ^ 2 * N := by ring
  have hscale : (layerScale L k Ω x ^ 2)⁻¹ * B ^ 2 ≤
      β ^ 2 * (L : ℝ) ^ 4 * (layerScale L k Ω y ^ 4)⁻¹ := by
    have hsc := layerScale_le_mul hgeom.one_le (hadj x μ)
    have hx0 := hℓ0 x
    have hy0 := hℓ0 y
    have h4 : layerScale L k Ω y ^ 4 ≤ (L : ℝ) ^ 4 * layerScale L k Ω x ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hy0.le hsc 4
    rw [hB, mul_pow, inv_pow]
    have e : (layerScale L k Ω x ^ 2)⁻¹ * (β ^ 2 * (layerScale L k Ω x ^ 2)⁻¹) =
        β ^ 2 * (layerScale L k Ω x ^ 4)⁻¹ := by
      field_simp
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [hident]
  refine (mul_le_mul_of_nonneg_left (hn3 _ _ _) hw0).trans ?_
  have h1 : (layerScale L k Ω x ^ 2)⁻¹ * ‖∑ p, χ p x • (v μ x - (V (lam p y) - lam p x))‖ ^ 2 ≤
      ∑ p, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖v μ x - (V (lam p y) - lam p x)‖ ^ 2 else 0) := by
    refine (mul_le_mul_of_nonneg_left hT1 hw0).trans (le_of_eq ?_)
    rw [mul_sum]
    exact sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  have h2 : (layerScale L k Ω x ^ 2)⁻¹ * ‖∑ p, (χ p y - χ p x) • V (lam p y - lam r y)‖ ^ 2 ≤
      β ^ 2 * (L : ℝ) ^ 4 * ((layerScale L k Ω y ^ 4)⁻¹ * N) := by
    calc _ ≤ (layerScale L k Ω x ^ 2)⁻¹ * (B ^ 2 * N) := mul_le_mul_of_nonneg_left hT2 hw0
      _ = ((layerScale L k Ω x ^ 2)⁻¹ * B ^ 2) * N := by ring
      _ ≤ (β ^ 2 * (L : ℝ) ^ 4 * (layerScale L k Ω y ^ 4)⁻¹) * N :=
          mul_le_mul_of_nonneg_right hscale hN0
      _ = _ := by ring
  nlinarith [h1, h2]

/-- **The summed pointwise bound of the covariant glued error**, for `Λ = ∑_p χ_p λ_p - Q`. -/
theorem IsPatchCover.sum_div_norm_sub_covariantGrad_sq_le {lamF : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β lamF Cov m) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : ι → (ι → ZMod n) → 𝔼)
    (lam : π → (ι → ZMod n) → 𝔼) (Q : (ι → ZMod n) → 𝔼) (NB : π → (ι → ZMod n) → ι → Prop)
    [∀ p x μ, Decidable (NB p x μ)] (hNB1 : ∀ p x μ, χ p x ≠ 0 → NB p x μ) :
    ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        (∑ p, χ p (x + Pi.single μ 1) • lam p (x + Pi.single μ 1) - Q (x + Pi.single μ 1)) -
          (∑ p, χ p x • lam p x - Q x))‖ ^ 2 ≤
      4 * ∑ p, ∑ μ, ∑ x, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2 else 0) +
      4 * (β ^ 2 * (L : ℝ) ^ 4) * (Fintype.card ι * ∑ y, (layerScale L k Ω y ^ 4)⁻¹ *
          ∑ p, (if Cov p (layerCorner L k Ω y) then
            ‖lam p y - lam (hP.ref (layerCorner L k Ω y)) y‖ ^ 2 else 0)) +
      2 * ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (Q (x + Pi.single μ 1)) - Q x‖ ^ 2 := by
  have htr : ∀ μ : ι, ∑ x, (layerScale L k Ω (x + Pi.single μ 1) ^ 4)⁻¹ *
      ∑ p, (if Cov p (layerCorner L k Ω (x + Pi.single μ 1)) then
        ‖lam p (x + Pi.single μ 1) - lam (hP.ref (layerCorner L k Ω (x + Pi.single μ 1)))
          (x + Pi.single μ 1)‖ ^ 2 else 0) =
      ∑ y, (layerScale L k Ω y ^ 4)⁻¹ * ∑ p, (if Cov p (layerCorner L k Ω y) then
        ‖lam p y - lam (hP.ref (layerCorner L k Ω y)) y‖ ^ 2 else 0) := fun μ ↦
    sum_comp_add_right (Pi.single μ 1) (fun y ↦ (layerScale L k Ω y ^ 4)⁻¹ * ∑ p,
      (if Cov p (layerCorner L k Ω y) then
        ‖lam p y - lam (hP.ref (layerCorner L k Ω y)) y‖ ^ 2 else 0))
  have e1 : ∑ μ, ∑ x, ∑ p, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
      ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2 else 0) =
      ∑ p, ∑ μ, ∑ x, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
          else 0) := by
    calc _ = ∑ μ, ∑ p, ∑ x, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
            else 0) := sum_congr rfl fun μ _ ↦ sum_comm
      _ = _ := sum_comm
  refine (sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hP.norm_sub_covariantGrad_sq_le hgeom hadj
    U v lam Q NB hNB1 x μ (hP.ref (layerCorner L k Ω (x + Pi.single μ 1)))).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum, e1, htr, sum_const, card_univ, nsmul_eq_mul]

/-- `IsPatchCover.sum_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero` from the plaquettes
within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 2 d`. -/
theorem IsPatchCover.sum_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero_of_near
    (hgeom : IsMultiscaleGeometry L k Ω) (hn : L ^ k < n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    {lam : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β (fun p x ↦
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x)) Cov m)
    (v : ι → (ι → ZMod n) → 𝔼) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ∑ p, (if Cov p c then ‖lam p x - lam (hP.ref c) x‖ ^ 2 else 0) ≤
      8 * Fintype.card ι * layerScale L k Ω c ^ 2 * ∑ p, (if Cov p c then
        (∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
            else 0) +
        ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (hP.ref c) (x + Pi.single μ 1)) -
            lam (hP.ref c) x)‖ ^ 2 else 0)) else 0) := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases hp : Cov p c
  · rw [ite_eq_left hp, sum_congr rfl fun x _ ↦ ite_eq_left hp]
    exact sum_norm_sub_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho ho' hsep hϱ hκ₀ hrP
      hU hsmall hc v (lam p) (lam (hP.ref c)) (hP.sum_lam p c hc hp)
      (hP.sum_lam (hP.ref c) c hc (hP.ref_cov hc))
  · rw [ite_eq_right hp, mul_zero]
    exact le_of_eq (sum_eq_zero fun x _ ↦ ite_eq_right hp)

/-- **The differences of the local fields on a covered cell** (covariant): for a cover of the
framed fields `T λ_p` and the reference patch `r` of the cell of `c`,
`∑_{cell c} ∑_{p covers c} ‖λ_p - λ_r‖² ≤ 8 d ℓ(c)² ∑_{p covers c} (E_c(λ_p) + E_c(λ_r))`,
`E_c(f)` the covariant error of `f` on the bonds inside the cell. The hypothesis on the background
has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem IsPatchCover.sum_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero
    (hgeom : IsMultiscaleGeometry L k Ω) (hn : L ^ k < n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    {lam : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β (fun p x ↦
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x)) Cov m)
    (v : ι → (ι → ZMod n) → 𝔼) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ∑ p, (if Cov p c then ‖lam p x - lam (hP.ref c) x‖ ^ 2 else 0) ≤
      8 * Fintype.card ι * layerScale L k Ω c ^ 2 * ∑ p, (if Cov p c then
        (∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
            else 0) +
        ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (hP.ref c) (x + Pi.single μ 1)) -
            lam (hP.ref c) x)‖ ^ 2 else 0)) else 0) :=
  hP.sum_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho ho' hsep hϱ
    hκ₀ le_rfl (fun p _ ↦ hU p) hsmall v hc

/-- `IsPatchCover.sum_div_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero` from the plaquettes
within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 2 d`. -/
theorem IsPatchCover.sum_div_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero_of_near
    (hgeom : IsMultiscaleGeometry L k Ω) (hn : L ^ k < n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    {lam : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β (fun p x ↦
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x)) Cov m)
    (v : ι → (ι → ZMod n) → 𝔼) :
    ∑ y, (layerScale L k Ω y ^ 4)⁻¹ * ∑ p, (if Cov p (layerCorner L k Ω y) then
        ‖lam p y - lam (hP.ref (layerCorner L k Ω y)) y‖ ^ 2 else 0) ≤
      8 * Fintype.card ι * ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c),
        (layerScale L k Ω c ^ 2)⁻¹ * ∑ p, (if Cov p c then
          (∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
            ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
              else 0) +
          ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
            ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (hP.ref c) (x + Pi.single μ 1)) -
              lam (hP.ref c) x)‖ ^ 2 else 0)) else 0) := by
  have hL : 0 < L := hgeom.one_le
  have hcorner : ∀ x, layerCorner L k Ω (layerCorner L k Ω x) = layerCorner L k Ω x :=
    layerCorner_layerCorner hL hgeom.nested hgeom.block
  rw [← sum_fiberwise_of_maps_to (s := univ)
    (t := univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c)) (g := layerCorner L k Ω)
    (fun y _ ↦ mem_filter.2 ⟨mem_univ _, hcorner y⟩), mul_sum]
  refine sum_le_sum fun c hc ↦ ?_
  have hc' := (mem_filter.1 hc).2
  have hc4 := layerScale_pos (k := k) (Ω := Ω) hL c
  calc ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = c), (layerScale L k Ω y ^ 4)⁻¹ *
        ∑ p, (if Cov p (layerCorner L k Ω y) then
          ‖lam p y - lam (hP.ref (layerCorner L k Ω y)) y‖ ^ 2 else 0)
      = (layerScale L k Ω c ^ 4)⁻¹ * ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = c),
          ∑ p, (if Cov p c then ‖lam p y - lam (hP.ref c) y‖ ^ 2 else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun y hy ↦ ?_
        have hyc := (mem_filter.1 hy).2
        rw [← layerScale_layerCorner hgeom y, hyc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (hP.sum_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero_of_near
          hgeom hn ho ho' hsep hϱ hκ₀ hrP hU hsmall v hc') (by positivity)
    _ = _ := by field_simp

/-- **The differences of the local fields, summed over the sites** (covariant):
`∑_y ℓ(y)⁻⁴ ∑_{p covers the cell of y} ‖λ_p y - λ_r y‖² ≤
8 d ∑_c ℓ(c)⁻² ∑_{p covers c} (E_c(λ_p) + E_c(λ_r))`. The hypothesis on the background has the
compiled non-flat instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem IsPatchCover.sum_div_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero
    (hgeom : IsMultiscaleGeometry L k Ω) (hn : L ^ k < n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    {lam : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β (fun p x ↦
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x)) Cov m)
    (v : ι → (ι → ZMod n) → 𝔼) :
    ∑ y, (layerScale L k Ω y ^ 4)⁻¹ * ∑ p, (if Cov p (layerCorner L k Ω y) then
        ‖lam p y - lam (hP.ref (layerCorner L k Ω y)) y‖ ^ 2 else 0) ≤
      8 * Fintype.card ι * ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c),
        (layerScale L k Ω c ^ 2)⁻¹ * ∑ p, (if Cov p c then
          (∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
            ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
              else 0) +
          ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
            ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (hP.ref c) (x + Pi.single μ 1)) -
              lam (hP.ref c) x)‖ ^ 2 else 0)) else 0) :=
  hP.sum_div_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho ho' hsep
    hϱ hκ₀ le_rfl (fun p _ ↦ hU p) hsmall v

/-- `IsPatchCover.div_norm_sum_cell_layerTransport_sq_le` from the plaquettes within `rP ℓ(y)` of a
site `y` of positive layer, `rP ≥ 2 d`. -/
theorem IsPatchCover.div_norm_sum_cell_layerTransport_sq_le_of_near
    (hgeom : IsMultiscaleGeometry L k Ω) (hn : L ^ k < n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    {lam : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β (fun p x ↦
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x)) Cov m)
    (v : ι → (ι → ZMod n) → 𝔼) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ *
        ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ∑ p, χ p x •
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x)‖ ^ 2 ≤
      8 * Fintype.card ι * ((layerScale L k Ω c ^ 2)⁻¹ * ∑ p, (if Cov p c then
        (∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
            else 0) +
        ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (hP.ref c) (x + Pi.single μ 1)) -
            lam (hP.ref c) x)‖ ^ 2 else 0)) else 0)) := by
  have hL : 0 < L := hgeom.one_le
  have hc4 := layerScale_pos (k := k) (Ω := Ω) hL c
  set F := univ.filter (fun x ↦ layerCorner L k Ω x = c) with hF
  have hLn : L ^ layer k Ω c ∣ n := (pow_dvd_pow L (layer_le k Ω c)).trans hgeom.pow_dvd
  have hcard : (F.card : ℝ) = layerScale L k Ω c ^ Fintype.card ι := by
    rw [hF, filter_layerCorner_eq hgeom hc]
    have h := card_filter_blockCorner_eq (ι := ι) hL hLn c
    rw [show blockCorner L (layer k Ω c) c = c from hc] at h
    rw [h, layerScale]
    push_cast
    ring
  set G : π → (ι → ZMod n) → 𝔼 := fun p x ↦
    ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x) with hG
  have hgc : ∑ x ∈ F, ∑ p, χ p x • G p x = ∑ x ∈ F, ∑ p, χ p x • (G p x - G (hP.ref c) x) := by
    have h0 : ∑ x ∈ F, ∑ p, χ p x • G (hP.ref c) x = 0 := by
      rw [← hP.sum_lam (hP.ref c) c hc (hP.ref_cov hc)]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_smul, hP.sum_eq_one, one_smul]
    simp only [smul_sub, sum_sub_distrib, h0, sub_zero]
  have hGn : ∀ p q x, ‖G p x - G q x‖ = ‖lam p x - lam q x‖ := fun p q x ↦ by
    simp only [hG]
    rw [← map_sub, Unitary.norm_map]
  have hconv : ∀ x ∈ F, ‖∑ p, χ p x • (G p x - G (hP.ref c) x)‖ ^ 2 ≤
      ∑ p, if Cov p c then ‖lam p x - lam (hP.ref c) x‖ ^ 2 else 0 := by
    intro x hx
    have hxc := (mem_filter.1 hx).2
    refine (hP.norm_sum_smul_sq_le_ite x _ (fun p ↦ Cov p c) fun p h0 ↦ ?_).trans
      (le_of_eq (sum_congr rfl fun p _ ↦ by rw [hGn]))
    have hcp := (hP.cov p x h0).1
    rwa [hxc] at hcp
  have hgM : ‖∑ x ∈ F, ∑ p, χ p x • G p x‖ ^ 2 ≤ layerScale L k Ω c ^ Fintype.card ι *
      ∑ x ∈ F, ∑ p, (if Cov p c then ‖lam p x - lam (hP.ref c) x‖ ^ 2 else 0) := by
    rw [hgc, ← hcard]
    calc ‖∑ x ∈ F, ∑ p, χ p x • (G p x - G (hP.ref c) x)‖ ^ 2
        ≤ (∑ x ∈ F, ‖∑ p, χ p x • (G p x - G (hP.ref c) x)‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ #F * ∑ x ∈ F, ‖∑ p, χ p x • (G p x - G (hP.ref c) x)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
          gcongr with x hx
          exact hconv x hx
  have hMbd := hP.sum_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho ho'
    hsep hϱ hκ₀ hrP hU hsmall v hc
  calc (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ * ‖∑ x ∈ F, ∑ p, χ p x • G p x‖ ^ 2
      ≤ (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ * (layerScale L k Ω c ^ Fintype.card ι *
          (8 * Fintype.card ι * layerScale L k Ω c ^ 2 * ∑ p, (if Cov p c then
            (∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧
                layerCorner L k Ω (x + Pi.single μ 1) = c then
              ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
                else 0) +
            ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧
                layerCorner L k Ω (x + Pi.single μ 1) = c then
              ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (hP.ref c) (x + Pi.single μ 1)) -
                lam (hP.ref c) x)‖ ^ 2 else 0)) else 0))) := by
        refine mul_le_mul_of_nonneg_left (hgM.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hMbd (by positivity)
    _ = _ := by
        rw [pow_add]
        field_simp

/-- **The framed cell sums of the glued field** are differences of local fields: for a corner `c`,
`ℓ(c)^{-d-4} ‖∑_{cell c} T(x) ∑_p χ_p(x) λ_p(x)‖² ≤
8 d ℓ(c)⁻² ∑_{p covers c} (E_c(λ_p) + E_c(λ_r))`. The hypothesis on the background has the
compiled non-flat instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem IsPatchCover.div_norm_sum_cell_layerTransport_sq_le
    (hgeom : IsMultiscaleGeometry L k Ω) (hn : L ^ k < n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    {lam : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β (fun p x ↦
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x)) Cov m)
    (v : ι → (ι → ZMod n) → 𝔼) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ *
        ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ∑ p, χ p x •
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x)‖ ^ 2 ≤
      8 * Fintype.card ι * ((layerScale L k Ω c ^ 2)⁻¹ * ∑ p, (if Cov p c then
        (∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
            else 0) +
        ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (hP.ref c) (x + Pi.single μ 1)) -
            lam (hP.ref c) x)‖ ^ 2 else 0)) else 0)) :=
  hP.div_norm_sum_cell_layerTransport_sq_le_of_near hgeom hn ho ho' hsep hϱ hκ₀ le_rfl
    (fun p _ ↦ hU p) hsmall v hc

/-- The arithmetic of the covariant gluing constant `12 · layerGlueConst d L β m`. -/
theorem le_twelve_mul_layerGlueConst_mul {d L m : ℕ} {β κ₀ S Z D G Y : ℝ} (hL : 1 ≤ L)
    (hS : 0 ≤ S) (hZ0 : 0 ≤ Z) (hsmall : 2 * (d : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (hD : D ≤ 8 * d * Z) (hG : G ≤ 8 * d * Z)
    (hY : Y ≤ 4 * d * 36 ^ d * (2 * (L : ℝ) ^ 2 + (d * (L : ℝ) ^ 2 * κ₀) ^ 2) * G)
    (hZS : Z ≤ (1 + m) * S) :
    4 * S + 4 * (β ^ 2 * (L : ℝ) ^ 4) * (d * D) + 2 * Y ≤ 12 * layerGlueConst d L β m * S := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hk : (d * (L : ℝ) ^ 2 * κ₀) ^ 2 ≤ (L : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h
      have h24 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
      have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
      have hLκ : 0 ≤ (L : ℝ) ^ 4 * κ₀ ^ 2 := by positivity
      have e : (d * (L : ℝ) ^ 2 * κ₀) ^ 2 = (d : ℝ) ^ 2 * ((L : ℝ) ^ 4 * κ₀ ^ 2) := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right h24 hLκ]
  have h1 : 4 * (β ^ 2 * (L : ℝ) ^ 4) * (d * D) ≤ 32 * d ^ 2 * β ^ 2 * (L : ℝ) ^ 4 * Z := by
    calc 4 * (β ^ 2 * (L : ℝ) ^ 4) * (d * D) = (4 * (β ^ 2 * (L : ℝ) ^ 4) * d) * D := by ring
      _ ≤ (4 * (β ^ 2 * (L : ℝ) ^ 4) * d) * (8 * d * Z) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 32 * d ^ 2 * β ^ 2 * (L : ℝ) ^ 4 * Z := by ring
  have hc0 : 0 ≤ 4 * d * 36 ^ d * (2 * (L : ℝ) ^ 2 + (d * (L : ℝ) ^ 2 * κ₀) ^ 2) := by
    positivity
  have hc3 : 4 * d * 36 ^ d * (2 * (L : ℝ) ^ 2 + (d * (L : ℝ) ^ 2 * κ₀) ^ 2) ≤
      4 * d * 36 ^ d * (3 * (L : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : Y ≤ 96 * d ^ 2 * 36 ^ d * (L : ℝ) ^ 2 * Z := by
    calc Y ≤ 4 * d * 36 ^ d * (2 * (L : ℝ) ^ 2 + (d * (L : ℝ) ^ 2 * κ₀) ^ 2) * (8 * d * Z) :=
          hY.trans (mul_le_mul_of_nonneg_left hG hc0)
      _ ≤ 4 * d * 36 ^ d * (3 * (L : ℝ) ^ 2) * (8 * d * Z) :=
          mul_le_mul_of_nonneg_right hc3 (by positivity)
      _ = 96 * d ^ 2 * 36 ^ d * (L : ℝ) ^ 2 * Z := by ring
  have h3 : 32 * d ^ 2 * β ^ 2 * (L : ℝ) ^ 4 * Z ≤
      32 * d ^ 2 * β ^ 2 * (L : ℝ) ^ 4 * ((1 + m) * S) :=
    mul_le_mul_of_nonneg_left hZS (by positivity)
  have h4 : 96 * d ^ 2 * 36 ^ d * (L : ℝ) ^ 2 * Z ≤
      96 * d ^ 2 * 36 ^ d * (L : ℝ) ^ 2 * ((1 + m) * S) :=
    mul_le_mul_of_nonneg_left hZS (by positivity)
  have h5 : 0 ≤ (d : ℝ) ^ 2 * β ^ 2 * (L : ℝ) ^ 4 * ((1 + m) * S) := by positivity
  have h6 : 0 ≤ (d : ℝ) ^ 2 * 36 ^ d * (L : ℝ) ^ 2 * ((1 + m) * S) := by positivity
  simp only [layerGlueConst]
  nlinarith [h1, h2, h3, h4, h5, h6]

/-- `IsPatchCover.exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le` from
the plaquettes within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 2 d`. -/
theorem
    IsPatchCover.exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le_of_near
    (hgeom : IsMultiscaleGeometry L k Ω) (hn : L ^ k < n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {lam : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β (fun p x ↦
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x)) Cov m)
    (v : ι → (ι → ZMod n) → 𝔼) (NB : π → (ι → ZMod n) → ι → Prop)
    [∀ p x μ, Decidable (NB p x μ)] (hNB1 : ∀ p x μ, χ p x ≠ 0 → NB p x μ)
    (hNB2 : ∀ p c x μ, layerCorner L k Ω c = c → Cov p c → layerCorner L k Ω x = c →
      layerCorner L k Ω (x + Pi.single μ 1) = c → NB p x μ) :
    ∃ Λ : (ι → ZMod n) → 𝔼,
      (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (Λ x) = 0) ∧
      ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (Λ (x + Pi.single μ 1)) - Λ x)‖ ^ 2 ≤
        12 * layerGlueConst (Fintype.card ι) L β m * ∑ p, ∑ μ, ∑ x, (if NB p x μ then
          (layerScale L k Ω x ^ 2)⁻¹ *
            ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
            else 0) := by
  have hL : 0 < L := hgeom.one_le
  obtain ⟨g, hg⟩ : ∃ g : (ι → ZMod n) → 𝔼, ∀ c, g c = if layerCorner L k Ω c = c then
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ∑ p, χ p x •
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x) else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have hg0 : ∀ c, layerCorner L k Ω c ≠ c → g c = 0 := fun c hc ↦ (hg c).trans (ite_eq_right hc)
  refine ⟨fun z ↦ ∑ p, χ p z • lam p z - (((layerTransport o L k Ω U z)⁻¹ :
    unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (layerProfileCorrector L k Ω g z), fun c hc ↦ ?_, ?_⟩
  · have hx : ∀ x, ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (∑ p, χ p x • lam p x - (((layerTransport o L k Ω U x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (layerProfileCorrector L k Ω g x)) =
        ∑ p, χ p x • ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (lam p x) - layerProfileCorrector L k Ω g x := fun x ↦ by
      rw [map_sub, coe_unitary_apply_inv_apply, map_sum]
      congr 1
      exact sum_congr rfl fun p _ ↦ LinearMapClass.map_smul_of_tower _ _ _
    simp only [hx, sum_sub_distrib]
    rw [sum_layerCorner_layerProfileCorrector hgeom hg0 hc, hg c, ite_eq_left hc, sub_self]
  · have hS0 : 0 ≤ ∑ p, ∑ μ, ∑ x, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
          else 0) := by
      positivity
    have hpt := hP.sum_div_norm_sub_covariantGrad_sq_le hgeom hadj U v lam
      (fun z ↦ (((layerTransport o L k Ω U z)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (layerProfileCorrector L k Ω g z)) NB hNB1
    have hD := hP.sum_div_sum_norm_sub_ref_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho
      ho' hsep hϱ hκ₀ hrP hU hsmall v
    have hZ := hP.sum_mul_sum_ite_add_ref_le (fun c ↦ (layerScale L k Ω c ^ 2)⁻¹)
      (fun c ↦ by have := layerScale_pos (k := k) (Ω := Ω) hL c; positivity)
      (fun p c ↦ ∑ μ, ∑ x,
        (if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
            else 0))
      (fun p c ↦ by beta_reduce; positivity)
      (fun p ↦ ∑ μ, ∑ x, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2 else 0))
      (fun p ↦ sum_ite_div_covariantCellError_le hgeom U v (lam p) (Cov p) (NB p)
        (fun c x μ hc hcp hx hx' ↦ hNB2 p c x μ hc hcp hx hx'))
    have hcorr := sum_sum_div_norm_covariantCorrector_sub_sq_le_of_near hgeom hn ho ho' hsep hϱ
      hκ₀ hrP hU hadj hg0
    have hG : ∑ c, (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ * ‖g c‖ ^ 2 ≤
        8 * Fintype.card ι * ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c),
          (layerScale L k Ω c ^ 2)⁻¹ * ∑ p, (if Cov p c then
            (∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧
                layerCorner L k Ω (x + Pi.single μ 1) = c then
              ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
                else 0) +
            ∑ μ, ∑ x, (if layerCorner L k Ω x = c ∧
                layerCorner L k Ω (x + Pi.single μ 1) = c then
              ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (hP.ref c) (x + Pi.single μ 1)) -
                lam (hP.ref c) x)‖ ^ 2 else 0)) else 0) := by
      rw [← sum_subset (subset_univ (univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c))
        fun c _ hc ↦ by
          rw [hg0 c (fun h ↦ hc (mem_filter.2 ⟨mem_univ _, h⟩)), norm_zero]; simp, mul_sum]
      refine sum_le_sum fun c hc ↦ ?_
      have hc' := (mem_filter.1 hc).2
      rw [hg c, ite_eq_left hc']
      exact hP.div_norm_sum_cell_layerTransport_sq_le_of_near hgeom hn ho ho' hsep hϱ hκ₀ hrP hU
        hsmall v hc'
    beta_reduce at hpt hZ
    refine hpt.trans ?_
    exact le_twelve_mul_layerGlueConst_mul hgeom.one_le hS0 (by positivity) hsmall hD hG hcorr hZ

/-- **The covariant gluing of local gauge functions across the layers** (the covariant model of
the averages, weaker than CMP 99 (3.19) in the object). On a geometry with `L^k < n` separated by
`ϱ ≥ 4 d L` whose layers jump by at most one along a bond, at a gauge field with
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and `2 d⁴ L⁴ κ₀² ≤ 1/2`, for a cover of the cells by patches of the
framed fields `T λ_p` (total variation `β / ℓ`; the covariant cell sums of `λ_p` vanish on the
cells it covers), there is `Λ` with vanishing covariant sums on every cell and
`∑_{μ, x} ℓ(x)⁻² ‖v - D_U Λ‖² ≤ 12 K ∑_p ∑_{near bonds of p} ℓ(x)⁻² ‖v - D_U λ_p‖²`,
`K = layerGlueConst d L β m`, `D_U f(x, μ) = U(x, μ) f(x + e_μ) - f(x)`. No constant depends on
the colour space. The hypothesis on the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem IsPatchCover.exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le
    (hgeom : IsMultiscaleGeometry L k Ω) (hn : L ^ k < n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {lam : π → (ι → ZMod n) → 𝔼}
    (hP : IsPatchCover L k Ω χ β (fun p x ↦
      ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x)) Cov m)
    (v : ι → (ι → ZMod n) → 𝔼) (NB : π → (ι → ZMod n) → ι → Prop)
    [∀ p x μ, Decidable (NB p x μ)] (hNB1 : ∀ p x μ, χ p x ≠ 0 → NB p x μ)
    (hNB2 : ∀ p c x μ, layerCorner L k Ω c = c → Cov p c → layerCorner L k Ω x = c →
      layerCorner L k Ω (x + Pi.single μ 1) = c → NB p x μ) :
    ∃ Λ : (ι → ZMod n) → 𝔼,
      (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (Λ x) = 0) ∧
      ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (Λ (x + Pi.single μ 1)) - Λ x)‖ ^ 2 ≤
        12 * layerGlueConst (Fintype.card ι) L β m * ∑ p, ∑ μ, ∑ x, (if NB p x μ then
          (layerScale L k Ω x ^ 2)⁻¹ *
            ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2
            else 0) :=
  hP.exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le_of_near hgeom hn
    ho ho' hsep hϱ hκ₀ le_rfl (fun p _ ↦ hU p) hsmall hadj v NB hNB1 hNB2

end Cover

end LatticeGauge.Multiscale
