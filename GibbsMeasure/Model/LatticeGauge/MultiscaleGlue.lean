/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleProfile

/-!
# The gluing of local potentials across the layers

On the torus `(ℤ/n)^ι` with a multiscale geometry whose layers jump by at most one along a bond,
let `χ_p` be a partition of unity indexed by patches `p` (`χ_p ≥ 0`, `∑_p χ_p = 1`, total
variation `∑_p |∇_μ χ_p (x)| ≤ β / ℓ(x)`), and `λ_p` local fields: each patch covers (`Cov p c`)
the cells of the sites where `χ_p ≠ 0` and of their forward neighbours, and `λ_p` has vanishing
sums on the cells it covers; at most `m` patches cover a cell. Then
(`exists_sum_layer_eq_zero_and_sum_div_norm_sub_grad_sq_le_of_patches`) there is a field `Λ` with
vanishing sums on every cell and

  `∑_{μ, x} ℓ(x)^{-2} ‖A μ x - ∇_μ Λ x‖² ≤ K ∑_p ∑_{near bonds of p} ℓ(x)^{-2} ‖A - ∇ λ_p‖²`,

`K = layerGlueConst d L β m`: `Λ = ∑_p χ_p λ_p - P g`, `g` the cell sums of `∑_p χ_p λ_p` and
`P` the profile corrector of the cells (`layerProfileCorrector`). The error splits into the
convex combination of the local errors, the gradients of the bumps against the differences of
two local fields on a cell (cell Poincaré, `sum_norm_sub_sq_le_cellError`), and the corrector,
whose cell sums are differences of local fields again. This is the multiscale form of
`exists_sum_block_eq_zero_and_sum_norm_sub_grad_sq_le` (one level), for the slice of the
multiscale `1`-form coercivity of T. Bałaban, CMP 99 (1985), 389, Thm 3.3 (flat).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The constant of the multiscale gluing: `4 (1 + (1 + m) d² (β² L⁴ + 4 L² 36^d))`. -/
noncomputable def layerGlueConst (d L : ℕ) (β : ℝ) (m : ℕ) : ℝ :=
  4 * (1 + (1 + m) * d ^ 2 * (β ^ 2 * L ^ 4 + 4 * L ^ 2 * 36 ^ d))

omit [InnerProductSpace ℝ E] in
/-- **The cell errors of a patch are part of its error on its near bonds.** -/
theorem sum_ite_div_cellError_le (hgeom : IsMultiscaleGeometry L k Ω)
    (A : ι → (ι → ZMod n) → E) (f : (ι → ZMod n) → E) (Cov : (ι → ZMod n) → Prop)
    [DecidablePred Cov] (NB : (ι → ZMod n) → ι → Prop) [∀ x μ, Decidable (NB x μ)]
    (hNB : ∀ c x μ, layerCorner L k Ω c = c → Cov c → layerCorner L k Ω x = c →
      layerCorner L k Ω (x + Pi.single μ 1) = c → NB x μ) :
    ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c),
        (if Cov c then (layerScale L k Ω c ^ 2)⁻¹ * cellError L k Ω A c f else 0) ≤
      ∑ μ, ∑ x, (if NB x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖A μ x - (f (x + Pi.single μ 1) - f x)‖ ^ 2 else 0) := by
  have hL : 0 < L := hgeom.one_le
  set C := univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c) with hC
  have hcorner : ∀ x, layerCorner L k Ω (layerCorner L k Ω x) = layerCorner L k Ω x :=
    layerCorner_layerCorner hL hgeom.nested hgeom.block
  calc ∑ c ∈ C, (if Cov c then (layerScale L k Ω c ^ 2)⁻¹ * cellError L k Ω A c f else 0)
      = ∑ c ∈ C, ∑ μ, ∑ x, (if Cov c ∧ (layerCorner L k Ω x = c ∧
          layerCorner L k Ω (x + Pi.single μ 1) = c) then (layerScale L k Ω c ^ 2)⁻¹ *
            ‖A μ x - (f (x + Pi.single μ 1) - f x)‖ ^ 2 else 0) := by
        refine sum_congr rfl fun c _ ↦ ?_
        by_cases hc : Cov c
        · rw [ite_eq_left hc, cellError, mul_sum]
          refine sum_congr rfl fun μ _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          by_cases h : layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c
          · rw [ite_eq_left h, ite_eq_left ⟨hc, h⟩]
          · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.2), mul_zero]
        · rw [ite_eq_right hc]
          exact (sum_eq_zero fun μ _ ↦ sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hc h.1).symm
    _ = ∑ μ, ∑ x, ∑ c ∈ C, (if Cov c ∧ (layerCorner L k Ω x = c ∧
          layerCorner L k Ω (x + Pi.single μ 1) = c) then (layerScale L k Ω c ^ 2)⁻¹ *
            ‖A μ x - (f (x + Pi.single μ 1) - f x)‖ ^ 2 else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [sum_comm]
    _ ≤ _ := by
        refine sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ ?_
        have hxC : layerCorner L k Ω x ∈ C := mem_filter.2 ⟨mem_univ _, hcorner x⟩
        rw [sum_eq_single_of_mem (s := C) (layerCorner L k Ω x) hxC
          (fun c _ hc ↦ ite_eq_right fun h ↦ hc h.2.1.symm)]
        by_cases h : Cov (layerCorner L k Ω x) ∧ (layerCorner L k Ω x = layerCorner L k Ω x ∧
            layerCorner L k Ω (x + Pi.single μ 1) = layerCorner L k Ω x)
        · rw [ite_eq_left h, ite_eq_left (hNB _ x μ (hcorner x) h.1 rfl h.2.2),
            layerScale_layerCorner hgeom]
        · rw [ite_eq_right h]
          split_ifs <;> positivity


/-! ### Covers of the cells by patches -/

section Cover

variable {π : Type*} [Fintype π]

variable (L k Ω) in
/-- **A cover of the cells by patches**: a partition of unity `χ_p` of total variation `β / ℓ`
along the bonds, and local fields `λ_p` with vanishing sums on the cells they cover (`Cov p c`);
every site where `χ_p ≠ 0` and its forward neighbours lie in covered cells; at most `m` patches
cover a cell. -/
structure IsPatchCover (χ : π → (ι → ZMod n) → ℝ) (β : ℝ) (lam : π → (ι → ZMod n) → E)
    (Cov : π → (ι → ZMod n) → Prop) [∀ p c, Decidable (Cov p c)] (m : ℕ) : Prop where
  nonneg : ∀ p x, 0 ≤ χ p x
  sum_eq_one : ∀ x, ∑ p, χ p x = 1
  beta_nonneg : 0 ≤ β
  sum_abs_sub_le : ∀ x μ,
    ∑ p, |χ p (x + Pi.single μ 1) - χ p x| ≤ β * (layerScale L k Ω x)⁻¹
  cov : ∀ p x, χ p x ≠ 0 → Cov p (layerCorner L k Ω x) ∧
    ∀ μ, Cov p (layerCorner L k Ω (x + Pi.single μ 1))
  sum_lam : ∀ p c, layerCorner L k Ω c = c → Cov p c →
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), lam p x = 0
  card_le : ∀ c, (univ.filter fun p ↦ Cov p c).card ≤ m

variable {χ : π → (ι → ZMod n) → ℝ} {β : ℝ} {lam : π → (ι → ZMod n) → E}
  {Cov : π → (ι → ZMod n) → Prop} [∀ p c, Decidable (Cov p c)] {m : ℕ}

omit [InnerProductSpace ℝ E] in
theorem IsPatchCover.exists_ne_zero (hP : IsPatchCover L k Ω χ β lam Cov m) (x : ι → ZMod n) :
    ∃ p, χ p x ≠ 0 := by
  by_contra h
  push Not at h
  have := hP.sum_eq_one x
  rw [sum_eq_zero fun p _ ↦ h p] at this
  exact zero_ne_one this

/-- **The reference patch of a site**: a patch whose bump does not vanish there. -/
noncomputable def IsPatchCover.ref (hP : IsPatchCover L k Ω χ β lam Cov m) (x : ι → ZMod n) :
    π :=
  (hP.exists_ne_zero x).choose

omit [InnerProductSpace ℝ E] in
theorem IsPatchCover.ref_cov (hP : IsPatchCover L k Ω χ β lam Cov m) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) : Cov (hP.ref c) c := by
  have := (hP.cov (hP.ref c) c (hP.exists_ne_zero c).choose_spec).1
  rwa [hc] at this

omit [InnerProductSpace ℝ E] in
theorem IsPatchCover.le_one (hP : IsPatchCover L k Ω χ β lam Cov m) (p : π) (x : ι → ZMod n) :
    χ p x ≤ 1 := by
  rw [← hP.sum_eq_one x]
  exact single_le_sum (fun q _ ↦ hP.nonneg q x) (mem_univ p)

/-- **Convex combinations of the local fields**: `‖∑_p χ_p(x) v_p‖² ≤ ∑_{p, χ_p(x) ≠ 0} ‖v_p‖²`. -/
theorem IsPatchCover.norm_sum_smul_sq_le_ite (hP : IsPatchCover L k Ω χ β lam Cov m)
    (x : ι → ZMod n) (v : π → E) (q : π → Prop) [DecidablePred q] (hq : ∀ p, χ p x ≠ 0 → q p) :
    ‖∑ p, χ p x • v p‖ ^ 2 ≤ ∑ p, if q p then ‖v p‖ ^ 2 else 0 := by
  refine (Multiscale.norm_sum_smul_sq_le univ _ _).trans ?_
  have habs : ∑ p, |χ p x| = 1 := by
    rw [← hP.sum_eq_one x]; exact sum_congr rfl fun p _ ↦ abs_of_nonneg (hP.nonneg p x)
  rw [habs, one_mul]
  refine sum_le_sum fun p _ ↦ ?_
  rw [abs_of_nonneg (hP.nonneg p x)]
  by_cases h0 : χ p x = 0
  · rw [h0, zero_mul]; split_ifs <;> positivity
  · rw [ite_eq_left (hq p h0)]
    exact mul_le_of_le_one_left (by positivity) (hP.le_one p x)

variable (L k Ω) in
/-- The weighted error of a local field on the bonds inside a cell. -/
noncomputable def patchCellError (A : ι → (ι → ZMod n) → E) (f : (ι → ZMod n) → E)
    (c : ι → ZMod n) : ℝ :=
  (layerScale L k Ω c ^ 2)⁻¹ * cellError L k Ω A c f

omit [InnerProductSpace ℝ E] in
theorem patchCellError_nonneg (hgeom : IsMultiscaleGeometry L k Ω) (A : ι → (ι → ZMod n) → E)
    (f : (ι → ZMod n) → E) (c : ι → ZMod n) : 0 ≤ patchCellError L k Ω A f c :=
  mul_nonneg (by have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c; positivity)
    (cellError_nonneg _ _ _)

/-- **The pointwise bound of the glued error**: for `Λ = ∑_p χ_p λ_p - P`, any field `P`, and the
reference patch `r` of the cell of `x + e μ`, the weighted error on the bond is at most four times
the convex combination of the local errors, plus `4 β² L⁴ ℓ(x + e μ)^{-4}` times the differences
of the local fields at `x + e μ`, plus twice the gradient of `P`. -/
theorem IsPatchCover.norm_sub_grad_sq_le (hP : IsPatchCover L k Ω χ β lam Cov m)
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    (A : ι → (ι → ZMod n) → E) (P : (ι → ZMod n) → E) (NB : π → (ι → ZMod n) → ι → Prop)
    [∀ p x μ, Decidable (NB p x μ)] (hNB1 : ∀ p x μ, χ p x ≠ 0 → NB p x μ) (x : ι → ZMod n)
    (μ : ι) (r : π) :
    (layerScale L k Ω x ^ 2)⁻¹ * ‖A μ x - (((fun z ↦ ∑ p, χ p z • lam p z) - P)
        (x + Pi.single μ 1) - ((fun z ↦ ∑ p, χ p z • lam p z) - P) x)‖ ^ 2 ≤
      4 * ∑ p, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) +
      4 * (β ^ 2 * (L : ℝ) ^ 4) * ((layerScale L k Ω (x + Pi.single μ 1) ^ 4)⁻¹ *
        ∑ p, (if Cov p (layerCorner L k Ω (x + Pi.single μ 1)) then
          ‖lam p (x + Pi.single μ 1) - lam r (x + Pi.single μ 1)‖ ^ 2 else 0)) +
      2 * ((layerScale L k Ω x ^ 2)⁻¹ * ‖P (x + Pi.single μ 1) - P x‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hℓ0 : ∀ x, 0 < layerScale L k Ω x := layerScale_pos hL
  set y := x + Pi.single μ 1 with hy
  set N := ∑ p, (if Cov p (layerCorner L k Ω y) then ‖lam p y - lam r y‖ ^ 2 else 0) with hN
  have hN0 : 0 ≤ N := sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hw0 : 0 ≤ (layerScale L k Ω x ^ 2)⁻¹ := by have := hℓ0 x; positivity
  have hident : A μ x - (((fun z ↦ ∑ p, χ p z • lam p z) - P) y -
      ((fun z ↦ ∑ p, χ p z • lam p z) - P) x) =
      ((∑ p, χ p x • (A μ x - (lam p y - lam p x))) -
        ∑ p, (χ p y - χ p x) • (lam p y - lam r y)) + (P y - P x) := by
    have e1 : ∑ p, χ p x • A μ x = A μ x := by rw [← sum_smul, hP.sum_eq_one, one_smul]
    have e2 : ∑ p, χ p y • lam r y = ∑ p, χ p x • lam r y := by
      rw [← sum_smul, ← sum_smul, hP.sum_eq_one, hP.sum_eq_one]
    simp only [Pi.sub_apply, smul_sub, sub_smul, sum_sub_distrib, e1, e2]
    abel
  have hn3 : ∀ a b c : E, ‖a - b + c‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    intro a b c
    have h1 := norm_add_sq_le_two_mul (a - b) c
    have h2 := norm_add_sq_le_two_mul a (-b)
    rw [← sub_eq_add_neg, norm_neg] at h2
    linarith
  have hT1 := hP.norm_sum_smul_sq_le_ite x (fun p ↦ A μ x - (lam p y - lam p x)) (fun p ↦ NB p x μ)
    fun p h ↦ hNB1 p x μ h
  set B := β * (layerScale L k Ω x)⁻¹ with hB
  have hB0 : 0 ≤ B := mul_nonneg hP.beta_nonneg (inv_nonneg.2 (hℓ0 x).le)
  have hT2 : ‖∑ p, (χ p y - χ p x) • (lam p y - lam r y)‖ ^ 2 ≤ B ^ 2 * N := by
    refine (Multiscale.norm_sum_smul_sq_le univ _ _).trans ?_
    have hsumΔ := hP.sum_abs_sub_le x μ
    have hcovy : ∀ p, χ p y - χ p x ≠ 0 → Cov p (layerCorner L k Ω y) := fun p hp ↦ by
      by_cases hx : χ p x = 0
      · have : χ p y ≠ 0 := fun h ↦ hp (by rw [h, hx, sub_self])
        exact (hP.cov p y this).1
      · exact (hP.cov p x hx).2 μ
    have h2 : ∑ p, |χ p y - χ p x| * ‖lam p y - lam r y‖ ^ 2 ≤ B * N := by
      rw [hN, mul_sum]
      refine sum_le_sum fun p _ ↦ ?_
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
  have h1 : (layerScale L k Ω x ^ 2)⁻¹ * ‖∑ p, χ p x • (A μ x - (lam p y - lam p x))‖ ^ 2 ≤
      ∑ p, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖A μ x - (lam p y - lam p x)‖ ^ 2 else 0) := by
    refine (mul_le_mul_of_nonneg_left hT1 hw0).trans (le_of_eq ?_)
    rw [mul_sum]
    exact sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  have h2 : (layerScale L k Ω x ^ 2)⁻¹ * ‖∑ p, (χ p y - χ p x) • (lam p y - lam r y)‖ ^ 2 ≤
      β ^ 2 * (L : ℝ) ^ 4 * ((layerScale L k Ω y ^ 4)⁻¹ * N) := by
    calc _ ≤ (layerScale L k Ω x ^ 2)⁻¹ * (B ^ 2 * N) := mul_le_mul_of_nonneg_left hT2 hw0
      _ = ((layerScale L k Ω x ^ 2)⁻¹ * B ^ 2) * N := by ring
      _ ≤ (β ^ 2 * (L : ℝ) ^ 4 * (layerScale L k Ω y ^ 4)⁻¹) * N :=
          mul_le_mul_of_nonneg_right hscale hN0
      _ = _ := by ring
  nlinarith [h1, h2]

/-- **The cell Poincaré bound of the differences of local fields** on a covered cell:
`∑_{cell c} ∑_{p covers c} ‖λ_p - λ_r‖² ≤ d ℓ(c)⁴ ∑_{p covers c} (W_p(c) + W_r(c))`, `r` the
reference patch of `c` and `W_p(c) = ℓ(c)^{-2} cellError c λ_p`. -/
theorem IsPatchCover.sum_sum_norm_sub_ref_sq_le (hP : IsPatchCover L k Ω χ β lam Cov m)
    (hgeom : IsMultiscaleGeometry L k Ω) (A : ι → (ι → ZMod n) → E) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ∑ p, (if Cov p c then ‖lam p x - lam (hP.ref c) x‖ ^ 2 else 0) ≤
      Fintype.card ι * layerScale L k Ω c ^ 4 * ∑ p, (if Cov p c then
        patchCellError L k Ω A (lam p) c + patchCellError L k Ω A (lam (hP.ref c)) c else 0) := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases hp : Cov p c
  · rw [ite_eq_left hp, sum_congr rfl fun x _ ↦ ite_eq_left hp]
    refine (sum_norm_sub_sq_le_cellError hgeom A hc (hP.sum_lam p c hc hp)
      (hP.sum_lam (hP.ref c) c hc (hP.ref_cov hc))).trans (le_of_eq ?_)
    have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c
    simp only [patchCellError]
    field_simp
  · rw [ite_eq_right hp, mul_zero]
    exact le_of_eq (sum_eq_zero fun x _ ↦ ite_eq_right hp)


/-- **The cell sums of the glued field** are differences of local fields: for a corner `c`,
`ℓ(c)^{-d-4} ‖∑_{cell c} ∑_p χ_p λ_p‖² ≤ d ∑_{p covers c} (W_p(c) + W_r(c))`. -/
theorem IsPatchCover.div_norm_sum_cell_sq_le (hP : IsPatchCover L k Ω χ β lam Cov m)
    (hgeom : IsMultiscaleGeometry L k Ω) (A : ι → (ι → ZMod n) → E) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) :
    (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ *
        ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ∑ p, χ p x • lam p x‖ ^ 2 ≤
      Fintype.card ι * ∑ p, (if Cov p c then
        patchCellError L k Ω A (lam p) c + patchCellError L k Ω A (lam (hP.ref c)) c else 0) := by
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
  have hgc : ∑ x ∈ F, ∑ p, χ p x • lam p x =
      ∑ x ∈ F, ∑ p, χ p x • (lam p x - lam (hP.ref c) x) := by
    have h0 : ∑ x ∈ F, ∑ p, χ p x • lam (hP.ref c) x = 0 := by
      rw [← hP.sum_lam (hP.ref c) c hc (hP.ref_cov hc)]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_smul, hP.sum_eq_one, one_smul]
    simp only [smul_sub, sum_sub_distrib, h0, sub_zero]
  have hconv : ∀ x ∈ F, ‖∑ p, χ p x • (lam p x - lam (hP.ref c) x)‖ ^ 2 ≤
      ∑ p, if Cov p c then ‖lam p x - lam (hP.ref c) x‖ ^ 2 else 0 := by
    intro x hx
    have hxc := (mem_filter.1 hx).2
    refine hP.norm_sum_smul_sq_le_ite x _ (fun p ↦ Cov p c) fun p h0 ↦ ?_
    have hcp := (hP.cov p x h0).1
    rwa [hxc] at hcp
  have hgM : ‖∑ x ∈ F, ∑ p, χ p x • lam p x‖ ^ 2 ≤ layerScale L k Ω c ^ Fintype.card ι *
      ∑ x ∈ F, ∑ p, (if Cov p c then ‖lam p x - lam (hP.ref c) x‖ ^ 2 else 0) := by
    rw [hgc, ← hcard]
    calc ‖∑ x ∈ F, ∑ p, χ p x • (lam p x - lam (hP.ref c) x)‖ ^ 2
        ≤ (∑ x ∈ F, ‖∑ p, χ p x • (lam p x - lam (hP.ref c) x)‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ #F * ∑ x ∈ F, ‖∑ p, χ p x • (lam p x - lam (hP.ref c) x)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
          gcongr with x hx
          exact hconv x hx
  have hMbd := hP.sum_sum_norm_sub_ref_sq_le hgeom A hc
  calc (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ *
        ‖∑ x ∈ F, ∑ p, χ p x • lam p x‖ ^ 2
      ≤ (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ * (layerScale L k Ω c ^ Fintype.card ι *
          (Fintype.card ι * layerScale L k Ω c ^ 4 * ∑ p, (if Cov p c then
            patchCellError L k Ω A (lam p) c + patchCellError L k Ω A (lam (hP.ref c)) c
              else 0))) := by
        refine mul_le_mul_of_nonneg_left (hgM.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hMbd (by positivity)
    _ = _ := by
        rw [pow_add]
        field_simp

variable (L k Ω) in
/-- **The cover error**: `∑_{corners c} ∑_{p covers c} (W_p(c) + W_r(c))`, `r` the reference
patch of `c`. -/
noncomputable def IsPatchCover.coverError (hP : IsPatchCover L k Ω χ β lam Cov m)
    (A : ι → (ι → ZMod n) → E) : ℝ :=
  ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c), ∑ p, (if Cov p c then
    patchCellError L k Ω A (lam p) c + patchCellError L k Ω A (lam (hP.ref c)) c else 0)

/-- **The differences of the local fields, summed over the sites**:
`∑_y ℓ(y)^{-4} ∑_{p covers the cell of y} ‖λ_p y - λ_r y‖² ≤ d · coverError`. -/
theorem IsPatchCover.sum_div_sum_norm_sub_ref_sq_le (hP : IsPatchCover L k Ω χ β lam Cov m)
    (hgeom : IsMultiscaleGeometry L k Ω) (A : ι → (ι → ZMod n) → E) :
    ∑ y, (layerScale L k Ω y ^ 4)⁻¹ * ∑ p, (if Cov p (layerCorner L k Ω y) then
        ‖lam p y - lam (hP.ref (layerCorner L k Ω y)) y‖ ^ 2 else 0) ≤
      Fintype.card ι * hP.coverError L k Ω A := by
  have hL : 0 < L := hgeom.one_le
  have hcorner : ∀ x, layerCorner L k Ω (layerCorner L k Ω x) = layerCorner L k Ω x :=
    layerCorner_layerCorner hL hgeom.nested hgeom.block
  rw [← sum_fiberwise_of_maps_to (s := univ)
    (t := univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c)) (g := layerCorner L k Ω)
    (fun y _ ↦ mem_filter.2 ⟨mem_univ _, hcorner y⟩), IsPatchCover.coverError, mul_sum]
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
    _ ≤ (layerScale L k Ω c ^ 4)⁻¹ * (Fintype.card ι * layerScale L k Ω c ^ 4 *
          ∑ p, (if Cov p c then patchCellError L k Ω A (lam p) c +
            patchCellError L k Ω A (lam (hP.ref c)) c else 0)) :=
        mul_le_mul_of_nonneg_left (hP.sum_sum_norm_sub_ref_sq_le hgeom A hc') (by positivity)
    _ = _ := by field_simp

omit [InnerProductSpace ℝ E] in
/-- **The cover error is at most `1 + m` times the near errors of the patches.** -/
theorem IsPatchCover.coverError_le (hP : IsPatchCover L k Ω χ β lam Cov m)
    (hgeom : IsMultiscaleGeometry L k Ω) (A : ι → (ι → ZMod n) → E)
    (NB : π → (ι → ZMod n) → ι → Prop) [∀ p x μ, Decidable (NB p x μ)]
    (hNB2 : ∀ p c x μ, layerCorner L k Ω c = c → Cov p c → layerCorner L k Ω x = c →
      layerCorner L k Ω (x + Pi.single μ 1) = c → NB p x μ) :
    hP.coverError L k Ω A ≤ (1 + m) * ∑ p, ∑ μ, ∑ x, (if NB p x μ then
      (layerScale L k Ω x ^ 2)⁻¹ * ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) := by
  set C := univ.filter (fun c : ι → ZMod n ↦ layerCorner L k Ω c = c) with hC
  set W : π → (ι → ZMod n) → ℝ := fun p c ↦ patchCellError L k Ω A (lam p) c with hW
  have hW0 : ∀ p c, 0 ≤ W p c := fun p c ↦ patchCellError_nonneg hgeom A _ c
  set S := ∑ p, ∑ μ, ∑ x, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
    ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) with hS
  have hWA : ∀ p, ∑ c ∈ C, (if Cov p c then W p c else 0) ≤ ∑ μ, ∑ x, (if NB p x μ then
      (layerScale L k Ω x ^ 2)⁻¹ * ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2
        else 0) := fun p ↦
    sum_ite_div_cellError_le hgeom A (lam p) (Cov p) (NB p)
      (fun c x μ hc hcp hx hx' ↦ hNB2 p c x μ hc hcp hx hx')
  have h1 : ∑ c ∈ C, ∑ p, (if Cov p c then W p c else 0) ≤ S := by
    rw [sum_comm]
    exact sum_le_sum fun p _ ↦ hWA p
  have h2 : ∑ c ∈ C, ∑ p, (if Cov p c then W (hP.ref c) c else 0) ≤ m * S := by
    calc _ = ∑ c ∈ C, ((univ.filter fun p ↦ Cov p c).card : ℝ) * W (hP.ref c) c := by
          refine sum_congr rfl fun c _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ C, (m : ℝ) * W (hP.ref c) c := by
          refine sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right ?_ (hW0 _ _)
          exact_mod_cast hP.card_le c
      _ = m * ∑ c ∈ C, W (hP.ref c) c := by rw [mul_sum]
      _ ≤ m * ∑ c ∈ C, ∑ p, (if Cov p c then W p c else 0) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun c hc ↦ ?_) (Nat.cast_nonneg _)
          refine le_trans (le_of_eq ?_) (single_le_sum
            (f := fun p ↦ if Cov p c then W p c else 0)
            (fun p _ ↦ by split_ifs <;> [exact hW0 _ _; exact le_rfl]) (mem_univ (hP.ref c)))
          rw [ite_eq_left (hP.ref_cov (mem_filter.1 hc).2)]
      _ ≤ m * S := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  calc hP.coverError L k Ω A ≤ ∑ c ∈ C, ∑ p, ((if Cov p c then W p c else 0) +
        (if Cov p c then W (hP.ref c) c else 0)) := by
        refine sum_le_sum fun c _ ↦ sum_le_sum fun p _ ↦ ?_
        split_ifs <;> simp [hW]
    _ = ∑ c ∈ C, ∑ p, (if Cov p c then W p c else 0) +
        ∑ c ∈ C, ∑ p, (if Cov p c then W (hP.ref c) c else 0) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun c _ ↦ sum_add_distrib
    _ ≤ S + m * S := add_le_add h1 h2
    _ = (1 + m) * S := by ring

/-- The arithmetic of the gluing constant. -/
theorem le_layerGlueConst_mul {d L m : ℕ} {β S Z : ℝ} (hS : 0 ≤ S) (hZS : Z ≤ (1 + m) * S) :
    4 * S + 4 * (β ^ 2 * (L : ℝ) ^ 4) * (d * (d * Z)) +
        2 * (4 * d * (L : ℝ) ^ 2 * 36 ^ d * (d * Z)) ≤ layerGlueConst d L β m * S := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hc1 : (0 : ℝ) ≤ 4 * (β ^ 2 * (L : ℝ) ^ 4) * d * d := by positivity
  have hc2 : (0 : ℝ) ≤ 2 * (4 * d * (L : ℝ) ^ 2 * 36 ^ d) * d := by positivity
  have h1 := mul_le_mul_of_nonneg_left hZS hc1
  have h2 := mul_le_mul_of_nonneg_left hZS hc2
  have h3 : 0 ≤ 8 * (d : ℝ) ^ 2 * (L : ℝ) ^ 2 * 36 ^ d * ((1 + m) * S) := by positivity
  simp only [layerGlueConst]
  nlinarith [h1, h2, h3]

/-- **The summed pointwise bound of the glued error**, for `Λ = ∑_p χ_p λ_p - P`. -/
theorem IsPatchCover.sum_div_norm_sub_grad_sq_le (hP : IsPatchCover L k Ω χ β lam Cov m)
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    (A : ι → (ι → ZMod n) → E) (P : (ι → ZMod n) → E) (NB : π → (ι → ZMod n) → ι → Prop)
    [∀ p x μ, Decidable (NB p x μ)] (hNB1 : ∀ p x μ, χ p x ≠ 0 → NB p x μ) :
    ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖A μ x - (((fun z ↦ ∑ p, χ p z • lam p z) - P)
        (x + Pi.single μ 1) - ((fun z ↦ ∑ p, χ p z • lam p z) - P) x)‖ ^ 2 ≤
      4 * ∑ p, ∑ μ, ∑ x, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) +
      4 * (β ^ 2 * (L : ℝ) ^ 4) * (Fintype.card ι * ∑ y, (layerScale L k Ω y ^ 4)⁻¹ *
          ∑ p, (if Cov p (layerCorner L k Ω y) then
            ‖lam p y - lam (hP.ref (layerCorner L k Ω y)) y‖ ^ 2 else 0)) +
      2 * ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖P (x + Pi.single μ 1) - P x‖ ^ 2 := by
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
      ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) =
      ∑ p, ∑ μ, ∑ x, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) := by
    calc _ = ∑ μ, ∑ p, ∑ x, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
          ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) :=
          sum_congr rfl fun μ _ ↦ sum_comm
      _ = _ := sum_comm
  refine (sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hP.norm_sub_grad_sq_le hgeom hadj A P NB
    hNB1 x μ (hP.ref (layerCorner L k Ω (x + Pi.single μ 1)))).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum, e1, htr, sum_const, card_univ, nsmul_eq_mul]

/-- **The gluing of local potentials across the layers** (flat): for a cover of the cells by
patches with total variation `β / ℓ` and local fields with vanishing sums on the cells they cover,
there is `Λ` with vanishing sums on every cell and
`∑_{μ, x} ℓ(x)^{-2} ‖A μ x - ∇_μ Λ x‖² ≤ K ∑_p ∑_{near bonds of p} ℓ(x)^{-2} ‖A - ∇ λ_p‖²`,
`K = layerGlueConst d L β m`. -/
theorem IsPatchCover.exists_sum_layer_eq_zero_and_sum_div_norm_sub_grad_sq_le
    (hP : IsPatchCover L k Ω χ β lam Cov m) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    (A : ι → (ι → ZMod n) → E) (NB : π → (ι → ZMod n) → ι → Prop)
    [∀ p x μ, Decidable (NB p x μ)] (hNB1 : ∀ p x μ, χ p x ≠ 0 → NB p x μ)
    (hNB2 : ∀ p c x μ, layerCorner L k Ω c = c → Cov p c → layerCorner L k Ω x = c →
      layerCorner L k Ω (x + Pi.single μ 1) = c → NB p x μ) :
    ∃ Λ : (ι → ZMod n) → E,
      (∀ c, layerCorner L k Ω c = c →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), Λ x = 0) ∧
      ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖A μ x - (Λ (x + Pi.single μ 1) - Λ x)‖ ^ 2 ≤
        layerGlueConst (Fintype.card ι) L β m * ∑ p, ∑ μ, ∑ x, (if NB p x μ then
          (layerScale L k Ω x ^ 2)⁻¹ * ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2
            else 0) := by
  classical
  have hL : 0 < L := hgeom.one_le
  have hg0 : ∀ c, layerCorner L k Ω c ≠ c → (fun c ↦ if layerCorner L k Ω c = c then
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ∑ p, χ p x • lam p x else 0) c =
      (0 : E) := fun c hc ↦ ite_eq_right hc
  refine ⟨(fun z ↦ ∑ p, χ p z • lam p z) - layerProfileCorrector L k Ω (fun c ↦
    if layerCorner L k Ω c = c then
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ∑ p, χ p x • lam p x else 0),
    fun c hc ↦ ?_, ?_⟩
  · simp only [Pi.sub_apply, sum_sub_distrib]
    rw [sum_layerCorner_layerProfileCorrector hgeom hg0 hc, ite_eq_left hc, sub_self]
  have hS0 : 0 ≤ ∑ p, ∑ μ, ∑ x, (if NB p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
      ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hgsum : ∑ c, (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ *
      ‖(fun c ↦ if layerCorner L k Ω c = c then
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ∑ p, χ p x • lam p x else 0) c‖ ^ 2 ≤
      Fintype.card ι * hP.coverError L k Ω A := by
    rw [← sum_subset (subset_univ (univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c))
      fun c _ hc ↦ by
        rw [hg0 c (fun h ↦ hc (mem_filter.2 ⟨mem_univ _, h⟩)), norm_zero]; simp]
    rw [IsPatchCover.coverError, mul_sum]
    refine sum_le_sum fun c hc ↦ ?_
    have hc' := (mem_filter.1 hc).2
    simp only [ite_eq_left hc']
    exact hP.div_norm_sum_cell_sq_le hgeom A hc'
  have hPsum := (sum_sum_div_norm_layerProfileCorrector_add_single_sub_sq_le hgeom hadj hg0).trans
    (mul_le_mul_of_nonneg_left hgsum (by positivity))
  refine (hP.sum_div_norm_sub_grad_sq_le hgeom hadj A _ NB hNB1).trans ?_
  refine le_trans ?_
    (le_layerGlueConst_mul hS0 (hP.coverError_le hgeom A NB hNB2))
  gcongr
  · exact hP.sum_div_sum_norm_sub_ref_sq_le hgeom A

end Cover

end LatticeGauge.Multiscale
