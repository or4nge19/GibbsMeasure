/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCovariantHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormMixed

/-!
# The entries of (3.43) for `G`: one constant on `[0, β₀]`, sources on the bonds at a cell

T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398, states the two Hölder bounds with one constant
`B₀(β₀)` for every `0 ≤ β ≤ β₀ < 1`. The two entries for `G` at a source on one cell
(`exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_add_sub_le`,
`exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le`) give a constant
`C(β)` for each `β < 1`, with no control of `C` in `β`. This file derives the one-constant form
from each of them, used once at the observation radius `R + 2`.

* `rpow_mul_norm_clampCutoff_sub_le`: the clamped distance cutoff
  `χ(z) = max 0 (min 1 (r - d(y, z) / m))` has Hölder constant `1` at the scale `m` for every
  exponent `β ≤ 1`;
* `norm_map_smul_sub_smul_le_of_near_of_far`: a cut difference from a pointwise bound and an uncut
  difference bound, at words of length at most `m` and longer;
* `norm_le_of_forall_norm_smul_sub_le`: the pointwise bound `‖u(z)‖ ≤ 2 |C(0)| H m E` from the
  bound at `β = 0` with the indicator of `z` as the cutoff;
* `forall_norm_smul_sub_le_uniform_of_forall`: the transfer, with the constant
  `B₀(β₀) = 4 (1 + |C(0)| + |C(β₀)|)`;
* `pathEnd_single_ne_self`: one step leaves the site on a torus of side at least `2`;
* `norm_smul_sub_le_mul_of_split`, `norm_euclideanField_ite_le`,
  `mul_le_abs_mul_of_nonneg_of_le`: a cut difference through a split of the source by cells;
* `exists_norm_smul_grad_inv_gaugeComplementHessian_add_sub_le_uniform`,
  `exists_norm_smul_inv_gaugeComplementHessian_add_codiff_sub_le_uniform`: the first and the
  second entry of (3.43) for `G` at a source on one cell with one constant `B₀(β₀)` on
  `0 ≤ β ≤ β₀ < 1`; the rate `δ`, `ε_*` and `ϱ_*` are those of the entry at the radius `R + 2`,
  and the floor of the base is raised to `2`.
* `exists_norm_smul_inv_gaugeComplementHessian_add_codiff_sub_le_incident`: the second entry at a
  source on the bonds with an end in one cell, at the cost of a fixed number of cells.

AGAINST THE PRINT, FIRST: the scope is that of the two entries. The print's operators are on a
domain `Ω₀` with Dirichlet conditions and the background free outside `Ω₀` (pp. 396, 417), here all
links of the torus; the hypotheses on the background are a bound on every plaquette, in the place
of (3.35), and the bound `ε_J ℓ⁻³` of the current on every link; `L ≥ 3` (the print: `L > 1`); the
nonzero components of the source are based in one cell. The averages are the carrier's, at the
contour family of all axial orderings (`contourFamily`): `Qb` is the tower block-sum average, a
READING of `Q_j(U)` of (3.15), and `Q′` is the cell kernel of `gaugeAverageKernel`, in the place of
the single contour of (3.18)–(3.19); neither is identified with the print's, and `G` is the print's
formula (below (3.122), p. 420) at these averages. Nothing here is claimed for the print's
averages.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.43), p. 398, pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

section Transfer

variable {X α V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The clamped distance cutoff is Hölder at the scale `m`**: for `d` nonnegative, symmetric and
with the triangle inequality, `m > 0` and `0 ≤ β ≤ 1`, the cutoff
`χ(z) = max 0 (min 1 (r - d(y, z) / m))` has `m^β |χ(z') - χ(z)| ≤ d(z, z')^β` at
`d(z, z') ≤ m`. Proof: `|χ(z') - χ(z)| ≤ d(z, z') / m` (`abs_max_sub_max_le_max`,
`abs_min_sub_min_le_max`, the triangle inequality) and `s ≤ s^β` on `[0, 1]`. -/
theorem rpow_mul_norm_clampCutoff_sub_le (d : X → X → ℝ) (hd0 : ∀ a b, 0 ≤ d a b)
    (hdc : ∀ a b, d a b = d b a) (hdt : ∀ a b c, d a c ≤ d a b + d b c) (y : X) {m r β : ℝ}
    (hm : 0 < m) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {z z' : X} (hzz : d z z' ≤ m) :
    m ^ β * ‖((max 0 (min 1 (r - d y z' / m)) : ℝ) : ℂ) -
        ((max 0 (min 1 (r - d y z / m)) : ℝ) : ℂ)‖ ≤ 1 * d z z' ^ β := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
  have hq0 : 0 ≤ d z z' / m := div_nonneg (hd0 z z') hm.le
  have hab : |(r - d y z' / m) - (r - d y z / m)| ≤ d z z' / m := by
    have e : (r - d y z' / m) - (r - d y z / m) = (d y z - d y z') / m := by ring
    rw [e, abs_div, abs_of_pos hm]
    refine div_le_div_of_nonneg_right (abs_sub_le_iff.2 ⟨?_, ?_⟩) hm.le
    · linarith [hdt y z' z, hdc z' z]
    · linarith [hdt y z z']
  have h1 : |max 0 (min 1 (r - d y z' / m)) - max 0 (min 1 (r - d y z / m))| ≤ d z z' / m := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self, abs_zero]
      exact hq0
    · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ hab)
      rw [sub_self, abs_zero]
      exact hq0
  have h2 : d z z' / m ≤ (d z z' / m) ^ β := by
    have h := Real.rpow_le_rpow_of_exponent_ge' hq0 ((div_le_one hm).2 hzz) hβ0 hβ1
    rwa [Real.rpow_one] at h
  calc m ^ β * |max 0 (min 1 (r - d y z' / m)) - max 0 (min 1 (r - d y z / m))|
      ≤ m ^ β * (d z z' / m) ^ β :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hm.le β)
    _ = d z z' ^ β := by
        rw [← Real.mul_rpow hm.le hq0, mul_div_cancel₀ (d z z') hm.ne']

/-- **A cut difference from a pointwise bound and an uncut difference bound**: for a linear map
`T` with `‖T v‖ ≤ ‖v‖`, cutoff values `|ζx|, |ζe| ≤ Z`, `ζx ≠ 0 → ‖ux‖ ≤ A₀`,
`ζe ≠ 0 → ‖ue‖ ≤ A₀`, and, at `h ≤ m` when one cutoff value is nonzero, `‖ux‖ ≤ A₀`,
`‖T ue - ux‖ ≤ A₁ (h/m)^β₀` and `m^β |ζe - ζx| ≤ Z_β h^β`, one has
`‖T (ζe ue) - ζx ux‖ ≤ (A₁ Z + A₀ Z_β + 2 A₀ Z) (h/m)^β` for `0 ≤ β ≤ β₀`. Proof: at `h ≤ m`,
`T (ζe ue) - ζx ux = ζe (T ue - ux) + (ζe - ζx) ux` and `(h/m)^β₀ ≤ (h/m)^β`; at `h > m`, the
two terms separately and `1 ≤ (h/m)^β`. -/
theorem norm_map_smul_sub_smul_le_of_near_of_far (T : V →L[ℂ] V) (hT : ∀ v, ‖T v‖ ≤ ‖v‖)
    {ζx ζe : ℂ} {ux ue : V} {m h β β₀ Z Zβ A₀ A₁ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hβ0 : 0 ≤ β) (hββ : β ≤ β₀) (hZβ : 0 ≤ Zβ) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hζx : ‖ζx‖ ≤ Z)
    (hζe : ‖ζe‖ ≤ Z) (hux : ζx ≠ 0 → ‖ux‖ ≤ A₀) (hue : ζe ≠ 0 → ‖ue‖ ≤ A₀)
    (hnear : h ≤ m → (ζx ≠ 0 ∨ ζe ≠ 0) →
      ‖ux‖ ≤ A₀ ∧ ‖T ue - ux‖ ≤ A₁ * (h / m) ^ β₀ ∧ m ^ β * ‖ζe - ζx‖ ≤ Zβ * h ^ β) :
    ‖T (ζe • ue) - ζx • ux‖ ≤ (A₁ * Z + A₀ * Zβ + 2 * A₀ * Z) * (h / m) ^ β := by
  have hZ : 0 ≤ Z := (norm_nonneg _).trans hζx
  have hq0 : 0 ≤ h / m := div_nonneg hh hm.le
  have hqβ : 0 ≤ (h / m) ^ β := Real.rpow_nonneg hq0 β
  have hc0 : 0 ≤ A₁ * Z + A₀ * Zβ := add_nonneg (mul_nonneg hA₁ hZ) (mul_nonneg hA₀ hZβ)
  have hc1 : 0 ≤ 2 * A₀ * Z := mul_nonneg (mul_nonneg zero_le_two hA₀) hZ
  by_cases h0 : ζx = 0 ∧ ζe = 0
  · rw [h0.1, h0.2, zero_smul, zero_smul, map_zero, sub_zero, norm_zero]
    exact mul_nonneg (add_nonneg hc0 hc1) hqβ
  have hor : ζx ≠ 0 ∨ ζe ≠ 0 := by tauto
  rcases le_or_gt h m with hle | hlt
  · obtain ⟨h1, h2, h3⟩ := hnear hle hor
    have hexp : (h / m) ^ β₀ ≤ (h / m) ^ β :=
      Real.rpow_le_rpow_of_exponent_ge' hq0 ((div_le_one hm).2 hle) hβ0 hββ
    have hdz : ‖ζe - ζx‖ ≤ Zβ * (h / m) ^ β := by
      rw [Real.div_rpow hh hm.le, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hm β)]
      exact (mul_comm _ _).le.trans h3
    have heq : T (ζe • ue) - ζx • ux = ζe • (T ue - ux) + (ζe - ζx) • ux := by
      rw [T.map_smul, smul_sub, sub_smul]
      abel
    rw [heq]
    calc ‖ζe • (T ue - ux) + (ζe - ζx) • ux‖ ≤ ‖ζe‖ * ‖T ue - ux‖ + ‖ζe - ζx‖ * ‖ux‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul]
      _ ≤ Z * (A₁ * (h / m) ^ β) + Zβ * (h / m) ^ β * A₀ :=
          add_le_add (mul_le_mul hζe (h2.trans (mul_le_mul_of_nonneg_left hexp hA₁))
            (norm_nonneg _) hZ) (mul_le_mul hdz h1 (norm_nonneg _) (mul_nonneg hZβ hqβ))
      _ = (A₁ * Z + A₀ * Zβ) * (h / m) ^ β := by ring
      _ ≤ (A₁ * Z + A₀ * Zβ + 2 * A₀ * Z) * (h / m) ^ β :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc1) hqβ
  · have hone : 1 ≤ (h / m) ^ β := Real.one_le_rpow ((one_le_div hm).2 hlt.le) hβ0
    have hxA : ‖ζx‖ * ‖ux‖ ≤ Z * A₀ := by
      by_cases hx : ζx = 0
      · rw [hx, norm_zero, zero_mul]
        exact mul_nonneg hZ hA₀
      · exact mul_le_mul hζx (hux hx) (norm_nonneg _) hZ
    have heA : ‖ζe‖ * ‖ue‖ ≤ Z * A₀ := by
      by_cases he : ζe = 0
      · rw [he, norm_zero, zero_mul]
        exact mul_nonneg hZ hA₀
      · exact mul_le_mul hζe (hue he) (norm_nonneg _) hZ
    calc ‖T (ζe • ue) - ζx • ux‖ ≤ ‖ζe‖ * ‖ue‖ + ‖ζx‖ * ‖ux‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((hT _).trans ?_) ?_)
          · rw [norm_smul]
          · rw [norm_smul]
      _ ≤ 2 * A₀ * Z * 1 := by linarith
      _ ≤ 2 * A₀ * Z * (h / m) ^ β := mul_le_mul_of_nonneg_left hone hc1
      _ ≤ (A₁ * Z + A₀ * Zβ + 2 * A₀ * Z) * (h / m) ^ β :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc0) hqβ

/-- **The pointwise bound from the cut differences at `β = 0`**: if the transported cut
differences of `u = F(·, ν)` obey `C(β) H (Z_β + Z) s(y)^{1-β} |w|^β E(y)` for every cutoff
supported within `(R + 2) s(y)` of `y`, then at every `z` within `(R + 2) s(y)` of `y` from which a
word `w₁` of length one leaves `z`, `‖u(z)‖ ≤ 2 |C(0)| H s(y) E(y)`. Proof: the bound at `β = 0`,
the cutoff the indicator of `z` (`Z = Z_β = 1`) and the word `w₁`. -/
theorem norm_le_of_forall_norm_smul_sub_le (d : X → X → ℝ) (e : X → List α → X)
    (T : X → List α → (V →L[ℂ] V)) (s E : X → ℝ) {ι' : Type*} (F : X × ι' → V) (ν : ι')
    (C : ℝ → ℝ) (R : ℕ) (H : ℝ)
    (HM : ∀ β : ℝ, 0 ≤ β → β < 1 → ∀ (y : X) (ζ : X → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ →
      (∀ z, ‖ζ z‖ ≤ Z) → (∀ z, ζ z ≠ 0 → d y z ≤ ((R + 2 : ℕ) : ℝ) * s y) →
      (∀ z z', d z z' ≤ s y → s y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * d z z' ^ β) →
      ∀ (x : X) (w : List α), ‖T x w (ζ (e x w) • F (e x w, ν)) - ζ x • F (x, ν)‖ ≤
        C β * H * (Zβ + Z) * s y ^ (1 - β) * (w.length : ℝ) ^ β * E y)
    {y z : X} {w₁ : List α} (hne : e z w₁ ≠ z) (hz : d y z ≤ ((R + 2 : ℕ) : ℝ) * s y)
    (hs : 0 < s y) (hHE : 0 ≤ H * E y) :
    ‖F (z, ν)‖ ≤ 2 * |C 0| * H * s y * E y := by
  classical
  have key := HM 0 le_rfl zero_lt_one y (fun z' ↦ if z' = z then 1 else 0) 1 1 zero_le_one
    (fun z' ↦ by by_cases h : z' = z <;> simp [h])
    (fun z' hz' ↦ by
      by_cases h : z' = z
      · rw [h]
        exact hz
      · exact (hz' (by simp [h])).elim)
    (fun z' z'' _ ↦ by
      rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
      by_cases h1 : z'' = z <;> by_cases h2 : z' = z <;> simp [h1, h2])
    z w₁
  rw [ite_eq_right hne, ite_eq_left rfl, zero_smul, map_zero, one_smul, zero_sub, norm_neg,
    Real.rpow_zero, sub_zero, Real.rpow_one, mul_one] at key
  have hK : 0 ≤ H * E y * (2 * s y) := mul_nonneg hHE (by linarith)
  calc ‖F (z, ν)‖ ≤ C 0 * H * (1 + 1) * s y * E y := key
    _ = C 0 * (H * E y * (2 * s y)) := by ring
    _ ≤ |C 0| * (H * E y * (2 * s y)) := mul_le_mul_of_nonneg_right (le_abs_self _) hK
    _ = 2 * |C 0| * H * s y * E y := by ring

/-- **One constant on `[0, β₀]` from a constant at each `β`**: let `d` be nonnegative, symmetric
and with the triangle inequality, `d(e(x, w), x) ≤ |w|`, `‖T x w v‖ ≤ ‖v‖`, from every site a word
of length one leave it, `s > 0` and `E ≥ 0`. If the transported cut differences of `u = F(·, ν)`
obey `C(β) H (Z_β + Z) s(y)^{1-β} |w|^β E(y)` for every `0 ≤ β < 1` and every cutoff supported
within `(R + 2) s(y)` of `y` with Hölder constant `Z_β` at the scale `s(y)`, then for every
`0 ≤ β ≤ β₀ < 1` and every cutoff supported within `R s(y)` of `y` they obey the same bound with
the one constant `4 (1 + |C(0)| + |C(β₀)|)` in the place of `C(β)`. Proof:
`norm_le_of_forall_norm_smul_sub_le` bounds `u` within `(R + 1) s(y)` of `y`; at `β₀` the
clamped cutoff `max 0 (min 1 (R + 2 - d(y, ·)/s(y)))` (`rpow_mul_norm_clampCutoff_sub_le`) is `1`
there and bounds the uncut differences by `2 |C(β₀)| H s(y) E(y) (|w|/s(y))^β₀`;
`norm_map_smul_sub_smul_le_of_near_of_far` combines them. -/
theorem forall_norm_smul_sub_le_uniform_of_forall (d : X → X → ℝ) (hd0 : ∀ a b, 0 ≤ d a b)
    (hdc : ∀ a b, d a b = d b a) (hdt : ∀ a b c, d a c ≤ d a b + d b c) (e : X → List α → X)
    (he : ∀ x w, d (e x w) x ≤ w.length) (T : X → List α → (V →L[ℂ] V))
    (hT : ∀ x w v, ‖T x w v‖ ≤ ‖v‖) (hstep : ∀ z, ∃ w : List α, e z w ≠ z) (s E : X → ℝ)
    (hs : ∀ y, 0 < s y) (hE : ∀ y, 0 ≤ E y) {ι' : Type*} (F : X × ι' → V) (ν : ι')
    (C : ℝ → ℝ) (R : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (HM : ∀ β : ℝ, 0 ≤ β → β < 1 → ∀ (y : X) (ζ : X → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ →
      (∀ z, ‖ζ z‖ ≤ Z) → (∀ z, ζ z ≠ 0 → d y z ≤ ((R + 2 : ℕ) : ℝ) * s y) →
      (∀ z z', d z z' ≤ s y → s y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * d z z' ^ β) →
      ∀ (x : X) (w : List α), ‖T x w (ζ (e x w) • F (e x w, ν)) - ζ x • F (x, ν)‖ ≤
        C β * H * (Zβ + Z) * s y ^ (1 - β) * (w.length : ℝ) ^ β * E y) :
    ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 → ∀ (y : X) (ζ : X → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ →
      (∀ z, ‖ζ z‖ ≤ Z) → (∀ z, ζ z ≠ 0 → d y z ≤ R * s y) →
      (∀ z z', d z z' ≤ s y → s y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * d z z' ^ β) →
      ∀ (x : X) (w : List α), ‖T x w (ζ (e x w) • F (e x w, ν)) - ζ x • F (x, ν)‖ ≤
        4 * (1 + |C 0| + |C β₀|) * H * (Zβ + Z) * s y ^ (1 - β) * (w.length : ℝ) ^ β * E y := by
  intro β₀ β hβ0 hββ hβ₀ y ζ Z Zβ hZβ hζ hsupp hhol x w
  have hm := hs y
  have hHE : 0 ≤ H * E y := mul_nonneg hH (hE y)
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζ y)
  have hR2 : ((R + 2 : ℕ) : ℝ) = R + 2 := by push_cast; ring
  have hR1 : (R : ℝ) * s y ≤ (R + 1) * s y := by linarith
  have hsplit : ∀ γ : ℝ, s y ^ (1 - γ) * (w.length : ℝ) ^ γ = s y * ((w.length : ℝ) / s y) ^ γ :=
    fun γ ↦ by
      rw [Real.div_rpow (Nat.cast_nonneg _) hm.le, Real.rpow_sub hm, Real.rpow_one]
      ring
  -- the pointwise bound within `(R + 1) s(y)` of `y`
  have h1 : ∀ z, d y z ≤ (R + 1) * s y → ‖F (z, ν)‖ ≤ 2 * |C 0| * H * s y * E y := by
    intro z hz
    obtain ⟨w₁, hne⟩ := hstep z
    exact norm_le_of_forall_norm_smul_sub_le d e T s E F ν C R H HM hne
      (by rw [hR2]; linarith) hm hHE
  -- the uncut differences at `β₀`, from the clamped cutoff
  have hχ1 : ∀ z, d y z ≤ (R + 1) * s y →
      ((max 0 (min 1 ((R : ℝ) + 2 - d y z / s y)) : ℝ) : ℂ) = 1 := by
    intro z hz
    have h' : d y z / s y ≤ R + 1 := (div_le_iff₀ hm).2 hz
    rw [min_eq_left (show (1 : ℝ) ≤ (R : ℝ) + 2 - d y z / s y by linarith),
      max_eq_right zero_le_one, Complex.ofReal_one]
  have h2 := HM β₀ (hβ0.trans hββ) hβ₀ y
    (fun z ↦ ((max 0 (min 1 ((R : ℝ) + 2 - d y z / s y)) : ℝ) : ℂ)) 1 1 zero_le_one
    (fun z ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _))
    (fun z hz ↦ by
      by_contra hc
      have hc' := not_le.1 hc
      rw [hR2] at hc'
      have hneg : (R : ℝ) + 2 - d y z / s y < 0 := by
        rw [sub_neg, lt_div_iff₀ hm]
        exact hc'
      refine hz ?_
      rw [min_eq_right (show (R : ℝ) + 2 - d y z / s y ≤ 1 by linarith), max_eq_left hneg.le,
        Complex.ofReal_zero])
    (fun z z' hzz ↦ rpow_mul_norm_clampCutoff_sub_le d hd0 hdc hdt y hm (hβ0.trans hββ)
      hβ₀.le hzz)
  have h2' : d y x ≤ (R + 1) * s y → d y (e x w) ≤ (R + 1) * s y →
      ‖T x w (F (e x w, ν)) - F (x, ν)‖ ≤
        2 * |C β₀| * H * s y * E y * ((w.length : ℝ) / s y) ^ β₀ := by
    intro hx hex
    have k := h2 x w
    rw [hχ1 x hx, hχ1 _ hex, one_smul, one_smul] at k
    have hK : 0 ≤ H * E y * (2 * (s y ^ (1 - β₀) * (w.length : ℝ) ^ β₀)) :=
      mul_nonneg hHE (mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg hm.le _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    calc ‖T x w (F (e x w, ν)) - F (x, ν)‖
        ≤ C β₀ * H * (1 + 1) * s y ^ (1 - β₀) * (w.length : ℝ) ^ β₀ * E y := k
      _ = C β₀ * (H * E y * (2 * (s y ^ (1 - β₀) * (w.length : ℝ) ^ β₀))) := by ring
      _ ≤ |C β₀| * (H * E y * (2 * (s y ^ (1 - β₀) * (w.length : ℝ) ^ β₀))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hK
      _ = 2 * |C β₀| * H * E y * (s y ^ (1 - β₀) * (w.length : ℝ) ^ β₀) := by ring
      _ = 2 * |C β₀| * H * s y * E y * ((w.length : ℝ) / s y) ^ β₀ := by
          rw [hsplit β₀]
          ring
  -- the combination
  have hxe : d x (e x w) ≤ w.length := (hdc x (e x w)).trans_le (he x w)
  have hA₀ : 0 ≤ 2 * |C 0| * H * s y * E y :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hH) hm.le) (hE y)
  have hA₁ : 0 ≤ 2 * |C β₀| * H * s y * E y :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hH) hm.le) (hE y)
  have key := norm_map_smul_sub_smul_le_of_near_of_far (T x w) (hT x w) (ζx := ζ x)
    (ζe := ζ (e x w)) (ux := F (x, ν)) (ue := F (e x w, ν)) hm (Nat.cast_nonneg w.length) hβ0 hββ
    hZβ hA₀ hA₁ (hζ x) (hζ (e x w)) (fun hx ↦ h1 x ((hsupp x hx).trans hR1))
    (fun hex ↦ h1 _ ((hsupp _ hex).trans hR1))
    (fun hle hor ↦ by
      have hx : d y x ≤ (R + 1) * s y := by
        rcases hor with hx | hex
        · exact (hsupp x hx).trans hR1
        · have := hdt y (e x w) x
          have := hsupp _ hex
          have := hdc (e x w) x
          linarith
      have hex : d y (e x w) ≤ (R + 1) * s y := by
        rcases hor with hx' | hex'
        · have := hdt y x (e x w)
          have := hsupp x hx'
          linarith
        · exact (hsupp _ hex').trans hR1
      refine ⟨h1 x hx, h2' hx hex, (hhol x (e x w) (hxe.trans hle)).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hd0 _ _) hxe hβ0) hZβ)
  have hcoef : 2 * |C β₀| * Z + 2 * |C 0| * Zβ + 4 * |C 0| * Z ≤
      4 * (1 + |C 0| + |C β₀|) * (Zβ + Z) := by
    have e1 : 4 * (1 + |C 0| + |C β₀|) * (Zβ + Z) -
        (2 * |C β₀| * Z + 2 * |C 0| * Zβ + 4 * |C 0| * Z) =
        4 * Zβ + 4 * Z + 2 * (|C 0| * Zβ) + 4 * (|C β₀| * Zβ) + 2 * (|C β₀| * Z) := by ring
    have := mul_nonneg (abs_nonneg (C 0)) hZβ
    have := mul_nonneg (abs_nonneg (C β₀)) hZβ
    have := mul_nonneg (abs_nonneg (C β₀)) hZ
    linarith
  have hP : 0 ≤ H * E y * s y * ((w.length : ℝ) / s y) ^ β :=
    mul_nonneg (mul_nonneg hHE hm.le) (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hm.le) _)
  calc ‖T x w (ζ (e x w) • F (e x w, ν)) - ζ x • F (x, ν)‖
      ≤ (2 * |C β₀| * H * s y * E y * Z + 2 * |C 0| * H * s y * E y * Zβ +
          2 * (2 * |C 0| * H * s y * E y) * Z) * ((w.length : ℝ) / s y) ^ β := key
    _ = H * E y * s y * ((w.length : ℝ) / s y) ^ β *
          (2 * |C β₀| * Z + 2 * |C 0| * Zβ + 4 * |C 0| * Z) := by ring
    _ ≤ H * E y * s y * ((w.length : ℝ) / s y) ^ β * (4 * (1 + |C 0| + |C β₀|) * (Zβ + Z)) :=
        mul_le_mul_of_nonneg_left hcoef hP
    _ = 4 * (1 + |C 0| + |C β₀|) * H * (Zβ + Z) * (s y * ((w.length : ℝ) / s y) ^ β) * E y := by
        ring
    _ = 4 * (1 + |C 0| + |C β₀|) * H * (Zβ + Z) * s y ^ (1 - β) * (w.length : ℝ) ^ β * E y := by
        rw [← hsplit β]
        ring

/-- **One step leaves the site on a torus of side at least `2`.** -/
theorem pathEnd_single_ne_self {ι : Type*} [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (z : ι → ZMod n) (μ : ι) : pathEnd (Pi.single · 1 : ι → ι → ZMod n) z [(μ, true)] ≠ z := by
  intro h
  have h1 : (1 : ZMod n) = 0 := by
    have h' := congrFun h μ
    simpa [pathEnd, stepTarget] using h'
  exact absurd (ZMod.one_eq_zero_iff.1 h1) (by omega)

/-- **A cut difference of a field linear in its source, through a split of the source by labels**:
if `Φ` is additive over finite sums of sources, every nonzero entry of `J` has its label in `S`,
`#S ≤ K` and each piece `J_s = J · 1_{lab = s}`, `s ∈ S`, has cut difference at most `B ≥ 0`, then
the cut difference of `Φ J` is at most `K B`. Proof: `J = ∑_{s ∈ S} J_s`, the linearity of `T` and
of `Φ`, and the triangle inequality. -/
theorem norm_smul_sub_le_mul_of_split {Q σ : Type*} [DecidableEq σ] (Φ : (Q → ℂ) → X → V)
    (hΦ : ∀ (S : Finset σ) (g : σ → Q → ℂ) (p : X), Φ (∑ s ∈ S, g s) p = ∑ s ∈ S, Φ (g s) p)
    (T : V →L[ℂ] V) (ζ : X → ℂ) (x e : X) (J : Q → ℂ) (lab : Q → σ) (S : Finset σ)
    (hS : ∀ q, J q ≠ 0 → lab q ∈ S) {K B : ℝ} (hK : (S.card : ℝ) ≤ K) (hB : 0 ≤ B)
    (hpiece : ∀ s ∈ S, ‖T (ζ e • Φ (fun q ↦ if lab q = s then J q else 0) e) -
      ζ x • Φ (fun q ↦ if lab q = s then J q else 0) x‖ ≤ B) :
    ‖T (ζ e • Φ J e) - ζ x • Φ J x‖ ≤ K * B := by
  have hJ : J = ∑ s ∈ S, fun q ↦ if lab q = s then J q else 0 := by
    funext q
    simp only [Finset.sum_apply, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hS q h')
  have h1 : ∀ p, Φ J p = ∑ s ∈ S, Φ (fun q ↦ if lab q = s then J q else 0) p := fun p ↦ by
    conv_lhs => rw [hJ]
    exact hΦ S _ p
  rw [h1 e, h1 x, Finset.smul_sum, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpiece).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hK hB

/-- **The colour vector of a cut-off source is at most that of the source**: for a predicate `P`
of the site, `‖(1_P v)(p)‖ ≤ ‖v(p)‖` (`EuclideanSpace.norm_eq`). -/
theorem norm_euclideanField_ite_le {Y κ' : Type*} [Fintype κ'] (v : Y × κ' → ℂ) (P : Y → Prop)
    [DecidablePred P] (p : Y) :
    ‖euclideanField (fun s ↦ if P s.1 then v s else 0) p‖ ≤ ‖euclideanField v p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [euclideanField, PiLp.toLp_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_pow two_ne_zero]
    positivity

/-- The arithmetic of a piece: `C a₁ a₂ a₃ a₄ e' ≤ |C| a₁ a₂ a₃ a₄ e` for `aᵢ ≥ 0`,
`0 ≤ e' ≤ e`. -/
theorem mul_le_abs_mul_of_nonneg_of_le {C a₁ a₂ a₃ a₄ e e' : ℝ} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (h₃ : 0 ≤ a₃) (h₄ : 0 ≤ a₄) (he' : 0 ≤ e') (he : e' ≤ e) :
    C * a₁ * a₂ * a₃ * a₄ * e' ≤ |C| * a₁ * a₂ * a₃ * a₄ * e := by
  have ha : 0 ≤ a₁ * a₂ * a₃ * a₄ := mul_nonneg (mul_nonneg (mul_nonneg h₁ h₂) h₃) h₄
  calc C * a₁ * a₂ * a₃ * a₄ * e' = C * (a₁ * a₂ * a₃ * a₄ * e') := by ring
    _ ≤ |C| * (a₁ * a₂ * a₃ * a₄ * e') := mul_le_mul_of_nonneg_right (le_abs_self C)
        (mul_nonneg ha he')
    _ ≤ |C| * (a₁ * a₂ * a₃ * a₄ * e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he ha) (abs_nonneg C)
    _ = |C| * a₁ * a₂ * a₃ * a₄ * e := by ring

end Transfer

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- Said first: the scope of
`exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_add_sub_le` (the torus, the
carrier's averages, the plaquette and current bounds, `L ≥ 3`, the source `f` on the links based
in one cell), with the floor of the base raised to `2`.

**The first entry of (3.43) (T. Bałaban, CMP 99 (1985), 389, p. 398) for `G` at a source on one
cell, with one constant `B₀(β₀)` on `0 ≤ β ≤ β₀ < 1`**: the bound of
`exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_add_sub_le` holds with `B₀(β₀)` in
the place of `C(β)` for every `0 ≤ β ≤ β₀ < 1`, the rate `δ`, `ε_*`, `ϱ_*` and `ν_*` chosen before
`β₀` and the data; `B₀(β₀) = 4 (1 + |C(0)| + |C(β₀)|)`, `C` the constant of that entry at the
radius `R + 2`. Proof: `forall_norm_smul_sub_le_uniform_of_forall` at the torus distance, the
transports along words (unitary, `ContinuousLinearMap.norm_map_of_mem_unitary`) and one step
(`pathEnd_single_ne_self`). -/
theorem exists_norm_smul_grad_inv_gaugeComplementHessian_add_sub_le_uniform [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∃ B₀ : ℝ → ℝ, ∃ δ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
                ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
                ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) ((s.1, ν), s.2)) (x, μ')‖ ≤
        B₀ β₀ * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  obtain ⟨Cβ, δ, εs, ϱs, νs, hδ, hεs, HM⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_add_sub_le b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj (R + 2)
  refine ⟨fun β₀ ↦ 4 * (1 + |Cβ 0| + |Cβ β₀|), δ, εs, ϱs, max νs 2, hδ, hεs, fun N K _ k Ω hgeom hkK
      hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ c hc f hfc H hH ↦
      ?_⟩
  have HM' := HM N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ hϱ hsep W ε hε0 hε hW εJ hεJ0 hεJ
      hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ c hc f hfc H hH
  have h2N : 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact ((le_max_right _ _).trans hN).trans
      (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K))
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH (0, Classical.arbitrary ι))
  intro β₀ β hβ0 hββ hβ₀ y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  exact forall_norm_smul_sub_le_uniform_of_forall torusDist
    (fun a b ↦ by unfold torusDist; positivity) torusDist_comm torusDist_triangle
    (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))) torusDist_pathEnd_le
    (fun x w ↦ ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w
        : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) : EuclideanSpace ℂ κ →L[ℂ]
        EuclideanSpace ℂ κ))
    (fun x w v ↦ (ContinuousLinearMap.norm_map_of_mem_unitary (pathHolonomy (Pi.single · 1 : ι → ι →
        ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w).2 v).le)
    (fun z ↦ ⟨[(Classical.arbitrary ι, true)], pathEnd_single_ne_self h2N z _⟩)
    (layerScale L k Ω)
    (fun y ↦ Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1
        : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω y) c)))
    (fun y ↦ layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) y)
    (fun _ ↦ (Real.exp_pos _).le)
    (euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ ((gaugeComplementHessian L k Ω b τ
        htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) ((s.1, ν), s.2)))
    μ' Cβ R hH0
    (fun β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ x w ↦ HM' β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w)
    β₀ β hβ0 hββ hβ₀ y ζ Z Zβ hZβ hζZ hζy hζβ x w

open scoped Matrix.Norms.L2Operator in
/-- Said first: the scope of
`exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le` (the torus, the
carrier's averages, the plaquette and current bounds, `L ≥ 3`, the components of `J` based in one
cell), with the floor of the base raised to `2`.

**The second entry of (3.43) (T. Bałaban, CMP 99 (1985), 389, p. 398) for `G` at a source on one
cell, with one constant `B₀(β₀)` on `0 ≤ β ≤ β₀ < 1`**: the bound of
`exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le` holds with `B₀(β₀)` in
the place of `C(β)` for every `0 ≤ β ≤ β₀ < 1`, the rate `δ`, `ε_*`, `ϱ_*` and `ν_*` chosen before
`β₀` and the data; `B₀(β₀) = 4 (1 + |C(0)| + |C(β₀)|)`, `C` the constant of that entry at the
radius `R + 2`. Proof: `forall_norm_smul_sub_le_uniform_of_forall` as for the first entry. -/
theorem exists_norm_smul_inv_gaugeComplementHessian_add_codiff_sub_le_uniform [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∃ B₀ : ℝ → ℝ, ∃ δ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ
                ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                    (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                  if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2)
                    else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, ν')) -
          ζ x • euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ
                ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                    (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                  if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2)
                    else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J)) (x, ν')‖ ≤
        B₀ β₀ * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  obtain ⟨Cβ, δ, εs, ϱs, νs, hδ, hεs, HM⟩ :=
    exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj (R + 2)
  refine ⟨fun β₀ ↦ 4 * (1 + |Cβ 0| + |Cβ β₀|), δ, εs, ϱs, max νs 2, hδ, hεs, fun N K _ k Ω hgeom hkK
      hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ c hc J hJc H hH ↦
      ?_⟩
  have HM' := HM N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ hϱ hsep W ε hε0 hε hW εJ hεJ0 hεJ
      hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ c hc J hJc H hH
  have h2N : 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact ((le_max_right _ _).trans hN).trans
      (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K))
  have hH0 : 0 ≤ H := (norm_nonneg _).trans
    (hH (Classical.arbitrary ι) (0, Classical.arbitrary ι))
  intro β₀ β hβ0 hββ hβ₀ y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w
  exact forall_norm_smul_sub_le_uniform_of_forall torusDist
    (fun a b ↦ by unfold torusDist; positivity) torusDist_comm torusDist_triangle
    (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))) torusDist_pathEnd_le
    (fun x w ↦ ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w
        : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) : EuclideanSpace ℂ κ →L[ℂ]
        EuclideanSpace ℂ κ))
    (fun x w v ↦ (ContinuousLinearMap.norm_map_of_mem_unitary (pathHolonomy (Pi.single · 1 : ι → ι →
        ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w).2 v).le)
    (fun z ↦ ⟨[(Classical.arbitrary ι, true)], pathEnd_single_ne_self h2N z _⟩)
    (layerScale L k Ω)
    (fun y ↦ Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1
        : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω y) c)))
    (fun y ↦ layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) y)
    (fun _ ↦ (Real.exp_pos _).le)
    (euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb *
        Qb)⁻¹ *ᵥ ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ)) (q' : ((ι → ZMod
        (towerSize L N K)) × ι) × κ) ↦ if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2
        (q'.1.1, q'.2) else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J)))
    ν' Cβ R hH0
    (fun β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ x w ↦ HM' β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w)
    β₀ β hβ0 hββ hβ₀ y ζ Z Zβ hZβ hζZ hζy hζβ x w

open scoped Matrix.Norms.L2Operator in
/-- Said first: the scope of
`exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le` (the torus, the
carrier's averages, the plaquette and current bounds, `L ≥ 3`), with the separation floor raised to
`2 (d + 1) L`; here `J` may be nonzero on every bond with an end in the cell of `c`.

**The second entry of (3.43) (T. Bałaban, CMP 99 (1985), 389, p. 398) for `G` at a source on the
bonds incident to one cell**: the bound of
`exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le` holds, with a new
constant `C'(β)`, for every `J` whose nonzero components sit on bonds with the initial site or the
final site in the cell of `c`; the rate `δ`, `ε_*` and `ν_*` are those of that entry. Proof: `J`
is split by the cell of the initial site (`norm_smul_sub_le_mul_of_split`); those sites lie within
`(d + 1) ℓ(c)` of `c` (`torusDist_le_of_layerCorner_eq`), hence in at most
`e 4^d (d + 1 + d L + 1)^d L^d` cells (`card_image_layerCorner_filter_torusDist_le`); each piece
obeys the entry at its own cell with its own colour bound at most `H`
(`norm_euclideanField_ite_le`), and its decay moves from that cell to `c` at the cost
`e^{δ (2 d + 1)}` across the bond (`exp_layerDist_layerCorner_le_mul_of_sub_single`). So
`C'(β) = e 4^d (d + 1 + d L + 1)^d L^d e^{δ (2 d + 1)} |C(β)|`. -/
theorem exists_norm_smul_inv_gaugeComplementHessian_add_codiff_sub_le_incident [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∃ Cβ : ℝ → ℝ, ∃ δ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c ∨
        layerCorner L k Ω (q.2.1.1 + Pi.single q.2.1.2 1) = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ
                ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                    (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                  if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2)
                    else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, ν')) -
          ζ x • euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ
                ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
                    (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
                  if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2)
                    else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J)) (x, ν')‖ ≤
        Cβ β * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  obtain ⟨Cβ, δ, εs, ϱs, νs, hδ, hεs, HM⟩ :=
    exists_norm_pathHolonomy_smul_inv_gaugeComplementHessian_add_codiff_sub_le b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj R
  refine ⟨fun β ↦ Real.exp 1 * 4 ^ Fintype.card ι * ((Fintype.card ι : ℝ) + 1 + Fintype.card ι * L +
      1) ^ Fintype.card ι * (L : ℝ) ^ Fintype.card ι * (Real.exp (δ * (2 * Fintype.card ι + 1)) *
      |Cβ β|), δ, εs, max ϱs (2 * ((Fintype.card ι : ℝ) + 1) * L), νs, hδ, hεs, fun N K _ k Ω hgeom
      hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ c hc J hJc H
      hJH β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w ↦ ?_⟩
  classical
  have hH0 : 0 ≤ H :=
    (norm_nonneg _).trans (hJH (Classical.arbitrary ι) (0, Classical.arbitrary ι))
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ y)
  have hℓc : 1 ≤ layerScale L k Ω c := one_le_layerScale hgeom.one_le c
  have hdist : ∀ q, J q ≠ 0 →
      torusDist c q.2.1.1 ≤ ((Fintype.card ι : ℝ) + 1) * layerScale L k Ω c := by
    intro q hq
    have hd : (Fintype.card ι : ℝ) * layerScale L k Ω c ≤
        ((Fintype.card ι : ℝ) + 1) * layerScale L k Ω c :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hℓc)
    rcases hJc q hq with h1 | h2
    · have h := torusDist_le_of_layerCorner_eq hgeom (hc.trans h1.symm)
      change torusDist c q.2.1.1 ≤ Fintype.card ι * layerScale L k Ω c at h
      exact h.trans hd
    · have h := torusDist_le_of_layerCorner_eq hgeom (hc.trans h2.symm)
      change torusDist c _ ≤ Fintype.card ι * layerScale L k Ω c at h
      have h3 := torusDist_add_single_le q.2.1.1 q.2.1.2
      rw [torusDist_comm] at h3
      calc torusDist c q.2.1.1 ≤ torusDist c (q.2.1.1 + Pi.single q.2.1.2 1) +
            torusDist (q.2.1.1 + Pi.single q.2.1.2 1) q.2.1.1 := torusDist_triangle _ _ _
        _ ≤ Fintype.card ι * layerScale L k Ω c + layerScale L k Ω c := add_le_add h (h3.trans hℓc)
        _ = ((Fintype.card ι : ℝ) + 1) * layerScale L k Ω c := by ring
  have hS : ∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 ∈
      ((univ.filter fun q ↦ J q ≠ 0).image fun q ↦ layerCorner L k Ω q.2.1.1) :=
    fun q hq ↦ Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
  have hK : (((univ.filter fun q ↦ J q ≠ 0).image fun q ↦ layerCorner L k Ω q.2.1.1).card : ℝ) ≤
      Real.exp 1 * 4 ^ Fintype.card ι * ((Fintype.card ι : ℝ) + 1 + Fintype.card ι * L + 1) ^
          Fintype.card ι * (L : ℝ) ^ Fintype.card ι := by
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun s hs ↦ ?_))
      (card_image_layerCorner_filter_torusDist_le hgeom hsep (by positivity)
        ((le_max_right _ _).trans hϱ) c)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
    exact Finset.mem_image.2 ⟨q.2.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hdist q (Finset.mem_filter.1 hq).2⟩, rfl⟩
  have hB : 0 ≤ |Cβ β| * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
      (Real.exp (δ * (2 * Fintype.card ι + 1)) * Real.exp (-(δ * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner
      L k Ω y) c))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hH0)
      (add_nonneg hZβ hZ)) (Real.rpow_nonneg (layerScale_pos (k := k) (Ω := Ω)
        (NeZero.pos L) y).le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  refine (norm_smul_sub_le_mul_of_split (σ := ι → ZMod (towerSize L N K))
    (fun J' p ↦ euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ
        * Wb * Qb)⁻¹ *ᵥ ((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ)) (q' : ((ι → ZMod
        (towerSize L N K)) × ι) × κ) ↦ if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2
        (q'.1.1, q'.2) else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J')) (p, ν'))
    (fun S g p ↦ by simp only [Matrix.mulVec_sum, euclideanField_sum])
    ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w : unitary
        (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ
        κ)
    ζ x (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) J
    (fun q ↦ layerCorner L k Ω q.2.1.1) _ hS hK hB
    fun s hs ↦ ?_).trans_eq (by ring)
  obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hs
  have hJq₀ := (Finset.mem_filter.1 hq₀).2
  have hc' := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block q₀.2.1.1
  have key := HM N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW εJ hεJ0 hεJ
      hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ (layerCorner L k Ω q₀.2.1.1) hc' (fun q ↦ if layerCorner L
      k Ω q.2.1.1 = layerCorner L k Ω q₀.2.1.1 then J q else 0) (fun q hq ↦ by by_contra h; simp [h]
      at hq) H (fun η p ↦ (norm_euclideanField_ite_le (fun s ↦ J (η, s)) (fun p' ↦ layerCorner L k Ω
      p'.1 = layerCorner L k Ω q₀.2.1.1) p).trans (hJH η p)) β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x
      w
  have hdecay : Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ
      1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω y) (layerCorner L k Ω
      q₀.2.1.1))) ≤ Real.exp (δ * (2 * Fintype.card ι + 1)) * Real.exp (-(δ * layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
      (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    rcases hJc q₀ hJq₀ with h1 | h2
    · rw [h1]
      exact le_mul_of_one_le_left (Real.exp_pos _).le
        (Real.one_le_exp (mul_nonneg hδ.le (by positivity)))
    · have hx := exp_layerDist_layerCorner_le_mul_of_sub_single hgeom hδ.le
        (layerCorner L k Ω y) (q₀.2.1.1 + Pi.single q₀.2.1.2 1) q₀.2.1.2
      rw [add_sub_cancel_right, h2, ← Real.exp_add, Real.exp_le_exp,
        layerDist_comm (Nat.cast_nonneg L) c,
        layerDist_comm (Nat.cast_nonneg L) (layerCorner L k Ω q₀.2.1.1)] at hx
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
  exact key.trans (mul_le_abs_mul_of_nonneg_of_le hH0 (add_nonneg hZβ hZ)
    (Real.rpow_nonneg (layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) y).le _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le hdecay)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.rpow_mul_norm_clampCutoff_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.rpow_mul_norm_clampCutoff_sub_le

/-- info:
'LatticeGauge.Multiscale.norm_map_smul_sub_smul_le_of_near_of_far'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_map_smul_sub_smul_le_of_near_of_far

/-- info:
'LatticeGauge.Multiscale.norm_le_of_forall_norm_smul_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_le_of_forall_norm_smul_sub_le

/-- info:
'LatticeGauge.Multiscale.forall_norm_smul_sub_le_uniform_of_forall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.forall_norm_smul_sub_le_uniform_of_forall

/-- info:
'LatticeGauge.Multiscale.pathEnd_single_ne_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pathEnd_single_ne_self

/-- info:
'LatticeGauge.Multiscale.exists_norm_smul_grad_inv_gaugeComplementHessian_add_sub_le_uniform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_smul_grad_inv_gaugeComplementHessian_add_sub_le_uniform

/-- info:
'LatticeGauge.Multiscale.exists_norm_smul_inv_gaugeComplementHessian_add_codiff_sub_le_uniform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_smul_inv_gaugeComplementHessian_add_codiff_sub_le_uniform

/-- info:
'LatticeGauge.Multiscale.norm_smul_sub_le_mul_of_split'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_smul_sub_le_mul_of_split

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_ite_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_ite_le

/-- info:
'LatticeGauge.Multiscale.mul_le_abs_mul_of_nonneg_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_le_abs_mul_of_nonneg_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_smul_inv_gaugeComplementHessian_add_codiff_sub_le_incident'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_smul_inv_gaugeComplementHessian_add_codiff_sub_le_incident
