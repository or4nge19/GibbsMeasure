/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale

/-!
# The ball (77) of CMP 102b and the layered ball

T. Bałaban, CMP 102 (1985) 277, (77) (D.md:21; journal p. 290: "`|A′| < ε₃ (L^j η)^{-1}`,
`|∇A′| < ε₃ (L^j η)^{-2}` on `Ω_j`"), the domain of Proposition 4 ((97)–(98):
`max {|A′|_(-1), |∇A′|_(-2)} ≤ a₃`); the same ball at `ε₂` is (43) (B.md:155). The carrier's layered
norm `layerCurlScaling` carries `|A′|_(-1)` and the CURL at `(-2)`, not the full first differences;
the print's hypotheses on `A′` are therefore taken as HYPOTHESES OF THE SOURCE in the statements
of Proposition 4 (no new norm): `‖A′(l)‖ ≤ r ℓ(l)⁻¹` on the links and
`‖A′(x + e_μ, ν) - A′(x, ν)‖ ≤ r ℓ(x)⁻²` for all `x, μ, ν`. At the flat background (U₀ = 1), the
§F use of CMP 102b; the regular-background form is owed.

* `norm_le_two_mul_of_norm_sub_le`: the ball (77) of radius `r` lies in the layered ball of radius
  `2 r` (the curl is a difference of two first differences at the base site), so the radius of
  Proposition 4 may be taken `a₃′ ≤ a₃ / 2` with `a₃` that of `towerFlatLinearizingMap_spec`;
* `norm_ofFun_const_le`: the witness — a constant field of size `r L^{-K}` satisfies both
  hypotheses (nonzero for a nonzero value).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The ball (77) of CMP 102b lies in the layered ball of twice the radius** (D.md:21, the domain
of Proposition 4; at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background
form is owed): a field `Z` with `‖Z(l)‖ ≤ r ℓ(l)⁻¹` on every link and first differences
`‖Z(x + e_μ, ν) - Z(x, ν)‖ ≤ r ℓ(x)⁻²` (the print's `|A′| < ε₃ (L^j η)^{-1}`,
`|∇A′| < ε₃ (L^j η)^{-2}`, hypotheses of the source) has layered norm `‖Z‖ ≤ 2 r`: the curl
`Z(x, μ) + Z(x + e_μ, ν) - Z(x + e_ν, μ) - Z(x, ν)` is the difference of two first differences at
the base site `x` (`curlC_eq_sub`). -/
theorem norm_le_two_mul_of_norm_sub_le {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (Z : ScaledSup (layerCurlScaling A L K N Ω))
    {r : ℝ} (hr : 0 ≤ r)
    (hZ : ∀ l, ‖ScaledSup.toFun Z l‖ ≤ r * (Multiscale.layerScale L K Ω l.site)⁻¹)
    (hgrad : ∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
      ‖ScaledSup.toFun Z ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun Z ⟨x, ν⟩‖ ≤
        r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) :
    ‖Z‖ ≤ 2 * r := by
  refine (CurlNorm.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
      l.site
    calc ‖ScaledSup.toFun Z l‖ ≤ r * (Multiscale.layerScale L K Ω l.site)⁻¹ := hZ l
      _ ≤ 2 * r * (Multiscale.layerScale L K Ω l.site)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 hℓ).le
  · have h1 := hgrad p.site p.dir1 p.dir2
    have h2 := hgrad p.site p.dir2 p.dir1
    have e : curlC (Pi.single · 1) (ScaledSup.toFun Z) p =
        (ScaledSup.toFun Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
          ScaledSup.toFun Z ⟨p.site, p.dir2⟩) -
        (ScaledSup.toFun Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ -
          ScaledSup.toFun Z ⟨p.site, p.dir1⟩) := by
      rw [curlC_eq_sub]
      abel
    calc ‖curlC (Pi.single · 1) (ScaledSup.toFun Z) p‖
        ≤ ‖ScaledSup.toFun Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
            ScaledSup.toFun Z ⟨p.site, p.dir2⟩‖ +
          ‖ScaledSup.toFun Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ -
            ScaledSup.toFun Z ⟨p.site, p.dir1⟩‖ := by
          rw [e]
          exact norm_sub_le _ _
      _ ≤ r * (Multiscale.layerScale L K Ω p.site ^ 2)⁻¹ +
          r * (Multiscale.layerScale L K Ω p.site ^ 2)⁻¹ := add_le_add h1 h2
      _ = 2 * r * (Multiscale.layerScale L K Ω p.site)⁻¹ ^ 2 := by
          rw [inv_pow]
          ring

/-- **Witness of the hypotheses of `norm_le_two_mul_of_norm_sub_le`** (the ball (77) of CMP 102b):
for `L ≥ 1` and a value `a` with `‖a‖ ≤ r L^{-K}`, the constant field `a` has `‖Z(l)‖ ≤ r ℓ(l)⁻¹`
on every link (`ℓ ≤ L^K`) and vanishing first differences; it is nonzero for `a ≠ 0`. -/
theorem norm_ofFun_const_le {N K : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {r : ℝ} (hr : 0 ≤ r) {a : A} (ha : ‖a‖ ≤ r * ((L : ℝ) ^ K)⁻¹) :
    (∀ l, ‖ScaledSup.toFun (ScaledSup.ofFun (layerCurlScaling A L K N Ω)
        (fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ a)) l‖ ≤
        r * (Multiscale.layerScale L K Ω l.site)⁻¹) ∧
      ∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
        ‖ScaledSup.toFun (ScaledSup.ofFun (layerCurlScaling A L K N Ω)
            (fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ a)) ⟨x + Pi.single μ 1, ν⟩ -
          ScaledSup.toFun (ScaledSup.ofFun (layerCurlScaling A L K N Ω)
            (fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ a)) ⟨x, ν⟩‖ ≤
          r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  refine ⟨fun l ↦ ?_, fun x μ ν ↦ ?_⟩
  · have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
      l.site
    have hle : Multiscale.layerScale L K Ω l.site ≤ (L : ℝ) ^ K :=
      pow_le_pow_right₀ hL1 (Multiscale.layer_le K Ω l.site)
    rw [ScaledSup.toFun_ofFun]
    exact ha.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hℓ hle) hr)
  · have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) x
    rw [ScaledSup.toFun_ofFun, sub_self, norm_zero]
    positivity

end LatticeGauge
