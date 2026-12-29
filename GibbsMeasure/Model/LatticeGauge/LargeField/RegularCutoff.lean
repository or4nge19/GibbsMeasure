/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.SystemSeminorm

/-!
# The cutoff of a region system: the `C²` reading and the multiplication clauses

`YM3/YM3_main.tex` @5d883a6 (YM3), lem:regular-cutoff (L21771–21800) and its proof
(L21802–21899): the cutoff `h` is "real and `C²` on an open neighborhood of its region, with
`|h| ≤ 1`, `ξ_y |∂h| ≤ ϑ⁻¹`, `ξ_y² |∂²h| ≤ ϑ⁻¹` on `𝖭^κ(y)`", and multiplication by `h` "is always
evaluated at index base points" (L21724–21725).

**The reading of `h` (labelled).** The carrier's cutoffs are functions on the doubled base points
`ι → ZMod (2 L^K N)` (`siteBase2`, `bondBase2`, `topBase2`, `rowBase2`; `PieceCutoffs`). Every use
of `h` in the source is through values at base points and differences along the segments joining
neighbouring base points (L21786–21794: "The line segments joining a site to an incident bond
midpoint, or joining neighboring indices of one component, lie in `𝖭(y)` at the output position.
The derivative assumptions therefore give …"). So the source's `h` is read as the restriction
`h = H ∘ doubledPoint ξ` of a function `H` on `ℝ^ι`, periodic with the torus period `ξ L^K N`,
whose derivative bounds hold on those segments; `abs_sub_le_of_norm_fderiv_le` is the first
derivative step (the mean value theorem on a segment of length `ξ`).

* `doubledPoint ξ p`: the physical point `(ξ/2) p` of a doubled base point;
  `doubledPoint_add_single`: a doubled step `2 e_ν` is the physical step `ξ e_ν` up to the period.
* `siteBase2_add_single`, `bondBase2_add_single`: a bare step `e_ν` is the doubled step `2 e_ν`.
* `abs_sub_le_of_norm_fderiv_le`: **the slope of the reading** `|h(p + 2e_ν) - h(p)| ≤ B ξ` when
  `‖DH‖ ≤ B` on the segment `[(ξ/2)p, (ξ/2)p + ξ e_ν]` (with the wrap-around of the torus); at the
  site base points and the bond midpoints: `abs_sub_siteBase2_le_of_norm_fderiv_le`,
  `abs_sub_bondBase2_le_of_norm_fderiv_le` (`B = ϑ⁻¹ ξ_y⁻¹` gives the discrete slopes below).
* `regionGradientOp_weightMul_apply`, `regionBondDifference_weightMul_apply`: the product rules
  `D(cv)(b) = c(b₊) Dv(b) + ξ⁻¹(c(b₊) - c(b₋)) v(b₋)` and `∇_ν(cA)(b) = c(b') ∇_ν A(b) +
  ξ⁻¹(c(b') - c(b)) A(b)` (`b'` the translated bond when inner, else `c(b) ∇_ν A(b)`).
* `regionSolutionSeminorm_regionBaseMul_le`: **`|hΨ|_y ≤ (1 + ϑ⁻¹)|Ψ|_y`**, and at `ϑ ≥ 1`
  `regionSolutionSeminorm_regionBaseMul_le_two`: **`|hΨ|_y ≤ 2|Ψ|_y`** (lem:regular-cutoff, last
  sentence; proof L21896–21898, "The product rule for a first difference, and `ϑ⁻¹ ≤ 1`"), and
  `regionForcingSeminorm_baseMul_le`: **`|hg|_y ≤ |g|_y`** ("the forcing norm contains no
  derivatives"), on every region system (in particular the local system of a piece,
  `localFifthSystem`, whose seminorms are those of the local sequence), under the discrete form of
  the hypotheses at `y`: `|h| ≤ 1` (every cutoff of the source has values in `[0, 1]`) and the
  slopes `|h(î') - h(î)| ≤ ϑ⁻¹ ξ ξ_y⁻¹` along the differences at `y` (L21792) — reduction of these
  two clauses to the discrete slopes; the slopes follow from the source's `ξ_y |∂h| ≤ ϑ⁻¹` by the
  slope lemmas above once the segments are known to lie in `𝖭(y)` (geometry of L21786–21790, owed
  with the weighted distance `d_𝐁`, Divergences row YM3-STEP-PROGRAMME [LOCAL-TREES]). Witness of
  the hypotheses: `regionCutoff_hypotheses_one` (`h = 1`).

Not here (owed, same row): the commutator bound `|ℂ_h Ψ|_y ≤ C_ℂ ϑ⁻¹ max_{d(y,z)≤ρ} |Ψ|_z` of
eq:regular-cutoff-bound and eq:regular-cutoff-laplacian-bounds (they need `d_𝐁`, `𝖭(y)`, the
second-derivative reading and the kernel bounds of lem:regular-local-inverse).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
  {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The reading of a cutoff on the doubled base points -/

section Reading

variable {T : ℕ}

/-- **The physical point of a doubled base point** `(ξ/2) p` (base points lie in `½ ℤ^ι`, written
in doubled bare coordinates, `PieceCutoffs`), at the bare spacing `ξ`. -/
noncomputable def doubledPoint (ξ : ℝ) (p : ι → ZMod (2 * T)) : ι → ℝ :=
  fun μ ↦ ξ / 2 * (p μ).val

omit [Fintype ι] in
/-- **A doubled step of `2` is a physical step of `ξ`, up to the torus period**: the physical point
of `p + 2 e_ν` is `(ξ/2) p + ξ e_ν`, or that minus the period `ξ T e_ν` at the wrap-around. -/
theorem doubledPoint_add_single [NeZero T] (ξ : ℝ) (p : ι → ZMod (2 * T)) (ν : ι) :
    doubledPoint ξ (p + Pi.single ν 2) = doubledPoint ξ p + Pi.single ν ξ ∨
      doubledPoint ξ (p + Pi.single ν 2) =
        doubledPoint ξ p + Pi.single ν ξ - Pi.single ν (ξ * T) := by
  have hT : 0 < T := NeZero.pos T
  have hlt : (p ν).val < 2 * T := ZMod.val_lt (p ν)
  have hval : (p ν + 2).val = ((p ν).val + 2) % (2 * T) := by
    rw [ZMod.val_add, ZMod.val_ofNat, Nat.add_mod_mod]
  have hoff : ∀ μ, μ ≠ ν → doubledPoint ξ (p + Pi.single ν 2) μ = doubledPoint ξ p μ := by
    intro μ hμ
    simp [doubledPoint, Pi.single_eq_of_ne hμ]
  rcases lt_or_ge ((p ν).val + 2) (2 * T) with h | h
  · refine Or.inl (funext fun μ ↦ ?_)
    by_cases hμ : μ = ν
    · subst hμ
      simp only [doubledPoint, Pi.add_apply, Pi.single_eq_same]
      rw [hval, Nat.mod_eq_of_lt h]
      push_cast
      ring
    · rw [hoff μ hμ, Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero]
  · refine Or.inr (funext fun μ ↦ ?_)
    by_cases hμ : μ = ν
    · subst hμ
      simp only [doubledPoint, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      have e : ((p μ).val + 2) % (2 * T) = (p μ).val + 2 - 2 * T := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      rw [hval, e, Nat.cast_sub h]
      push_cast
      ring
    · rw [hoff μ hμ, Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hμ,
        Pi.single_eq_of_ne hμ, add_zero, sub_zero]

/-- **The slope of the `C²` reading** (YM3 L21786–21794, the first derivative step): if
`h = H ∘ doubledPoint ξ` with `H` periodic of period `ξ T` in every coordinate, differentiable on
the segment `[(ξ/2)p, (ξ/2)p + ξ e_ν]` with `‖DH‖ ≤ B` there, then `|h(p + 2 e_ν) - h(p)| ≤ B ξ`
(the mean value theorem; the sup norm of `ξ e_ν` is `ξ`). -/
theorem abs_sub_le_of_norm_fderiv_le [NeZero T] {ξ B : ℝ} (hξ : 0 ≤ ξ)
    {H : (ι → ℝ) → ℝ} (hper : ∀ z μ, H (z + Pi.single μ (ξ * T)) = H z)
    (p : ι → ZMod (2 * T)) (ν : ι)
    (hd : ∀ w ∈ segment ℝ (doubledPoint ξ p) (doubledPoint ξ p + Pi.single ν ξ),
      DifferentiableAt ℝ H w ∧ ‖fderiv ℝ H w‖ ≤ B) :
    |H (doubledPoint ξ (p + Pi.single ν 2)) - H (doubledPoint ξ p)| ≤ B * ξ := by
  have hstep : H (doubledPoint ξ (p + Pi.single ν 2)) = H (doubledPoint ξ p + Pi.single ν ξ) := by
    rcases doubledPoint_add_single ξ p ν with e | e
    · rw [e]
    · have h' := hper (doubledPoint ξ p + Pi.single ν ξ - Pi.single ν (ξ * T)) ν
      rw [sub_add_cancel] at h'
      rw [e]
      exact h'.symm
  rw [hstep, ← Real.norm_eq_abs]
  have key := (convex_segment (doubledPoint ξ p)
    (doubledPoint ξ p + Pi.single ν ξ)).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hd w hw).1) (fun w hw ↦ (hd w hw).2) (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)
  rwa [add_sub_cancel_left, Pi.norm_single, Real.norm_of_nonneg hξ] at key

end Reading

/-! ### Base points under a bare step -/

section Base

variable (L N K)

omit [Fintype ι] in
/-- **A bare step `e_ν` is the doubled step `2 e_ν`** at the site base points. -/
theorem siteBase2_add_single (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    siteBase2 L N K (x + Pi.single ν 1) = siteBase2 L N K x + Pi.single ν 2 := by
  funext μ
  by_cases hμ : μ = ν
  · subst hμ
    simp only [siteBase2, Pi.add_apply, Pi.single_eq_same]
    rw [show ((2 * (x μ).val : ℕ) : ZMod (2 * towerSize L N K)) + 2 =
      ((2 * (x μ).val + 2 : ℕ) : ZMod (2 * towerSize L N K)) by norm_cast,
      ZMod.natCast_eq_natCast_iff', ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
      Nat.mul_mod_mul_left, Nat.mod_mod, show 2 * (x μ).val + 2 = 2 * ((x μ).val + 1) by ring,
      Nat.mul_mod_mul_left]
  · simp [siteBase2, Pi.single_eq_of_ne hμ]

omit [Fintype ι] in
/-- **A bare step `e_ν` is the doubled step `2 e_ν`** at the bond midpoints: the midpoint of
`⟨x + e_ν, μ⟩` is that of `⟨x, μ⟩` plus `2 e_ν`. -/
theorem bondBase2_add_single (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (ν : ι) :
    bondBase2 L N K ⟨b.site + Pi.single ν 1, b.dir⟩ = bondBase2 L N K b + Pi.single ν 2 := by
  simp only [bondBase2, siteBase2_add_single]
  abel

/-- **The site slope of the `C²` reading** (YM3 L21786–21794 at a bond `⟨x, ν⟩`): if
`h = H ∘ doubledPoint ξ`, `H` periodic of period `ξ L^K N`, with `‖DH‖ ≤ B` on the segment from
`x` to `x + ξ e_ν`, then `|h(x + e_ν) - h(x)| ≤ B ξ` at the site base points. -/
theorem abs_sub_siteBase2_le_of_norm_fderiv_le {ξ B : ℝ} (hξ : 0 ≤ ξ) {H : (ι → ℝ) → ℝ}
    (hper : ∀ z μ, H (z + Pi.single μ (ξ * towerSize L N K)) = H z)
    (x : ι → ZMod (towerSize L N K)) (ν : ι)
    (hd : ∀ w ∈ segment ℝ (doubledPoint ξ (siteBase2 L N K x))
      (doubledPoint ξ (siteBase2 L N K x) + Pi.single ν ξ),
      DifferentiableAt ℝ H w ∧ ‖fderiv ℝ H w‖ ≤ B) :
    |H (doubledPoint ξ (siteBase2 L N K (x + Pi.single ν 1))) -
      H (doubledPoint ξ (siteBase2 L N K x))| ≤ B * ξ := by
  rw [siteBase2_add_single]
  exact abs_sub_le_of_norm_fderiv_le hξ hper _ ν hd

/-- **The bond slope of the `C²` reading** (YM3 L21786–21794 between neighbouring bonds of one
component): `|h(b + e_ν) - h(b)| ≤ B ξ` at the bond midpoints when `‖DH‖ ≤ B` on the segment. -/
theorem abs_sub_bondBase2_le_of_norm_fderiv_le {ξ B : ℝ} (hξ : 0 ≤ ξ) {H : (ι → ℝ) → ℝ}
    (hper : ∀ z μ, H (z + Pi.single μ (ξ * towerSize L N K)) = H z)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (ν : ι)
    (hd : ∀ w ∈ segment ℝ (doubledPoint ξ (bondBase2 L N K b))
      (doubledPoint ξ (bondBase2 L N K b) + Pi.single ν ξ),
      DifferentiableAt ℝ H w ∧ ‖fderiv ℝ H w‖ ≤ B) :
    |H (doubledPoint ξ (bondBase2 L N K ⟨b.site + Pi.single ν 1, b.dir⟩)) -
      H (doubledPoint ξ (bondBase2 L N K b))| ≤ B * ξ := by
  rw [bondBase2_add_single]
  exact abs_sub_le_of_norm_fderiv_le hξ hper _ ν hd

end Base

/-! ### The product rules of a region and the multiplication clauses -/

section Leibniz

variable (L N K)

/-- **The product rule of the region gradient** (YM3 L19256–19266): `D(c v)(b) = c(b₊) Dv(b) +
ξ⁻¹ (c(b₊) - c(b₋)) v(b₋)`. -/
theorem regionGradientOp_weightMul_apply (Y : Finset (ι → ZMod (towerSize L N K))) (ξ : ℝ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) (c : ↥Y → ℂ)
    (f : ↥Y → tracelessSubmodule n) (b : ↥(innerBonds (Pi.single · 1) Y)) :
    regionGradientOp (Pi.single · 1) Y ξ U (weightMul n c f) b =
      c (innerBondEnd (Pi.single · 1) b) • regionGradientOp (Pi.single · 1) Y ξ U f b +
        (((ξ⁻¹ : ℝ) : ℂ) * (c (innerBondEnd (Pi.single · 1) b) -
          c (innerBondStart (Pi.single · 1) b))) • f (innerBondStart (Pi.single · 1) b) := by
  simp only [regionGradientOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, weightMul_apply, map_smul]
  module

/-- **The product rule of the bond difference** (YM3 L19254–19262 on the zero extension): at an
inner bond `b` and a direction `ν`, `∇_ν(c A)(b) = c(b') ∇_ν A(b) + ξ⁻¹ (c(b') - c(b)) A(b)` when
the translated bond `b' = ⟨b₋ + e_ν, dir b⟩` is inner, and `c(b) ∇_ν A(b)` otherwise. -/
theorem regionBondDifference_weightMul_apply (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (c : ↥(innerBonds (Pi.single · 1) (Ω 0)) → ℂ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (b : ↥(innerBonds (Pi.single · 1) (Ω 0))) (ν : ι) :
    regionBondDifference n Ω U (weightMul n c A) (b, ν) =
      if hb : (⟨b.1.site + Pi.single ν 1, b.1.dir⟩ : LatticeLink _ ι) ∈
          innerBonds (Pi.single · 1) (Ω 0) then
        c ⟨_, hb⟩ • regionBondDifference n Ω U A (b, ν) +
          ((((levelSpacing L K)⁻¹ : ℝ) : ℂ) * (c ⟨_, hb⟩ - c b)) • A b
      else c b • regionBondDifference n Ω U A (b, ν) := by
  have hb0 : innerExtend n (Pi.single · 1) (Ω 0) A b.1 = A b := by
    simp only [innerExtend, LinearMap.pi_apply, b.2, ↓reduceDIte, LinearMap.proj_apply]
  have hc0 : innerExtend n (Pi.single · 1) (Ω 0) (weightMul n c A) b.1 = c b • A b := by
    simp only [innerExtend, LinearMap.pi_apply, b.2, ↓reduceDIte, LinearMap.proj_apply,
      weightMul_apply]
  split_ifs with hb
  · have h1 : innerExtend n (Pi.single · 1) (Ω 0) A ⟨b.1.site + Pi.single ν 1, b.1.dir⟩ =
        A ⟨_, hb⟩ := by
      simp only [innerExtend, LinearMap.pi_apply, hb, ↓reduceDIte, LinearMap.proj_apply]
    have h2 : innerExtend n (Pi.single · 1) (Ω 0) (weightMul n c A)
        ⟨b.1.site + Pi.single ν 1, b.1.dir⟩ = c ⟨_, hb⟩ • A ⟨_, hb⟩ := by
      simp only [innerExtend, LinearMap.pi_apply, hb, ↓reduceDIte, LinearMap.proj_apply,
        weightMul_apply]
    simp only [regionBondDifference, LinearMap.pi_apply, LinearMap.comp_apply, covariantDifference,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply, h1, h2, hb0, hc0, map_smul]
    module
  · have h1 : innerExtend n (Pi.single · 1) (Ω 0) A ⟨b.1.site + Pi.single ν 1, b.1.dir⟩ = 0 := by
      simp only [innerExtend, LinearMap.pi_apply, hb, ↓reduceDIte, LinearMap.zero_apply]
    have h2 : innerExtend n (Pi.single · 1) (Ω 0) (weightMul n c A)
        ⟨b.1.site + Pi.single ν 1, b.1.dir⟩ = 0 := by
      simp only [innerExtend, LinearMap.pi_apply, hb, ↓reduceDIte, LinearMap.zero_apply]
    simp only [regionBondDifference, LinearMap.pi_apply, LinearMap.comp_apply, covariantDifference,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply, h1, h2, hb0, hc0, map_zero]
    module

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The Leibniz combination** `|a X + k Y| ≤ |X| + B |Y|` for `|a| ≤ 1`, `|k| ≤ B`. -/
theorem norm_smul_add_smul_le {a k : ℂ} {X Y : tracelessSubmodule n} {B : ℝ} (ha : ‖a‖ ≤ 1)
    (hk : ‖k‖ ≤ B) : ‖a • X + k • Y‖ ≤ ‖X‖ + B * ‖Y‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] [Fintype n] [DecidableEq n] in
/-- **The rescaled cutoff difference**: `|ξ⁻¹ (a - b)| ≤ ϑ⁻¹ η⁻¹` when `|a - b| ≤ ϑ⁻¹ ξ / η`
(the slope `k_ν` of L21734–21736 against `ϑ⁻¹ ξ_y⁻¹`, L21792–21794). -/
theorem norm_inv_mul_sub_le {ξ η ϑ a b : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (h : |a - b| ≤ ϑ⁻¹ * ξ / η) : ‖((ξ⁻¹ : ℝ) : ℂ) * ((a : ℂ) - b)‖ ≤ ϑ⁻¹ * |η|⁻¹ := by
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_inv, abs_of_pos hξ, abs_of_pos hη]
  calc ξ⁻¹ * |a - b| ≤ ξ⁻¹ * (ϑ⁻¹ * ξ / η) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hξ.le)
    _ = ϑ⁻¹ * η⁻¹ * (ξ⁻¹ * ξ) := by ring
    _ = ϑ⁻¹ * η⁻¹ := by rw [inv_mul_cancel₀ hξ.ne', mul_one]

variable (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))

/-- **`|hΨ|_{𝐔,y} ≤ (1 + ϑ⁻¹)|Ψ|_{𝐔,y}` on a region system** (lem:regular-cutoff, last clause,
YM3 L21799–21800; proof L21896–21898, "The product rule for a first difference"): reduction to
the discrete form of the hypotheses at `y` — `|h| ≤ 1` (every cutoff of the source has values in
`[0, 1]`) and the slopes `|h(b₊) - h(b₋)| ≤ ϑ⁻¹ ξ ξ_y⁻¹` at the bonds over `y` (site base
points) and `|h(b') - h(b)| ≤ ϑ⁻¹ ξ ξ_y⁻¹` between a bond over `y` and its inner translate `b'`
(midpoints). These are the bounds `|k_ν(x)| ≤ ϑ⁻¹ ξ_y⁻¹` of L21792; from the source's
`ξ_y |∂h| ≤ ϑ⁻¹` on `𝖭(y)` they follow by `abs_sub_siteBase2_le_of_norm_fderiv_le`,
`abs_sub_bondBase2_le_of_norm_fderiv_le` once the segments lie in `𝖭(y)` (owed geometry). Any
ambient region `amb`, in particular the local system of a piece. -/
theorem regionSolutionSeminorm_regionBaseMul_le (amb : Finset (ι → ZMod (towerSize L N K)))
    (P : Pair ι n (BareSite ι L N K)) (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (y : TopIndex ι L N K Ω) (hh : ∀ p, |h p| ≤ 1)
    (hsite : ∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)), bondPosition Ω b = y →
      |h (siteBase2 L N K (b.1.site + Pi.single b.1.dir 1)) - h (siteBase2 L N K b.1.site)| ≤
        ϑ⁻¹ * levelSpacing L K / levelSpacing L y.1)
    (hbond : ∀ (b : ↥(innerBonds (Pi.single · 1) (Ω 0))) (ν : ι), bondPosition Ω b = y →
      (⟨b.1.site + Pi.single ν 1, b.1.dir⟩ : LatticeLink _ ι) ∈ innerBonds (Pi.single · 1) (Ω 0) →
      |h (bondBase2 L N K ⟨b.1.site + Pi.single ν 1, b.1.dir⟩) - h (bondBase2 L N K b.1)| ≤
        ϑ⁻¹ * levelSpacing L K / levelSpacing L y.1)
    (Ψ : RegionFifthSpace n L N K Ω) :
    regionSolutionSeminorm Ω amb P y (regionBaseMul L N K Ω h Ψ) ≤
      (1 + ϑ⁻¹) * regionSolutionSeminorm Ω amb P y Ψ := by
  have hξ : 0 < levelSpacing L K := levelSpacing_pos (NeZero.pos L) K
  have hη : 0 < levelSpacing L y.1 := levelSpacing_pos (NeZero.pos L) _
  have hn1 : ∀ p, ‖((h p : ℝ) : ℂ)‖ ≤ 1 := fun p ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hh p
  refine BackgroundSystem.solutionSeminorm_fifthMul_le _ _ _ y hϑ (fun _ ↦ hn1 _)
    (fun _ ↦ hn1 _) (fun _ ↦ hn1 _) (fun _ ↦ hn1 _) ?_ ?_ Ψ
  · intro f b hb
    exact ⟨innerBondStart (Pi.single · 1) b, hb,
      (congrArg norm (regionGradientOp_weightMul_apply L N K (Ω 0) (levelSpacing L K) P.1 _ f
        b)).trans_le (norm_smul_add_smul_le (hn1 _) (norm_inv_mul_sub_le hξ hη (hsite b hb)))⟩
  · rintro A ⟨b, ν⟩ hb
    refine ⟨b, hb, ?_⟩
    rw [regionBondDifference_weightMul_apply]
    split_ifs with hb'
    · exact norm_smul_add_smul_le (hn1 _) (norm_inv_mul_sub_le hξ hη (hbond b ν hb hb'))
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hn1 _)).trans
        (le_add_of_nonneg_right (by positivity))

/-- **`|hΨ|_y ≤ 2|Ψ|_y`** (lem:regular-cutoff, YM3 L21799–21800, at `ϑ ≥ 1`): the reduction
`regionSolutionSeminorm_regionBaseMul_le` with `1 + ϑ⁻¹ ≤ 2`. -/
theorem regionSolutionSeminorm_regionBaseMul_le_two (amb : Finset (ι → ZMod (towerSize L N K)))
    (P : Pair ι n (BareSite ι L N K)) (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) {ϑ : ℝ}
    (hϑ : 1 ≤ ϑ) (y : TopIndex ι L N K Ω) (hh : ∀ p, |h p| ≤ 1)
    (hsite : ∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)), bondPosition Ω b = y →
      |h (siteBase2 L N K (b.1.site + Pi.single b.1.dir 1)) - h (siteBase2 L N K b.1.site)| ≤
        ϑ⁻¹ * levelSpacing L K / levelSpacing L y.1)
    (hbond : ∀ (b : ↥(innerBonds (Pi.single · 1) (Ω 0))) (ν : ι), bondPosition Ω b = y →
      (⟨b.1.site + Pi.single ν 1, b.1.dir⟩ : LatticeLink _ ι) ∈ innerBonds (Pi.single · 1) (Ω 0) →
      |h (bondBase2 L N K ⟨b.1.site + Pi.single ν 1, b.1.dir⟩) - h (bondBase2 L N K b.1)| ≤
        ϑ⁻¹ * levelSpacing L K / levelSpacing L y.1)
    (Ψ : RegionFifthSpace n L N K Ω) :
    regionSolutionSeminorm Ω amb P y (regionBaseMul L N K Ω h Ψ) ≤
      2 * regionSolutionSeminorm Ω amb P y Ψ := by
  have hϑ0 : 0 < ϑ := one_pos.trans_le hϑ
  refine (regionSolutionSeminorm_regionBaseMul_le L N K Ω amb P h hϑ0 y hh hsite hbond Ψ).trans
    (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
  linarith [inv_le_one_of_one_le₀ hϑ]

/-- **`|hg|_y ≤ |g|_y` on a region system** (lem:regular-cutoff, YM3 L21800; L21898: "the forcing
norm contains no derivatives"): multiplication of `g = (f₁, …, f₈; X₅)` by `h` at the base
points, `|h| ≤ 1`. -/
theorem regionForcingSeminorm_baseMul_le (h : (ι → ZMod (2 * towerSize L N K)) → ℝ)
    (hh : ∀ p, |h p| ≤ 1) (y : TopIndex ι L N K Ω)
    (g : RegionFifthSpace n L N K Ω × (↥(innerBonds (Pi.single · 1) (Ω 0)) →
      tracelessSubmodule n)) :
    regionForcingSeminorm n Ω y (regionBaseMul L N K Ω h g.1, weightMul n
        (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ (h (bondBase2 L N K b.1) : ℂ)) g.2) ≤
      regionForcingSeminorm n Ω y g := by
  have hn1 : ∀ p, ‖((h p : ℝ) : ℂ)‖ ≤ 1 := fun p ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hh p
  exact BackgroundSystem.forcingSeminorm_fifthMul_le _ y (fun _ ↦ hn1 _) (fun _ ↦ hn1 _)
    (fun _ ↦ hn1 _) (fun _ ↦ hn1 _) g

omit [Fintype n] [DecidableEq n] in
/-- **The curvature of the cutoff from its slope differences** (YM3 L21740–21743, L21792–21796):
if `|k_ν(x) - k_ν(x - ξ e_ν)| ≤ ξ B` for every direction (a missing bond contributing `0`), then
`|𝖼^h(x)| ≤ d B`, `d = #ι`. -/
theorem norm_regionCutoffCurvature_le (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) (x : ↥(Ω 0))
    {B : ℝ} (hk : ∀ ν, ‖(if hb : (⟨x.1, ν⟩ : LatticeLink _ ι) ∈ innerBonds (Pi.single · 1) (Ω 0)
      then regionCutoffSlope L N K Ω h ⟨_, hb⟩ else 0) -
      (if hb : (⟨x.1 - Pi.single ν 1, ν⟩ : LatticeLink _ ι) ∈ innerBonds (Pi.single · 1) (Ω 0)
      then regionCutoffSlope L N K Ω h ⟨_, hb⟩ else 0)‖ ≤ levelSpacing L K * B) :
    ‖regionCutoffCurvature L N K Ω h x‖ ≤ Fintype.card ι * B := by
  have hξ : 0 < levelSpacing L K := levelSpacing_pos (NeZero.pos L) K
  rw [regionCutoffCurvature, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hξ)]
  calc (levelSpacing L K)⁻¹ * ‖∑ ν, _‖ ≤ (levelSpacing L K)⁻¹ * ∑ ν : ι, levelSpacing L K * B :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun ν _ ↦ hk ν))
          (inv_nonneg.2 hξ.le)
    _ = Fintype.card ι * B := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        field_simp

/-- **The curvature clause of eq:regular-cutoff-laplacian-bounds at its own position** (YM3
L21814–21820, second line, the term `|𝖼^h f|_{s-2;y}`; with the slope differences
`ξ⁻¹ |k_ν(x) - k_ν(x - ξ e_ν)| ≤ ϑ⁻¹ ξ_y⁻²` of L21792–21794 at the sites over `y`):
`|𝖼^h f|_{-(j+2);y} ≤ d ϑ⁻¹ |f|_{-j;y}` (`d = #ι`, the source's `C`; `z = y` in its maximum). The
slope differences follow from `ξ_y² |∂²h| ≤ ϑ⁻¹` on `𝖭(y)` (owed, second-derivative reading and
geometry). -/
theorem scaledSeminorm_regionCutoffCurvature_le (h : (ι → ZMod (2 * towerSize L N K)) → ℝ)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (y : TopIndex ι L N K Ω) (j : ℕ)
    (hk : ∀ x : ↥(Ω 0), sitePosition Ω x = y → ∀ ν, ‖(if hb : (⟨x.1, ν⟩ : LatticeLink _ ι) ∈
      innerBonds (Pi.single · 1) (Ω 0) then regionCutoffSlope L N K Ω h ⟨_, hb⟩ else 0) -
      (if hb : (⟨x.1 - Pi.single ν 1, ν⟩ : LatticeLink _ ι) ∈ innerBonds (Pi.single · 1) (Ω 0)
      then regionCutoffSlope L N K Ω h ⟨_, hb⟩ else 0)‖ ≤
        levelSpacing L K * (ϑ⁻¹ * (levelSpacing L y.1 ^ 2)⁻¹))
    (f : ↥(Ω 0) → tracelessSubmodule n) :
    scaledSeminorm n (regionPositions Ω).site (regionPositions Ω).scale (j + 2) y
        (weightMul n (regionCutoffCurvature L N K Ω h) f) ≤
      Fintype.card ι * ϑ⁻¹ *
        scaledSeminorm n (regionPositions Ω).site (regionPositions Ω).scale j y f := by
  have hη : 0 < levelSpacing L y.1 := levelSpacing_pos (NeZero.pos L) _
  refine scaledSeminorm_weightMul_le_of_norm_le _ _ j 2 y (by positivity) (fun x hx ↦ ?_) f
  have h1 := norm_regionCutoffCurvature_le L N K Ω h x (hk x hx)
  change |levelSpacing L y.1| ^ 2 * _ ≤ _
  rw [abs_of_pos hη]
  calc levelSpacing L y.1 ^ 2 * ‖regionCutoffCurvature L N K Ω h x‖
      ≤ levelSpacing L y.1 ^ 2 * (Fintype.card ι * (ϑ⁻¹ * (levelSpacing L y.1 ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Fintype.card ι * ϑ⁻¹ := by field_simp

omit [Fintype n] [DecidableEq n] in
/-- **Witness of the cutoff hypotheses**: the constant cutoff `h = 1` satisfies `|h| ≤ 1` and both
slope bounds, at every `ϑ > 0` and every top. -/
theorem regionCutoff_hypotheses_one {ϑ : ℝ} (hϑ : 0 < ϑ) (y : TopIndex ι L N K Ω) :
    (∀ p : ι → ZMod (2 * towerSize L N K), |(fun _ ↦ (1 : ℝ)) p| ≤ 1) ∧
    (∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)), bondPosition Ω b = y →
      |(fun _ ↦ (1 : ℝ)) (siteBase2 L N K (b.1.site + Pi.single b.1.dir 1)) -
        (fun _ ↦ (1 : ℝ)) (siteBase2 L N K b.1.site)| ≤
          ϑ⁻¹ * levelSpacing L K / levelSpacing L y.1) ∧
    (∀ (b : ↥(innerBonds (Pi.single · 1) (Ω 0))) (ν : ι), bondPosition Ω b = y →
      (⟨b.1.site + Pi.single ν 1, b.1.dir⟩ : LatticeLink _ ι) ∈ innerBonds (Pi.single · 1) (Ω 0) →
      |(fun _ ↦ (1 : ℝ)) (bondBase2 L N K ⟨b.1.site + Pi.single ν 1, b.1.dir⟩) -
        (fun _ ↦ (1 : ℝ)) (bondBase2 L N K b.1)| ≤
          ϑ⁻¹ * levelSpacing L K / levelSpacing L y.1) := by
  have hξ : 0 < levelSpacing L K := levelSpacing_pos (NeZero.pos L) K
  have hη : 0 < levelSpacing L y.1 := levelSpacing_pos (NeZero.pos L) _
  have h0 : 0 ≤ ϑ⁻¹ * levelSpacing L K / levelSpacing L y.1 := by positivity
  refine ⟨fun _ ↦ by norm_num, fun _ _ ↦ ?_, fun _ _ _ _ ↦ ?_⟩ <;> simpa using h0

end Leibniz

end LatticeGauge.LargeField
