/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSup

/-!
# The curl-aware scaled norm of lattice gauge fields

For a positive scale function `sc` on the sites (the spacing of the fine lattice in units of the
spacing of the coarse level that reads the site: on nested domains `sc = L^{-j}` on `Ω_j`), the
**curl-aware norm** of a field `Z` on the links, with values in a C⋆-algebra `A`, is

  `‖Z‖_X = max (sup_l ‖Z(l)‖ / sc(l)) (sup_p ‖curl Z(p)‖ / sc(p)²)`,

`curl Z(p) = Z(l₁) + Z(l₂) - Z(l₃) - Z(l₄)` around the plaquette `p` (`curlC`, `curlC_eq_sub`),
`sc(l)`, `sc(p)` the scale at the base site. It is the scaled supremum norm `ScaledSup` of the
scaling data `curlScaling e sc` (weights `sc⁻¹` on the links and `sc⁻²` on the plaquettes, the
derivative `curlLinear e`). In physical units (`Z = η A`, fine spacing `η`, `sc = η / s_j` on
`Ω_j`) it is the norm `max (s_j |A|, s_j² |∇ ∧ A|)` of the research note RS6 (3.1), with the curl
in place of the full gradient: the curl is the component that the block averages preserve (the
curl of the linear block average is the average of the curls over the `L × L` squares,
`curlC_linearAverageC`), while the full gradient is not controlled by them (the contour terms of
the double-contour average).

* `curlLinear`, `curlCLM`: the curl as a `ℂ`-linear map of the fields, continuous for the
  supremum norms (`‖curl Z‖ ≤ 4 ‖Z‖`).
* `curlScaling`, `CurlNorm.norm_le_iff`: `‖Z‖_X ≤ r` iff `‖Z(l)‖ ≤ r sc(l)` on every link and
  `‖curl Z(p)‖ ≤ r sc(p)²` on every plaquette.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)

/-- **The curl as a `ℂ`-linear map** of fields with values in `A`. -/
noncomputable def curlLinear : (LatticeLink X ι → A) →ₗ[ℂ] (LatticePlaquette X ι → A) where
  toFun h := curlC e h
  map_add' h h' := funext fun p ↦ by
    simp only [Pi.add_apply, curlC_eq_sub]
    abel
  map_smul' c h := funext fun p ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, curlC_eq_sub, smul_sub, smul_add]

@[simp]
theorem curlLinear_apply (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    curlLinear e h p = curlC e h p :=
  rfl

/-- **The curl as a continuous linear map** for the supremum norms: `‖curl Z‖ ≤ 4 ‖Z‖`. -/
noncomputable def curlCLM [Fintype X] [Fintype ι] :
    (LatticeLink X ι → A) →L[ℂ] (LatticePlaquette X ι → A) :=
  (curlLinear e).mkContinuous 4 fun h ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ by
    rw [curlLinear_apply, curlC_eq_sub]
    have h₁ := norm_sub_le (h ⟨p.site, p.dir1⟩ + h ⟨p.site + e p.dir1, p.dir2⟩ -
      h ⟨p.site + e p.dir2, p.dir1⟩) (h ⟨p.site, p.dir2⟩)
    have h₂ := norm_sub_le (h ⟨p.site, p.dir1⟩ + h ⟨p.site + e p.dir1, p.dir2⟩)
      (h ⟨p.site + e p.dir2, p.dir1⟩)
    have h₃ := norm_add_le (h ⟨p.site, p.dir1⟩) (h ⟨p.site + e p.dir1, p.dir2⟩)
    linarith [norm_le_pi_norm h ⟨p.site, p.dir1⟩, norm_le_pi_norm h ⟨p.site + e p.dir1, p.dir2⟩,
      norm_le_pi_norm h ⟨p.site + e p.dir2, p.dir1⟩, norm_le_pi_norm h ⟨p.site, p.dir2⟩]

@[simp]
theorem curlCLM_apply [Fintype X] [Fintype ι] (h : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) : curlCLM e h p = curlC e h p :=
  rfl

/-- **The curl-aware scaling** of a positive scale function `sc` on the sites: weights `sc⁻¹` on
the links and `sc⁻²` on the plaquettes, read at the base site, with the curl as derivative. -/
noncomputable def curlScaling (sc : X → ℝ) (hsc : ∀ x, 0 < sc x) :
    ScaledSupData ℂ (LatticeLink X ι) (LatticePlaquette X ι) A where
  weight l := (sc l.site)⁻¹
  weight_pos l := inv_pos.2 (hsc _)
  derWeight p := ((sc p.site) ^ 2)⁻¹
  derWeight_nonneg p := by have := hsc p.site; positivity
  der := curlLinear e

namespace CurlNorm

variable [Fintype X] [Fintype ι] {e} {sc : X → ℝ} {hsc : ∀ x, 0 < sc x}

/-- **The curl-aware norm is at most `r`** iff `‖Z(l)‖ ≤ r sc(l)` on the links and
`‖curl Z(p)‖ ≤ r sc(p)²` on the plaquettes. -/
theorem norm_le_iff {Z : ScaledSup (curlScaling (A := A) e sc hsc)} {r : ℝ} (hr : 0 ≤ r) :
    ‖Z‖ ≤ r ↔ (∀ l, ‖ScaledSup.toFun Z l‖ ≤ r * sc l.site) ∧
      ∀ p, ‖curlC e (ScaledSup.toFun Z) p‖ ≤ r * sc p.site ^ 2 := by
  rw [ScaledSup.norm_le_iff hr]
  refine and_congr (forall_congr' fun l ↦ ?_) (forall_congr' fun p ↦ ?_)
  · have h := hsc l.site
    change (sc l.site)⁻¹ * _ ≤ r ↔ _
    rw [inv_mul_le_iff₀ h, mul_comm]
  · have h : 0 < sc p.site ^ 2 := by have := hsc p.site; positivity
    change ((sc p.site) ^ 2)⁻¹ * ‖curlC e _ p‖ ≤ r ↔ _
    rw [inv_mul_le_iff₀ h, mul_comm]

end CurlNorm

end LatticeGauge
