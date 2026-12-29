/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexGauge

/-!
# The new average of a pure gauge at the flat background: no contour weight enters

At the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, (63), (89), (105) (extract 1103942283 C l.103, l.259, l.369) and
CMP 109 (0.4): the new average of one step is
`n(c₋′)⁻¹ M(V)_c n(c₊′)`, `n(y) = exp (∑_n L^{-d} ∑_{Γ ∈ F_n} |F_n|⁻¹ log (V(Γ) V₀(Γ)⁻¹))`
(`stepNewAverageUnits`, `relativeLogAverageUnits`, the contour weights `|F_n|⁻¹` of
`contourAverage`). At `V₀ = 1` and a pure gauge `V = 1^g` the relative contour variable of every
contour `Γ` of `F_n` from `y` is `g(y) g(y + n)⁻¹` (it depends on the end point only), so the
contour weights drop out for every contour choice `F`, and the loops of the block average are `1`.
This is the first step of the witness route for a non-zero remainder of the chart of (0.4): the
value of the chart at the field `−i log (1^g)` is read off these closed forms.

* `relativeLogAverageUnits_one_gaugeTransform_one` — the relative logarithmic average.
* `unitBlockAverage_gaugeTransform_one` — the block average `g(y) g(y + L e_μ)⁻¹`.
* `stepNewAverageUnits_one_gaugeTransform_one` — the new average of one step.
* `stepNewAverageUnits_one_gaugeTransform_one_eq_gaugeTransform` — it is the pure gauge `1^ĝ` of
  the averaged gauge `ĝ(z) = exp (−R(y_z)) g(y_z)`.
-/

@[expose] public section

open Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Units

variable {X : Type*} [AddCommGroup X] (e : ι → X)

/-- **At the flat background the relative contour average of a pure gauge does not see the
contours** (CMP 98 (105) at `V₀ = 1`, extract 1103942283 C l.369; CMP 109 (0.4); the flat-tier
sentence: at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form
is owed): for every contour choice `F` (`IsContourChoice`: nonempty subfamilies of
`contourFamily`) and every gauge `g` with values in the units, the relative logarithmic average of
`1^g` at `y` is `∑_{n ∈ blockOffsets L} L^{-d} log (g(y) g(y + ∑ n_ν e_ν)⁻¹)`: the contour weights
`|F_n|⁻¹` sum to one over the contours of `F_n`, all of which end at `y + n`. -/
theorem relativeLogAverageUnits_one_gaugeTransform_one {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (L : ℕ) (g : X → Aˣ) (y : X) :
    relativeLogAverageUnits e F L 1 (gaugeTransform LatticeLink.site (LatticeLink.target e) g 1)
        y =
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        localLog ℂ A ((g y * (g (y + ∑ ν, n ν • e ν))⁻¹ : Aˣ) : A) := by
  simp only [relativeLogAverageUnits, contourAverage]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  have hΓ : ∀ Γ ∈ F n, ((Finset.card (F n) : ℝ))⁻¹ •
      localLog ℂ A ((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) g 1)
        y Γ * (pathHolonomy e (1 : LatticeLink X ι → Aˣ) y Γ)⁻¹ : Aˣ) : A) =
      ((Finset.card (F n) : ℝ))⁻¹ • localLog ℂ A ((g y * (g (y + ∑ ν, n ν • e ν))⁻¹ : Aˣ) : A) := by
    intro Γ hΓ
    rw [pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily ((hF n).2 hΓ)]
    simp only [pathHolonomy_one, inv_one, mul_one]
  rw [Finset.sum_congr rfl hΓ, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (hF n).1)), one_smul]

/-- **At the flat background the block average of a pure gauge is the transport along the coarse
link** (CMP 109 (0.4), `unitBlockAverage`; the flat-tier sentence: at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed): every loop of the double
contour average closes at `y` (`pathEnd_blockLoopWord`), so its transport in `1^g` is `1` and its
logarithm `0`, and the block average of `1^g` at `y` in the direction `μ` is
`g(y) g(y + L e_μ)⁻¹`. -/
theorem unitBlockAverage_gaugeTransform_one (L : ℕ) (g : X → Aˣ) (y : X) (μ : ι) :
    unitBlockAverage e L (gaugeTransform LatticeLink.site (LatticeLink.target e) g 1) y μ =
      g y * (g (y + L • e μ))⁻¹ := by
  have hloop : ∀ t ∈ loopIndex (ι := ι) L, (loopWeight L t : ℂ) •
      localLog ℂ A ((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) g 1)
        y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) = 0 := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := mem_loopIndex.1 ht
    rw [pathHolonomy_gaugeTransform, pathEnd_blockLoopWord h1 h2, pathHolonomy_one, mul_one,
      mul_inv_cancel, Units.val_one, (localLog_spec ℂ A).2.1, smul_zero]
  rw [unitBlockAverage, Finset.sum_eq_zero hloop, expUnit_zero, one_mul,
    pathHolonomy_gaugeTransform, pathEnd_replicate, pathHolonomy_one, mul_one]

end Units

/-- **The new average of one step at a pure gauge at the flat background** (CMP 98 (63), (89),
(105), extract 1103942283 C l.103, l.259, l.369; CMP 109 (0.4); the flat-tier sentence: at the
flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed): for
every contour choice `F`, every gauge `g` of the torus `(ℤ/LM)^d` with values in the units and
every coarse link `c`, with `y₋`, `y₊` the centres of the blocks of the end points of `c`,
`V̄_c(1^g) = exp (−R(y₋)) g(y₋) g(y₋ + L e_μ)⁻¹ exp (R(y₊))`,
`R(y) = ∑_{n ∈ blockOffsets L} L^{-d} log (g(y) g(y + n)⁻¹)`: no contour weight of `F` enters
(`relativeLogAverageUnits_one_gaugeTransform_one`, `unitBlockAverage_gaugeTransform_one`). It
is the case `V₀ = V = 1` of `stepNewAverageUnits_gaugeTransform_field` with the relative average
evaluated and without its hypothesis on `log` (at `V = 1` the loops are `1`). DOES NOT SHOW: a
non-zero remainder of the chart (the value of the chart at `−i log (1^g)` against its linear
part); that `C₁′ > 0` is needed. -/
theorem stepNewAverageUnits_one_gaugeTransform_one {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (L M : ℕ) (g : (ι → ZMod (L * M)) → Aˣ)
    (c : LatticeLink (ι → ZMod M) ι) :
    stepNewAverageUnits F L M 1
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1) c =
      expUnit (-∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A ((g (torusBlockCenter L M c.site) *
            (g (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1))⁻¹ : Aˣ) : A)) *
        (g (torusBlockCenter L M c.site) *
          (g (torusBlockCenter L M c.site + L • Pi.single c.dir 1))⁻¹) *
        expUnit (∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A ((g (torusBlockCenter L M (c.target (Pi.single · 1))) *
            (g (torusBlockCenter L M (c.target (Pi.single · 1)) +
              ∑ ν, n ν • Pi.single ν 1))⁻¹ : Aˣ) : A)) := by
  rw [stepNewAverageUnits, relativeLogAverageUnits_one_gaugeTransform_one _ hF,
    relativeLogAverageUnits_one_gaugeTransform_one _ hF, unitBlockAverage_gaugeTransform_one]

/-- **At the flat background the new average of a pure gauge is the pure gauge of the averaged
gauge** (CMP 98 (63), (89), (105), extract 1103942283 C l.103, l.259, l.369; CMP 109 (0.4); the
flat-tier sentence: at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed): for every contour choice `F`, every gauge `g` of the torus
`(ℤ/LM)^d` with values in the units and the coarse gauge `ĝ(z) = exp (−R(y_z)) g(y_z)`, `y_z` the
centre of the block of `z`, `R(y) = ∑_{n ∈ blockOffsets L} L^{-d} log (g(y) g(y + n)⁻¹)`, the new
average of `1^g` is `1^ĝ` (`stepNewAverageUnits_one_gaugeTransform_one`; the centre of the block of
`c₊` is `y₋ + L e_μ`, `torusBlockCenter_add_single`). DOES NOT SHOW: a non-zero remainder of the
chart; that `C₁′ > 0` is needed. -/
theorem stepNewAverageUnits_one_gaugeTransform_one_eq_gaugeTransform {L M : ℕ} [NeZero L]
    [NeZero M] {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (g : (ι → ZMod (L * M)) → Aˣ) (ĝ : (ι → ZMod M) → Aˣ)
    (hĝ : ∀ z, ĝ z = expUnit (-∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        localLog ℂ A ((g (torusBlockCenter L M z) *
          (g (torusBlockCenter L M z + ∑ ν, n ν • Pi.single ν 1))⁻¹ : Aˣ) : A)) *
      g (torusBlockCenter L M z)) :
    stepNewAverageUnits F L M 1
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) ĝ 1 := by
  funext c
  have hc : torusBlockCenter L M c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * M)) =
      torusBlockCenter L M (c.target (Pi.single · 1)) :=
    (torusBlockCenter_add_single c.site c.dir).symm
  rw [gaugeTransform_apply, Pi.one_apply, mul_one, stepNewAverageUnits_one_gaugeTransform_one hF,
    hĝ, hĝ, hc]
  simp only [expUnit_neg, mul_inv_rev, inv_inv, mul_assoc]

end LatticeGauge
