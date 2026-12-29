/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMean
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanUnitary

/-!
# The averaged contour variables and the loops of (0.12) on the mean in a Lie algebra

T. Bałaban, CMP 109 (1987), (0.11)–(0.12), built on the mean (0.10) in a Lie algebra `𝔤`
(`NormedSpace.lieExpMean 𝔤`), on a lattice `X` with unit vectors `e` and a field `U` of unitaries
of a C⋆-algebra `A`:

* `LatticeGauge.contourLieMean 𝔤 e U y n`: the averaged contour variable
  `𝐔(y, x) = M({U(Γ)}_{Γ ∈ G(y, x)})` (0.11), `x = y + ∑ n μ e μ`, the mean in `𝔤` of the
  transports along the contours of `contourFamily n` from `y`;
* `LatticeGauge.lieMeanBlockLoop 𝔤 e L U y μ n`: the loop of (0.12) through the site `x` of the
  block of `y`, for the coarse link `c` from `y` to `y' = y + L e μ`:
  `𝐔(y, x) U([x, x']) 𝐔(x', y') U(-c)`, `x' = x + L e μ`, with `𝐔(x', y')` the averaged contour
  variable of the contours of `contourFamily (-n)` from `x'` (they end at `y'`);
* `LatticeGauge.contourLieMean_neg`: `𝐔(x', y')` is the mean of the inverse transports along the
  contours from `y'` to `x'` (the contours from `x'` to `y'` are their reversals,
  `LatticeGauge.contourFamilyNegEquiv`), and `LatticeGauge.mem_lieExpMeanDomain_neg_iff`;
* `LatticeGauge.coe_barycentricBlockLoop_eq_lieMeanBlockLoop`: where the carrier's averaged
  contour variable `contourBarycenter r ε` from `y` is the mean in `𝔤` and the adjoint of the one
  from `y'` is the mean in `𝔤` of the adjoint transports, the carrier's loop of (0.12)
  (`barycentricBlockLoop`) is the loop on the means;
* `LatticeGauge.contourLieMean_gaugeTransform` (CMP 109 (0.6) at (0.11)): on the domain of the
  mean the averaged contour variable from `y` with offset `m` is conjugated by the frames at `y`
  and at `y + ∑ m ν e ν` (`NormedSpace.lieExpMean_unitary_mul`, `NormedSpace.lieExpMean_mul_right`),
  for a Lie algebra invariant under unitary conjugation, and the domain is kept;
  `LatticeGauge.lieMeanBlockLoop_gaugeTransform`: the (0.12) loop on the means is conjugated by
  the frame at `y`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {X ι A R : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] [Semiring R] [Module R A]

/-- **The averaged contour variable on the mean in `𝔤`** (CMP 109 (0.11)):
`𝐔(y, y + ∑ n μ e μ)`, the mean `lieExpMean 𝔤` of the transports along the contours of
`contourFamily n` from `y`. -/
noncomputable def contourLieMean [AddGroup X] (𝔤 : Submodule R A) (e : ι → X)
    (U : LatticeLink X ι → unitary A) (y : X) (n : ι → ℤ) : A :=
  lieExpMean 𝔤 (fun Γ : contourFamily n ↦ ((pathHolonomy e U y Γ : unitary A) : A))

variable [AddCommGroup X]

/-- **The loop of (0.12) on the means in `𝔤`** (CMP 109 (0.12)) through the site
`x = y + ∑ n ν e ν` of the block of `y`, for the coarse link `c` from `y` to `y' = y + L e μ`:
`𝐔(y, x) U([x, x']) 𝐔(x', y') U(-c)`, with `x' = x + L e μ`, the averaged contour variables
`contourLieMean 𝔤` of the contours of `contourFamily n` from `y` and of `contourFamily (-n)` from
`x'`, and `U(-c)` the inverse of the transport along the straight path from `y` to `y'`. -/
noncomputable def lieMeanBlockLoop (𝔤 : Submodule R A) (e : ι → X) (L : ℕ)
    (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) (n : ι → ℤ) : A :=
  contourLieMean 𝔤 e U y n *
    ((pathHolonomy e U (y + ∑ ν, n ν • e ν) (List.replicate L (μ, true)) : unitary A) : A) *
      contourLieMean 𝔤 e U (y + ∑ ν, n ν • e ν + L • e μ) (-n) *
        (((pathHolonomy e U y (List.replicate L (μ, true)))⁻¹ : unitary A) : A)

/-- **Reversal of the contours** `contourFamily n ≃ contourFamily (-n)`, `Γ ↦ Γ⁻¹`
(`invRev_mem_contourFamily_iff`). -/
def contourFamilyNegEquiv (n : ι → ℤ) : contourFamily n ≃ contourFamily (-n) where
  toFun Γ := ⟨FreeGroup.invRev Γ, invRev_mem_contourFamily_iff.2 Γ.2⟩
  invFun Γ := ⟨FreeGroup.invRev Γ,
    invRev_mem_contourFamily_iff.1 (by rw [FreeGroup.invRev_invRev]; exact Γ.2)⟩
  left_inv Γ := Subtype.ext FreeGroup.invRev_invRev
  right_inv Γ := Subtype.ext FreeGroup.invRev_invRev

/-- **The transports along the reversed contours are the adjoints**: from
`x = y + ∑ n μ e μ` along `Γ⁻¹` is the inverse of the transport from `y` along `Γ`. -/
theorem pathHolonomy_comp_contourFamilyNegEquiv (e : ι → X) (U : LatticeLink X ι → unitary A)
    (y : X) (n : ι → ℤ) :
    (fun Γ : contourFamily (-n) ↦
        ((pathHolonomy e U (y + ∑ μ, n μ • e μ) Γ : unitary A) : A)) ∘ contourFamilyNegEquiv n =
      fun Γ : contourFamily n ↦ star ((pathHolonomy e U y Γ : unitary A) : A) := by
  ext1 Γ
  simp only [Function.comp_apply, contourFamilyNegEquiv, Equiv.coe_fn_mk]
  rw [← pathEnd_of_mem_contourFamily Γ.2 y, pathHolonomy_invRev, ← Unitary.star_eq_inv,
    Unitary.coe_star]

/-- **The averaged contour variable of the reversed contours** (CMP 109 (0.11) at `G(x, y)`): the
contours of `contourFamily (-n)` from `x = y + ∑ n μ e μ` are the reversals of the contours of
`contourFamily n` from `y`, so `𝐔(x, y)` is the mean of the adjoint (inverse) transports. On and
off the domain of the mean (`NormedSpace.lieExpMean_comp_equiv`). -/
theorem contourLieMean_neg (𝔤 : Submodule R A) (e : ι → X) (U : LatticeLink X ι → unitary A)
    (y : X) (n : ι → ℤ) :
    contourLieMean 𝔤 e U (y + ∑ μ, n μ • e μ) (-n) =
      lieExpMean 𝔤 (fun Γ : contourFamily n ↦ star ((pathHolonomy e U y Γ : unitary A) : A)) := by
  rw [contourLieMean, ← pathHolonomy_comp_contourFamilyNegEquiv, lieExpMean_comp_equiv]

/-- **The reversed contours are in the domain of the mean iff the adjoint transports are.** -/
theorem mem_lieExpMeanDomain_neg_iff (𝔤 : Submodule R A) (e : ι → X)
    (U : LatticeLink X ι → unitary A) (y : X) (n : ι → ℤ) :
    (fun Γ : contourFamily (-n) ↦ ((pathHolonomy e U (y + ∑ μ, n μ • e μ) Γ : unitary A) : A)) ∈
        lieExpMeanDomain 𝔤 ↔
      (fun Γ : contourFamily n ↦ star ((pathHolonomy e U y Γ : unitary A) : A)) ∈
        lieExpMeanDomain 𝔤 := by
  rw [← pathHolonomy_comp_contourFamilyNegEquiv]
  set F := fun Γ : contourFamily (-n) ↦
    ((pathHolonomy e U (y + ∑ μ, n μ • e μ) Γ : unitary A) : A)
  have hσ (r : ℝ) (V : A) := isLieExpBarycenter_comp_equiv (𝔤 := 𝔤) (U := F) (r := r) (V := V)
    (contourFamilyNegEquiv n)
  constructor
  · rintro ⟨r, V, h, hu⟩
    exact ⟨r, V, (hσ r V).2 h, fun W hW ↦ hu W ((hσ r W).1 hW)⟩
  · rintro ⟨r, V, h, hu⟩
    exact ⟨r, V, (hσ r V).1 h, fun W hW ↦ hu W ((hσ r W).2 hW)⟩

/-- **The carrier's loop of (0.12) is the loop on the means in `𝔤`** wherever its averaged
contour variables are the means: the one from `y` is `𝐔(y, x)` and the adjoint of the one from
`y' = y + L e μ` is the mean of the adjoint transports, `𝐔(x', y')` (`contourLieMean_neg`). -/
theorem coe_barycentricBlockLoop_eq_lieMeanBlockLoop {𝔤 : Submodule R A} {r ε : ℝ} {e : ι → X}
    {L : ℕ} {U : LatticeLink X ι → unitary A} {y : X} {μ : ι} {n : ι → ℤ}
    (h₁ : contourLieMean 𝔤 e U y n = contourBarycenter r ε e U y n)
    (h₂ : lieExpMean 𝔤 (fun Γ : contourFamily n ↦
        star ((pathHolonomy e U (y + L • e μ) Γ : unitary A) : A)) =
      star ((contourBarycenter r ε e U (y + L • e μ) n : unitary A) : A)) :
    ((barycentricBlockLoop r ε e L U y μ n : unitary A) : A) = lieMeanBlockLoop 𝔤 e L U y μ n := by
  have hx : y + ∑ ν, n ν • e ν + L • e μ = y + L • e μ + ∑ ν, n ν • e ν := by abel
  rw [lieMeanBlockLoop, hx, contourLieMean_neg, h₁, h₂, barycentricBlockLoop]
  simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- **Gauge covariance of the averaged contour variable** (CMP 109 (0.6) at (0.10)): if the
family of transports along the contours of `contourFamily m` from `y` is in the domain of the mean
in `𝔤`, `𝔤` invariant under unitary conjugation, so is the family of the gauge transformed field,
and its mean is the mean conjugated by the frames at `y` and at `y + ∑ m ν e ν`. -/
theorem contourLieMean_gaugeTransform {𝔤 : Submodule R A}
    (h𝔤 : ∀ g : unitary A, ∀ Y ∈ 𝔤, (g : A) * Y * star (g : A) ∈ 𝔤) (e : ι → X)
    (u : X → unitary A) (U : LatticeLink X ι → unitary A) (y : X) (m : ι → ℤ)
    (hF : (fun Γ : contourFamily m ↦ ((pathHolonomy e U y Γ : unitary A) : A)) ∈
      lieExpMeanDomain 𝔤) :
    (fun Γ : contourFamily m ↦ ((pathHolonomy e
        (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y Γ : unitary A) : A)) ∈
      lieExpMeanDomain 𝔤 ∧
    contourLieMean 𝔤 e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y m =
      (u y : A) * contourLieMean 𝔤 e U y m * star (u (y + ∑ ν, m ν • e ν) : A) := by
  set w : Aˣ := Unitary.toUnits (star (u (y + ∑ ν, m ν • e ν))) with hw
  have hfam : (fun Γ : contourFamily m ↦ ((pathHolonomy e
      (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y Γ : unitary A) : A)) =
      fun Γ : contourFamily m ↦ (u y : A) * ((pathHolonomy e U y Γ : unitary A) : A) *
        (w : A) := by
    funext Γ
    rw [pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily Γ.2, ← Unitary.star_eq_inv,
      Submonoid.coe_mul, Submonoid.coe_mul]
    rfl
  have hg' : ∀ Y ∈ 𝔤, star (u y : A) * Y * (u y : A) ∈ 𝔤 := fun Y hY ↦ by
    simpa only [Unitary.coe_star, star_star] using h𝔤 (star (u y)) Y hY
  obtain ⟨hL, hLm⟩ := lieExpMean_unitary_mul (h𝔤 (u y)) hg' hF
  refine ⟨hfam ▸ mem_lieExpMeanDomain_mul_right w hL, ?_⟩
  unfold contourLieMean
  rw [hfam, lieExpMean_mul_right w hL, hLm]
  rfl

/-- **Gauge covariance of the (0.12) loop on the means**: when both families read by the loop are
in the domain of the mean, the loop of the gauge transformed field is the loop conjugated by the
frame at `y` (the frames at `x`, `x'` and `y + L e μ` cancel). -/
theorem lieMeanBlockLoop_gaugeTransform {𝔤 : Submodule R A}
    (h𝔤 : ∀ g : unitary A, ∀ Y ∈ 𝔤, (g : A) * Y * star (g : A) ∈ 𝔤) (e : ι → X) (L : ℕ)
    (u : X → unitary A) (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) (m : ι → ℤ)
    (h₁ : (fun Γ : contourFamily m ↦ ((pathHolonomy e U y Γ : unitary A) : A)) ∈
      lieExpMeanDomain 𝔤)
    (h₂ : (fun Γ : contourFamily (-m) ↦ ((pathHolonomy e U (y + ∑ ν, m ν • e ν + L • e μ) Γ :
      unitary A) : A)) ∈ lieExpMeanDomain 𝔤) :
    lieMeanBlockLoop 𝔤 e L (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y μ m =
      (u y : A) * lieMeanBlockLoop 𝔤 e L U y μ m * star (u y : A) := by
  have hend : y + ∑ ν, m ν • e ν + L • e μ + ∑ ν, (-m) ν • e ν = y + L • e μ := by
    simp only [Pi.neg_apply, neg_zsmul, Finset.sum_neg_distrib]
    abel
  have hc (g : unitary A) (z : A) : star (g : A) * ((g : A) * z) = z := by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem g.2, one_mul]
  unfold lieMeanBlockLoop
  rw [(contourLieMean_gaugeTransform h𝔤 e u U y m h₁).2,
    (contourLieMean_gaugeTransform h𝔤 e u U _ (-m) h₂).2, hend, pathHolonomy_gaugeTransform,
    pathHolonomy_gaugeTransform, pathEnd_replicate, pathEnd_replicate]
  simp only [mul_inv_rev, ← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star,
    star_star, mul_assoc, hc]

end LatticeGauge
