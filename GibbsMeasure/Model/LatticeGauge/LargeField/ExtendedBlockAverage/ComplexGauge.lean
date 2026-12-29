/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MeanDomain
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMeanUnits
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Gauge covariance of the complex branch of the block average

YM3/YM3_main.tex @5d883a6, Proposition I-3-55 (L1127–1172), complex part: "For complex
configurations, `𝒪'_c` is invariant under such gauge transformations, and the same covariance
holds on that domain", for the complex branch `complexBlockAverage` (I-3-53) and its contour means
`complexContourMean` (I-3-48), with gauge transformations `U^g(l) = g(l₋) U(l) g(l₊)⁻¹`
(`gaugeTransform`):

* `complexContourMean_gaugeTransform_of_mean`: `U^g(y, x) = g(y) U(y, x) g(x)⁻¹` as soon as the
  mean of the contour family is covariant (the proof's "(I-3-24) therefore gives");
* `complexContourMean_gaugeTransform_unitary`: for unitary gauges, on the domain of the mean
  ((I-3-24), `lieExpMean_top_unitary_mul_mul`);
* `complexContourMean_gaugeTransform_units`: for units `g(y)` of small condition number
  (`lieExpMean_top_units_mul_mul`);
* `complexBlockLoop_gaugeTransform`: `W_x(U^g) = g(c₋) W_x(U) g(c₋)⁻¹`;
* `complexBlockAverage_gaugeTransform`: `𝓜(U^g)(c) = g(c₋) 𝓜(U)(c) g(c₊)⁻¹` whenever the contour
  means at both end points are covariant and the far one is a unit (the logarithmic series and
  the exponential commute with conjugation by units);
* `complexBlockAverage_gaugeTransform_unitary`: I-3-55 for complex configurations and unitary
  gauges: `𝒪'_c` is invariant and `𝓜(U^g)(c) = g(c₋) 𝓜(U)(c) g(c₊)⁻¹` on it.

Here `c₋` is the centre of the block of the coarse site of `c` and `c₊ = c₋ + L e_μ`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

section Contour

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- The transport of a gauge transformed field along a contour of `contourFamily m` from `y`:
`U^g(Γ) = g(y) U(Γ) g(y + ∑ m ν e ν)⁻¹`. -/
theorem coe_pathHolonomy_gaugeTransform_of_mem_contourFamily (e : ι → X) (g : X → Aˣ)
    (U : LatticeLink X ι → Aˣ) (y : X) {m : ι → ℤ} {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily m) :
    ((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) g U) y Γ : Aˣ) :
      A) = (g y : A) * pathHolonomy e U y Γ * ↑(g (y + ∑ ν, m ν • e ν))⁻¹ := by
  rw [pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily hΓ, Units.val_mul, Units.val_mul]

/-- **Gauge covariance of the averaged contour variable from the covariance of the mean** (YM3
I-3-55, proof: "(I-3-24) therefore gives `U^u(y, x) = u(y) U(y, x) u(x)⁻¹`"). -/
theorem complexContourMean_gaugeTransform_of_mean (e : ι → X) (g : X → Aˣ)
    (U : LatticeLink X ι → Aˣ) (y : X) (m : ι → ℤ)
    (h : lieExpMean (⊤ : Submodule ℂ A) (fun Γ : contourFamily m ↦
        (g y : A) * ((pathHolonomy e U y Γ : Aˣ) : A) * ↑(g (y + ∑ ν, m ν • e ν))⁻¹) =
      g y * complexContourMean e U y m * ↑(g (y + ∑ ν, m ν • e ν))⁻¹) :
    complexContourMean e (gaugeTransform LatticeLink.site (LatticeLink.target e) g U) y m =
      g y * complexContourMean e U y m * ↑(g (y + ∑ ν, m ν • e ν))⁻¹ := by
  rw [← h]
  unfold complexContourMean
  congr 1
  funext Γ
  exact coe_pathHolonomy_gaugeTransform_of_mem_contourFamily e g U y Γ.2

/-- **Gauge covariance of the averaged contour variable under unitary gauges** (YM3 I-3-55 with
(I-3-24)): on the domain of the mean (relative diameter `≤ 1/40`). -/
theorem complexContourMean_gaugeTransform_unitary [Nontrivial A] (e : ι → X)
    (g : X → unitary A) (U : LatticeLink X ι → Aˣ) (y : X) (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy e U y Γ * (pathHolonomy e U y Γ')⁻¹ : Aˣ) : A) - 1‖ ≤ 1 / 40) :
    complexContourMean e
        (gaugeTransform LatticeLink.site (LatticeLink.target e) (Unitary.toUnits ∘ g) U) y m =
      ((Unitary.toUnits ∘ g) y : A) * complexContourMean e U y m *
        ↑((Unitary.toUnits ∘ g) (y + ∑ ν, m ν • e ν))⁻¹ := by
  refine complexContourMean_gaugeTransform_of_mean e _ U y m ?_
  have h1 := lieExpMean_top_unitary_mul_mul (g y) (star (g (y + ∑ ν, m ν • e ν)))
    (complexContourMean_mem_domain e U y m hd)
  have e1 (u : unitary A) : ((Unitary.toUnits u : Aˣ) : A) = u := rfl
  have e2 (u : unitary A) : (↑(Unitary.toUnits u)⁻¹ : A) = ((star u : unitary A) : A) := rfl
  simp only [Function.comp_apply, e1, e2]
  exact h1

/-- **Gauge covariance of the averaged contour variable under units of small condition number**:
if the contour family of `U` has relative distances `≤ d ≤ 1/40`, that of `U^g` has diameter
`≤ 1/40`, and `‖g(y)‖ ‖g(y)⁻¹‖ · 4d ≤ 1/10`, then `U^g(y, x) = g(y) U(y, x) g(x)⁻¹`. -/
theorem complexContourMean_gaugeTransform_units [Nontrivial A] (e : ι → X) (g : X → Aˣ)
    (U : LatticeLink X ι → Aˣ) (y : X) (m : ι → ℤ) {d : ℝ} (hd : d ≤ 1 / 40)
    (hV : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy e U y Γ * (pathHolonomy e U y Γ')⁻¹ : Aˣ) : A) - 1‖ ≤ d)
    (hV' : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) g U) y Γ *
        (pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) g U) y
          Γ')⁻¹ : Aˣ) : A) - 1‖ ≤ 1 / 40)
    (hg : ‖(g y : A)‖ * ‖(↑(g y)⁻¹ : A)‖ * (4 * d) ≤ 1 / 10) :
    complexContourMean e (gaugeTransform LatticeLink.site (LatticeLink.target e) g U) y m =
      g y * complexContourMean e U y m * ↑(g (y + ∑ ν, m ν • e ν))⁻¹ := by
  refine complexContourMean_gaugeTransform_of_mean e g U y m ?_
  let j₀ : contourFamily m :=
    ⟨axialWord (Finset.univ : Finset ι).toList m, axialWord_mem_contourFamily m⟩
  have hunit (Γ : contourFamily m) : g y * pathHolonomy e U y Γ * (g (y + ∑ ν, m ν • e ν))⁻¹ =
      pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) g U) y Γ := by
    rw [pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily Γ.2]
  exact lieExpMean_top_units_mul_mul (fun Γ : contourFamily m ↦ pathHolonomy e U y Γ) j₀ hd
    (fun Γ ↦ hV Γ Γ.2 _ j₀.2) (g y) (g (y + ∑ ν, m ν • e ν))⁻¹
    (fun Γ Γ' ↦ by rw [hunit, hunit]; exact hV' Γ Γ.2 Γ' Γ'.2) hg

/-- The contour covariance germ allows the field and the gauge to vary together.
Only the existing strict diameter bound at the base point is required. -/
theorem eventually_complexContourMean_gaugeTransform_units_family [Nontrivial A]
    {P : Type*} [TopologicalSpace P] {p : P} (e : ι → X)
    (g : P → X → Aˣ) (U : P → LatticeLink X ι → Aˣ) (y : X) (m : ι → ℤ)
    (hg : ContinuousAt (fun t ↦ g t y) p) (hU : ContinuousAt U p) (hg₀ : g p y = 1)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy e (U p) y Γ * (pathHolonomy e (U p) y Γ')⁻¹ : Aˣ) : A) - 1‖ < 1 / 40) :
    ∀ᶠ t in nhds p,
      complexContourMean e
          (gaugeTransform LatticeLink.site (LatticeLink.target e) (g t) (U t)) y m =
        g t y * complexContourMean e (U t) y m * ↑(g t (y + ∑ ν, m ν • e ν))⁻¹ := by
  classical
  let : Nonempty (contourFamily m) :=
    ⟨⟨axialWord (Finset.univ : Finset ι).toList m, axialWord_mem_contourFamily m⟩⟩
  let dist := fun q : contourFamily m × contourFamily m ↦
    ‖((pathHolonomy e (U p) y q.1 * (pathHolonomy e (U p) y q.2)⁻¹ : Aˣ) : A) - 1‖
  let d₀ := Finset.univ.sup' Finset.univ_nonempty dist
  let d := (d₀ + 1 / 40) / 2
  have hd₀ : d₀ < 1 / 40 :=
    (Finset.sup'_lt_iff _).2 fun q _ ↦ hd q.1 q.1.2 q.2 q.2.2
  have hdd : d₀ < d := by dsimp [d]; linarith
  have hdlt : d < 1 / 40 := by dsimp [d]; linarith
  have hrelative (Γ Γ' : contourFamily m) : ContinuousAt (fun t ↦
      ((pathHolonomy e (U t) y Γ * (pathHolonomy e (U t) y Γ')⁻¹ : Aˣ) : A)) p :=
    Units.continuous_val.continuousAt.comp
      (((continuous_pathHolonomy (e := e) y Γ).continuousAt.comp hU).mul
        ((continuous_pathHolonomy (e := e) y Γ').continuousAt.comp hU).inv)
  have hbound : ∀ᶠ t in nhds p, ∀ Γ Γ' : contourFamily m,
      ‖((pathHolonomy e (U t) y Γ * (pathHolonomy e (U t) y Γ')⁻¹ : Aˣ) : A) - 1‖ < d := by
    apply Filter.eventually_all.2
    intro Γ
    apply Filter.eventually_all.2
    intro Γ'
    exact ((hrelative Γ Γ').sub_const 1).norm.eventually_lt continuousAt_const
      ((Finset.le_sup' dist (Finset.mem_univ (Γ, Γ'))).trans_lt hdd)
  have hgv := Units.continuous_val.continuousAt.comp hg
  have hgi := Units.continuous_coe_inv.continuousAt.comp hg
  have hcond : ∀ᶠ t in nhds p,
      ‖(g t y : A)‖ * ‖(↑(g t y)⁻¹ : A)‖ * (4 * d) < 1 / 10 := by
    apply ((hgv.norm.mul hgi.norm).mul_const (4 * d)).eventually_lt continuousAt_const
    change ‖(g p y : A)‖ * ‖(↑(g p y)⁻¹ : A)‖ * (4 * d) < 1 / 10
    simp only [hg₀, inv_one, Units.val_one, norm_one, one_mul]
    linarith
  have hdiam : ∀ᶠ t in nhds p, ∀ Γ Γ' : contourFamily m,
      ‖(g t y : A) * ((pathHolonomy e (U t) y Γ *
        (pathHolonomy e (U t) y Γ')⁻¹ : Aˣ) : A) * (↑(g t y)⁻¹ : A) - 1‖ < 1 / 40 := by
    apply Filter.eventually_all.2
    intro Γ
    apply Filter.eventually_all.2
    intro Γ'
    apply (((hgv.mul (hrelative Γ Γ')).mul hgi).sub_const 1).norm.eventually_lt
      continuousAt_const
    change ‖(g p y : A) * ((pathHolonomy e (U p) y Γ *
      (pathHolonomy e (U p) y Γ')⁻¹ : Aˣ) : A) * (↑(g p y)⁻¹ : A) - 1‖ < 1 / 40
    simpa only [hg₀, inv_one, Units.val_one, one_mul, mul_one] using
      hd Γ Γ.2 Γ' Γ'.2
  filter_upwards [hbound, hcond, hdiam] with t ht hc htd
  refine complexContourMean_gaugeTransform_units e (g t) (U t) y m hdlt.le
    (fun Γ hΓ Γ' hΓ' ↦ (ht ⟨Γ, hΓ⟩ ⟨Γ', hΓ'⟩).le) ?_ hc.le
  intro Γ hΓ Γ' hΓ'
  have h := (htd ⟨Γ, hΓ⟩ ⟨Γ', hΓ'⟩).le
  convert h using 1
  rw [pathHolonomy_gaugeTransform, pathHolonomy_gaugeTransform,
    pathEnd_of_mem_contourFamily hΓ, pathEnd_of_mem_contourFamily hΓ']
  simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

/-- Covariance holds on the germ of every continuous complex gauge through the identity
at the initial site, on the printed strict contour-diameter domain. -/
theorem eventually_complexContourMean_gaugeTransform_units [Nontrivial A]
    {P : Type*} [TopologicalSpace P] {p : P} (e : ι → X)
    (g : P → X → Aˣ) (U : LatticeLink X ι → Aˣ) (y : X) (m : ι → ℤ)
    (hg : ContinuousAt (fun t ↦ (g t y : A)) p)
    (hgi : ContinuousAt (fun t ↦ (↑(g t y)⁻¹ : A)) p) (hg0 : g p y = 1)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy e U y Γ * (pathHolonomy e U y Γ')⁻¹ : Aˣ) : A) - 1‖ < 1 / 40) :
    ∀ᶠ t in nhds p,
      complexContourMean e
          (gaugeTransform LatticeLink.site (LatticeLink.target e) (g t) U) y m =
        g t y * complexContourMean e U y m * ↑(g t (y + ∑ ν, m ν • e ν))⁻¹ := by
  have hc : ContinuousAt (fun t ↦ g t y) p :=
    Units.isInducing_embedProduct.continuousAt_iff.mpr
      (hg.prodMk (MulOpposite.continuous_op.continuousAt.comp hgi))
  exact eventually_complexContourMean_gaugeTransform_units_family e g (fun _ ↦ U)
    y m hc continuousAt_const hg0 hd

/-- **Gauge covariance of the loop `W_x`** (YM3 I-3-55, proof: "The quantities `W_x` … transform by
conjugation by `u(c₋)`"): if the contour means from `y` and from `y + L e μ` are covariant and
the latter is a unit, then `W_x(U^g) = g(y) W_x(U) g(y)⁻¹`. -/
theorem complexBlockLoop_gaugeTransform (e : ι → X) (L : ℕ) (g : X → Aˣ)
    (U : LatticeLink X ι → Aˣ) (y : X) (μ : ι) (m : ι → ℤ)
    (hM : ∀ z ∈ ({y, y + L • e μ} : Set X),
      complexContourMean e (gaugeTransform LatticeLink.site (LatticeLink.target e) g U) z m =
        g z * complexContourMean e U z m * ↑(g (z + ∑ ν, m ν • e ν))⁻¹)
    (hu : IsUnit (complexContourMean e U (y + L • e μ) m)) :
    complexBlockLoop e L (gaugeTransform LatticeLink.site (LatticeLink.target e) g U) y μ m =
      g y * complexBlockLoop e L U y μ m * ↑(g y)⁻¹ := by
  obtain ⟨w, hw⟩ := hu
  have hx : y + L • e μ + ∑ ν, m ν • e ν = y + ∑ ν, m ν • e ν + L • e μ := by abel
  have hinv : Ring.inverse ((g (y + L • e μ) : A) * (w : A) *
      ↑(g (y + ∑ ν, m ν • e ν + L • e μ))⁻¹) =
      g (y + ∑ ν, m ν • e ν + L • e μ) * ↑w⁻¹ * ↑(g (y + L • e μ))⁻¹ := by
    rw [← Units.val_mul, ← Units.val_mul, Ring.inverse_unit]
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  unfold complexBlockLoop
  rw [hM y (by simp), hM (y + L • e μ) (by simp), ← hw, hx, hinv, pathHolonomy_gaugeTransform,
    pathHolonomy_gaugeTransform, pathEnd_replicate, pathEnd_replicate, Ring.inverse_unit]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

end Contour

section Torus

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ}

/-- **Gauge covariance of the complex branch** (YM3 I-3-55, proof: "Conjugating the exponent and
using `U^u[c] = u(c₋) U[c] u(c₊)⁻¹` proves (I-3-56)"): if, for every offset of the block, the
contour means from `c₋` and from `c₊ = c₋ + L e_μ` are covariant and the latter is a unit, then
`𝓜(U^g)(c) = g(c₋) 𝓜(U)(c) g(c₊)⁻¹`. -/
theorem complexBlockAverage_gaugeTransform (g : (ι → ZMod (L * N)) → Aˣ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (c : LatticeLink (ι → ZMod N) ι)
    (hM : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ z ∈ ({torusBlockCenter L N c.site,
        torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))} :
          Set (ι → ZMod (L * N))),
      complexContourMean (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) z m =
        g z * complexContourMean (Pi.single · 1) U z m *
          ↑(g (z + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))))⁻¹)
    (hu : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), IsUnit (complexContourMean (Pi.single · 1) U
      (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) m)) :
    complexBlockAverage L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) c =
      g (torusBlockCenter L N c.site) * complexBlockAverage L N U c *
        (g (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))))⁻¹ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hloop : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      seriesLog ℂ (complexBlockLoop (Pi.single · 1) L
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U)
          (torusBlockCenter L N c.site) c.dir m) =
      g (torusBlockCenter L N c.site) * seriesLog ℂ (complexBlockLoop (Pi.single · 1) L U
        (torusBlockCenter L N c.site) c.dir m) * ↑(g (torusBlockCenter L N c.site))⁻¹ :=
    fun m hm ↦ by
      rw [complexBlockLoop_gaugeTransform _ L g U _ c.dir m (hM m hm) (hu m hm),
        seriesLog_units_conj]
  have hexp : expUnit (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      seriesLog ℂ (complexBlockLoop (Pi.single · 1) L
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U)
          (torusBlockCenter L N c.site) c.dir m)) =
      g (torusBlockCenter L N c.site) * expUnit (((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), seriesLog ℂ (complexBlockLoop (Pi.single · 1) L
          U (torusBlockCenter L N c.site) c.dir m)) * (g (torusBlockCenter L N c.site))⁻¹ := by
    ext1
    rw [Finset.sum_congr rfl hloop, ← Finset.sum_mul, ← Finset.mul_sum, ← smul_mul_assoc,
      ← mul_smul_comm, Units.val_mul, Units.val_mul, coe_expUnit, coe_expUnit, exp_units_conj]
  unfold complexBlockAverage
  rw [hexp, pathHolonomy_gaugeTransform, pathEnd_replicate]
  group

/-- Joint variation of the field and a gauge through the identity preserves covariance
on a neighbourhood of every point in the native block-average domain. -/
theorem eventually_complexBlockAverage_gaugeTransform_units_family [Nontrivial A]
    {P : Type*} [TopologicalSpace P] {p : P}
    (g : P → (ι → ZMod (L * N)) → Aˣ)
    (U : P → LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (c : LatticeLink (ι → ZMod N) ι)
    (hg : ContinuousAt g p) (hU : ContinuousAt U p) (hg₀ : g p = 1)
    (hdom : U p ∈ complexBlockAverageDomain A L N c) :
    ∀ᶠ t in nhds p,
      complexBlockAverage L N
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (g t) (U t)) c =
        g t (torusBlockCenter L N c.site) * complexBlockAverage L N (U t) c *
          (g t (torusBlockCenter L N c.site +
            L • (Pi.single c.dir 1 : ι → ZMod (L * N))))⁻¹ := by
  have hM : ∀ᶠ t in nhds p,
      ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ z ∈
        ({torusBlockCenter L N c.site,
          torusBlockCenter L N c.site + L • (Pi.single c.dir 1)} : Set (ι → ZMod (L * N))),
        complexContourMean (Pi.single · 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (g t) (U t))
            z m = g t z * complexContourMean (Pi.single · 1) (U t) z m *
              ↑(g t (z + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))))⁻¹ := by
    apply ((blockOffsets L : Finset (ι → ℤ)).finite_toSet.eventually_all).2
    intro m hm
    apply (Set.toFinite _).eventually_all.2
    intro z hz
    refine eventually_complexContourMean_gaugeTransform_units_family (Pi.single · 1)
      g U z m ((continuous_apply z).continuousAt.comp hg) hU (congrFun hg₀ z) ?_
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact (hdom m hm).1
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact (hdom m hm).2.1
  filter_upwards [hM] with t ht
  exact complexBlockAverage_gaugeTransform (g t) (U t) c ht
    (fun m _ ↦ isUnit_complexContourMean_of_units _ (U t) _ m)

/-- The actual block average is covariant on the germ of every continuous complex gauge
through the identity, at each background in its printed domain. -/
theorem eventually_complexBlockAverage_gaugeTransform_units [Nontrivial A]
    {P : Type*} [TopologicalSpace P] {p : P}
    (g : P → (ι → ZMod (L * N)) → Aˣ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (c : LatticeLink (ι → ZMod N) ι)
    (hg : ∀ z, ContinuousAt (fun t ↦ (g t z : A)) p)
    (hgi : ∀ z, ContinuousAt (fun t ↦ (↑(g t z)⁻¹ : A)) p) (hg0 : g p = 1)
    (hU : U ∈ complexBlockAverageDomain A L N c) :
    ∀ᶠ t in nhds p,
      complexBlockAverage L N
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (g t) U) c =
        g t (torusBlockCenter L N c.site) * complexBlockAverage L N U c *
          (g t (torusBlockCenter L N c.site +
            L • (Pi.single c.dir 1 : ι → ZMod (L * N))))⁻¹ := by
  have hgc : ContinuousAt g p := continuousAt_pi.2 fun z ↦
    Units.isInducing_embedProduct.continuousAt_iff.mpr
      ((hg z).prodMk (MulOpposite.continuous_op.continuousAt.comp (hgi z)))
  exact eventually_complexBlockAverage_gaugeTransform_units_family g (fun _ ↦ U)
    c hgc continuousAt_const hg0 hU

/-- **The domain `𝒪'_c` is invariant under unitary gauges and the complex branch is covariant on
it** (YM3 I-3-55, complex part, L1139–1141 and L1166–1171). -/
theorem complexBlockAverage_gaugeTransform_unitary [Nontrivial A]
    (g : (ι → ZMod (L * N)) → unitary A) {U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ}
    {c : LatticeLink (ι → ZMod N) ι} (hU : U ∈ complexBlockAverageDomain A L N c) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g)
        U ∈ complexBlockAverageDomain A L N c ∧
      complexBlockAverage L N (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) c =
        (Unitary.toUnits ∘ g) (torusBlockCenter L N c.site) * complexBlockAverage L N U c *
          ((Unitary.toUnits ∘ g) (torusBlockCenter L N c.site +
            L • (Pi.single c.dir 1 : ι → ZMod (L * N))))⁻¹ := by
  have hconj (u : unitary A) (a : A) :
      ‖((Unitary.toUnits u : Aˣ) : A) * a * ↑(Unitary.toUnits u)⁻¹ - 1‖ = ‖a - 1‖ := by
    have h : ((Unitary.toUnits u : Aˣ) : A) * a * ↑(Unitary.toUnits u)⁻¹ - 1 =
        (u : A) * (a - 1) * (star u : unitary A) := by
      change (u : A) * a * (star u : A) - 1 = _
      rw [mul_sub, sub_mul, mul_one, Unitary.coe_star, Unitary.mul_star_self_of_mem u.2]
    rw [h, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hfam (z : ι → ZMod (L * N)) {m : ι → ℤ} {Γ Γ' : List (ι × Bool)}
      (hΓ : Γ ∈ contourFamily m) (hΓ' : Γ' ∈ contourFamily m) :
      ((pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) z Γ *
        (pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) z Γ')⁻¹ : Aˣ) : A) =
      ((Unitary.toUnits (g z) : Aˣ) : A) * ((pathHolonomy (Pi.single · 1) U z Γ *
        (pathHolonomy (Pi.single · 1) U z Γ')⁻¹ : Aˣ) : A) * ↑(Unitary.toUnits (g z))⁻¹ := by
    rw [pathHolonomy_gaugeTransform, pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily hΓ,
      pathEnd_of_mem_contourFamily hΓ']
    simp only [Function.comp_apply, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc,
      Units.inv_mul_cancel_left]
  have hM : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ z ∈ ({torusBlockCenter L N c.site,
      torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))} :
        Set (ι → ZMod (L * N))),
      complexContourMean (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) z m =
        (Unitary.toUnits ∘ g) z * complexContourMean (Pi.single · 1) U z m *
          ↑((Unitary.toUnits ∘ g) (z + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))))⁻¹ := by
    intro m hm z hz
    refine complexContourMean_gaugeTransform_unitary _ g U z m ?_
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact fun Γ hΓ Γ' hΓ' ↦ ((hU m hm).1 Γ hΓ Γ' hΓ').le
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact fun Γ hΓ Γ' hΓ' ↦ ((hU m hm).2.1 Γ hΓ Γ' hΓ').le
  have hu : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), IsUnit (complexContourMean (Pi.single · 1)
      U (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) m) :=
    fun m _ ↦ isUnit_complexContourMean_of_units _ U _ m
  refine ⟨fun m hm ↦ ⟨fun Γ hΓ Γ' hΓ' ↦ ?_, fun Γ hΓ Γ' hΓ' ↦ ?_, ?_⟩,
    complexBlockAverage_gaugeTransform _ U c hM hu⟩
  · rw [hfam _ hΓ hΓ', hconj]
    exact (hU m hm).1 Γ hΓ Γ' hΓ'
  · rw [hfam _ hΓ hΓ', hconj]
    exact (hU m hm).2.1 Γ hΓ Γ' hΓ'
  · rw [complexBlockLoop_gaugeTransform _ L _ U _ c.dir m (hM m hm) (hu m hm)]
    simp only [Function.comp_apply]
    rw [hconj]
    exact (hU m hm).2.2

end Torus

end LatticeGauge
