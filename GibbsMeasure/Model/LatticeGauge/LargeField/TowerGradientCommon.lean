/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerGradientWholeAction
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartNewAverage

/-!
# One field for the derivative of the whole action and the bound (98) at the new average

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), PDF pp. 292–293 and 302 (the extract lines cited):
F.md:87–91, (157), the whole action `𝔉(A′) = ½ ⟨A′, ∂*∂A′⟩ + V(A′)`; D.md:157–169, (98), the bound
of `δV/δA′`; F.md:97, (158), `A₁ + G̃ (δV/δA′)(A₁ + HB) = 0`, where both enter at the same `A′`. The
carrier's form of the `A₁` term of (165)–(167)
(`exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour`) takes ONE vector `f` with the
derivative premise and the bound `‖f‖ ≤ F ℓ⁻³`. The chart statements give the derivative with an
existential `f` and no bound
(`exists_hasFDerivAt_re_card_mul_action_hermitianPart_towerFlatLinearizingMap`); the bound (98) is
given at a step with the bundle for a vector paired with Hermitian directions only
(`exists_hasFDerivAt_towerFlatAction_sub_and_vec_norm_le_endpoint_towerStepUnits`). Here the two are
put on one field at the instance of the bundle at the chart of the new average built on (0.4):

* `re_trace_mul_hermitianPart_eq`: for `H` Hermitian, `Re tr (H f) = Re tr (H ½ (f + f⋆))`;
* `exists_hasFDerivAt_re_card_mul_comp_hermitianPart_of_trace`: a complex derivative with a trace
  representative `f` that need not be Hermitian gives the real derivative of `Re (n F ∘ χ)` over
  every complex direction with the Hermitian part of `f`;
* `exists_hasFDerivAt_re_card_mul_action_hermitianPart_and_norm_le_towerFlatLinearizingMap`: at the
  step of (0.4) (`stepNewAverageUnits contourFamily L · 1`, a step chart by
  `isStepChart_stepNewAverageUnits`, whose retained rows are the chart of the new average
  built on (0.4) by
  `structureNewCoordC_one_eq_towerStepUnits`), the field `f`, the Hermitian part of the trace
  representative of the derivative of `V` (Bałaban's `δV/δA′` is `n` times that representative),
  carries both the derivative of the whole action and the bound `n C r² ℓ⁻³`.

WEAKER THAN THE PRINT, said first: `Ω₀` is the torus (the torus-rooted tower of CMP 99a (1.131), a
READING for the cube tower of CMP 102b F.md:51, :65); the chart of the new average built on (0.4)
(the carrier's averaging `contourFamily`, CMP 109 (0.4); the print's (154) has one contour per block
point); the constants depend on `d`, `L` and `n`; `U(n)`-valued fields. A bond carries the scale of
its base point (the print: either end-point, CMP 99a A.md:27).
-/

@[expose] public section

open Finset Matrix Metric
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **The real trace pairing with a Hermitian matrix sees only the Hermitian part of the other
factor**: for `H⋆ = H`, `Re tr (H (½ (f + f⋆))) = Re tr (H f)`. At the flat background (U₀ = 1),
the §F use of CMP 102b; the regular-background form is owed. -/
theorem re_trace_mul_hermitianPart_eq {n : Type*} [Fintype n] (H f : Matrix n n ℂ)
    (hH : star H = H) :
    (H * ((2 : ℂ)⁻¹ • (f + star f))).trace.re = (H * f).trace.re := by
  have e : (H * star f).trace = star (H * f).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.trace_mul_comm]
    exact congrArg Matrix.trace (congrArg₂ (· * ·) rfl hH.symm)
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, e, smul_eq_mul,
    show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re,
    Complex.star_def, Complex.conj_re]
  ring

/-- **The real derivative through the chart from a trace representative that need not be
Hermitian** (CMP 102b F.md:145–149, the extract): if `F` has the complex derivative `ℓ` at `χ x₀`
with `ℓ δ = ∑_b tr (δ(b) f(b))` for a field `f` of matrices, then `x ↦ Re (n F (χ x))` has at `x₀`
a real derivative `φ` with `φ δ = Re (star δ ⬝ᵥ n f_h)` for EVERY complex direction `δ`,
`f_h = ½ (f + f⋆)` the Hermitian part of `f`: the chart `χ` takes Hermitian values, where `f` and
`f_h` pair alike (`re_trace_mul_hermitianPart_eq`). At the flat background (U₀ = 1), the §F use
of CMP 102b; the regular-background form is owed. -/
theorem exists_hasFDerivAt_re_card_mul_comp_hermitianPart_of_trace {ι : Type*} [Fintype ι]
    [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n] [DecidableEq n] {N K : ℕ}
    [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
      ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
    (hχ : ∀ x b, ScaledSup.toFun (χ x) b = (2 : ℂ)⁻¹ •
      (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
        star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩)))
    (F : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → ℂ)
    (ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ)
    (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
    (x₀ : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ)
    (hF : HasFDerivAt F ℓ (χ x₀)) (hℓ : ∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) :
    ∃ φ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun x ↦ ((Fintype.card n : ℂ) * F (χ x)).re) φ x₀ ∧
      ∀ δ, φ δ = (star δ ⬝ᵥ fun y ↦ (Fintype.card n : ℂ) *
        ((2 : ℂ)⁻¹ • (f ⟨y.1.1.1, y.1.1.2⟩ + star (f ⟨y.1.1.1, y.1.1.2⟩))) y.1.2.1 y.1.2.2).re := by
  have hfh (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ((2 : ℂ)⁻¹ • (f b + star (f b))).IsHermitian := by
    change star ((2 : ℂ)⁻¹ • (f b + star (f b))) = (2 : ℂ)⁻¹ • (f b + star (f b))
    rw [star_smul, star_add, star_star, add_comm]
    congr 1
    rw [star_inv₀, Complex.star_def, map_ofNat]
  have h1 : HasFDerivAt (fun x ↦ F (χ x)) ((ℓ.restrictScalars ℝ).comp χ) x₀ :=
    (hF.restrictScalars ℝ).comp x₀ χ.hasFDerivAt
  have h2 := h1.const_mul (Fintype.card n : ℂ)
  refine ⟨Complex.reCLM.comp ((Fintype.card n : ℂ) • (ℓ.restrictScalars ℝ).comp χ),
    Complex.reCLM.hasFDerivAt.comp x₀ h2, fun δ ↦ ?_⟩
  rw [re_star_dotProduct_vec_eq_re_trace_hermitianPart
    (fun b ↦ (2 : ℂ)⁻¹ • (f b + star (f b))) hfh δ]
  have hH (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      star (ScaledSup.toFun (χ δ) b) = ScaledSup.toFun (χ δ) b :=
    congrFun (star_toFun_hermitianPartCLM χ hχ δ) b
  have hl : ((Complex.reCLM.comp ((Fintype.card n : ℂ) • (ℓ.restrictScalars ℝ).comp χ)) δ) =
      ((Fintype.card n : ℂ) * ∑ b, (ScaledSup.toFun (χ δ) b * f b).trace).re := by
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, _root_.smul_apply,
      ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, hℓ]
  rw [hl, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← hχ δ b, re_trace_mul_hermitianPart_eq _ _ (hH b)]

open Classical in
/-- **CMP 102b (157) and (98) on ONE field at the chart of the new average built on (0.4): the
derivative of the whole action and the bound of its gradient carried by the same `f`** (F.md:87–91,
(157); D.md:157–169, (98); F.md:97, (158), where `δV/δA′` enters at the same `A′`; PDF pp. 292–293,
302). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: `Ω₀` is the torus (the consumer's `Δ₁` counts every plaquette of
the torus; the torus-rooted tower of CMP 99a (1.131), a READING for the cube tower of CMP 102b
F.md:51, :65); the chart of the new average built on (0.4) (`towerFlatLinearizingMap`, the averaging
`contourFamily` of CMP 109 (0.4)), not a general step with the bundle; the constants `a`, `C`, `ϱ₀`
depend on `d`, `L` and `n` (the print: `d`, `L`); `U(n)`-valued fields; the ball (77) read as in
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_towerStepUnits`: the
layered norm below `a`, `‖A′‖ ≤ r` and first differences at most `r ℓ⁻²`, no smallness of `r`; a
bond carries the scale of its base point (the print: either end-point, CMP 99a A.md:27). There are
`a > 0`, `C ≥ 0` and `ϱ₀`, bound before the separation, the volume, the depth, the domains, the
order, the chart, the point and `r`, such that for every domain sequence with `ϱ ≥ ϱ₀` and `Ω₀ = T`,
`2 (R + 1) ≤ L N`, every complete axial order and every Hermitian `A′` of the ball: ONE field `f` of
Hermitian matrices has every entry of `n f` at `(x, ν)` at most `n C r² ℓ(x)⁻³` (the bound (98)) AND
gives the real derivative `φ` of `x ↦ Re (n 𝒜(χ x − H D(χ x)))` at `vec A′`, `φ δ = Re (star δ ⬝ᵥ
(Δ₁ vec A′ + n f))` for every complex direction `δ`: the premises of
`exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour` on the derivative and on `f`, with
`F = n C r²`, on the same `f`. The field is the Hermitian part of the trace representative of the
derivative of `V` (Bałaban's `δV/δA′` is `n` times that representative) at the step of (0.4): the
step statement with (97) at the end points at `S = stepNewAverageUnits contourFamily L · 1`
(`isStepChart_stepNewAverageUnits` with `M₀ = N`), whose retained rows are the chart of the new
average built on (0.4) (`structureNewCoordC_one_eq_towerStepUnits`) and whose `D` is
`towerFlatLinearizingMap` by its own construction. Every vector `g` of
`exists_hasFDerivAt_towerFlatAction_sub_and_vec_norm_le_endpoint_towerStepUnits` at that step is `n`
times the vectorised representative (the derivative is unique and the Hermitian directions span over
`ℂ`; by hand, not compiled here), so its Hermitian part is `vec (n f)`. A THEOREM. LABEL RV134-a
(verbatim): "At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed. A THEOREM, certified on its statement and binders (the proof was not read). ONE field `f`
carries the derivative formula of the whole action (CMP 102b (157), PDF p. 302) and the bound of
(98) (Proposition 4, PDF pp. 292–293), at the same point as (158) asks: this answers edit E20 of
review RV131. WEAKER THAN THE PRINT, said first: the point `A′` is Hermitian and `f` is the
Hermitian part of the trace representative, so the statement gives the real derivative of the real
part; the configurations with values in the complexified algebra and the sentence of Proposition 4
that the functional derivative is an analytic function are not in this statement; `Ω₀` is the torus;
the chart is that of the NEW average (CMP 98 (89)–(91); the double bar of CMP 102b (154), PDF pp.
301–302) built on the root average CMP 109 (0.4) with the mean over the contour family, where the
print's (154) has one contour per block point (the carrier's reading); the constants depend on `d`,
`L` and `n` (the print: `d` and `L`); `U(n)`-valued fields; the ball (77) is read as the layered
curl norm below `a`, with `r` at least `‖A′‖` and `r ℓ⁻²` bounding the first differences, and no
smallness of the first differences is asked; a bond carries the scale of its base point. BY HAND,
not compiled: that every vector `g` of the vectorised step statement is `n` times the vectorised
representative; that Bałaban's `δV/δA′` is `n` times the representative." -/
theorem exists_hasFDerivAt_re_card_mul_action_hermitianPart_and_norm_le_towerFlatLinearizingMap
    {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty ι] [Nonempty n] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
        ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω),
      (∀ x b, ScaledSup.toFun (χ x) b = (2 : ℂ)⁻¹ •
        (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
          star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩))) →
      ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a,
        star (ScaledSup.toFun A') = ScaledSup.toFun A' →
      ∀ r : ℝ, ‖A'‖ ≤ r →
      (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
        ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
          r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
      ∃ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
        (∀ b, (f b).IsHermitian) ∧
        (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι) (i : n × n),
          ‖(fun y : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) ↦
            (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2)
              ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            Fintype.card n * (C * r ^ 2) * (Multiscale.layerScale L K Ω x ^ 3)⁻¹) ∧
      ∃ φ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ] ℝ,
        HasFDerivAt (fun x ↦ ((Fintype.card n : ℂ) *
          weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (ScaledSup.toFun (χ x - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
              (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))))).re) φ
          (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) ∧
        ∀ δ, φ δ = (star δ ⬝ᵥ (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((Multiscale.covariantCurlMatrix (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n))))ᴴ *
          Multiscale.covariantCurlMatrix (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))))
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _)
          (Subtype.val :
            Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _) *ᵥ
            (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) +
          fun y ↦ (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2)).re := by
  obtain ⟨rS, hrS, BS, hBS, HS⟩ := isStepChart_stepNewAverageUnits (ι := ι) (Matrix n n ℂ) L hL
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_towerStepUnits
      (ι := ι) (n := n) hL hrS hBS
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hΩ0 hN o ho ho' χ hχ A' hA' hs r hr hd ↦ ?_⟩
  obtain ⟨ℓ, f, hℓ, hℓf, hf, -⟩ := ((H N (fun M ↦ stepNewAverageUnits contourFamily L M 1)
    (HS N hN) ϱ hϱ N K Mc Ω hΩ le_rfl o ho ho'
    (fun z ↦ structureNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      (retainedBonds L N K Ω) (ScaledSup.toFun z))
    (funext fun z ↦ structureNewCoordC_one_eq_towerStepUnits contourFamily
      (retainedBonds L N K Ω) (ScaledSup.toFun z))
    (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o) rfl).2 A'
      (mem_ball_zero_iff.1 hA') r hr hd).2
  have hx₀ : χ (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) = A' :=
    hermitianPartCLM_vec_eq χ hχ A' hs
  rw [← hx₀] at hℓ
  obtain ⟨φV, hφV, hφVδ⟩ := exists_hasFDerivAt_re_card_mul_comp_hermitianPart_of_trace χ hχ _ ℓ f
    (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) hℓ hℓf
  obtain ⟨φQ, hφQ, hφQδ⟩ := exists_hasFDerivAt_re_card_mul_half_sum_curlC_sq_hermitianPart χ
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then 1 else 0) (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2)
  have hc (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
        then (1 : ℂ) else 0) = 1 := by
    simp only [hΩ0, Finset.coe_univ, Set.subset_univ, ↓reduceIte]
  have hfh (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ((2 : ℂ)⁻¹ • (f b + star (f b))).IsHermitian := by
    change star ((2 : ℂ)⁻¹ • (f b + star (f b))) = (2 : ℂ)⁻¹ • (f b + star (f b))
    rw [star_smul, star_add, star_star, add_comm]
    congr 1
    rw [star_inv₀, Complex.star_def, map_ofNat]
  have hfn (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ‖(2 : ℂ)⁻¹ • (f b + star (f b))‖ ≤
        C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ := by
    have hst : ‖star (f b)‖ = ‖f b‖ := Matrix.l2_opNorm_conjTranspose (f b)
    calc ‖(2 : ℂ)⁻¹ • (f b + star (f b))‖ = ‖(2 : ℂ)⁻¹‖ * ‖f b + star (f b)‖ := norm_smul _ _
      _ ≤ ‖(2 : ℂ)⁻¹‖ * (‖f b‖ + ‖star (f b)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = ‖f b‖ := by
          rw [hst, norm_inv, Complex.norm_ofNat]
          ring
      _ ≤ _ := hf b
  refine ⟨fun b ↦ (2 : ℂ)⁻¹ • (f b + star (f b)), hfh, fun x ν i ↦ ?_, φV + φQ,
    (hφV.add hφQ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_), fun δ ↦ ?_⟩
  · exact (card_mul_sum_trace_eq_star_dotProduct_and_norm_le
      (fun b ↦ (2 : ℂ)⁻¹ • (f b + star (f b)))).2 (C * r ^ 2)
      (fun x ↦ Multiscale.layerScale L K Ω x ^ 3) hfn x ν i
  · simp only [Pi.add_apply]
    rw [← Complex.add_re]
    congr 1
    ring
  · have hherm : ∀ b, (ScaledSup.toFun A' b).IsHermitian := fun b ↦ congrFun hs b
    rw [_root_.add_apply, hφVδ, hφQδ, hx₀]
    simp only [hc, one_mul]
    have hsum : (Fintype.card n : ℂ) * ∑ p, ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
        (curlC (Pi.single · 1) (ScaledSup.toFun A') p *
          curlC (Pi.single · 1) (ScaledSup.toFun (χ δ)) p) =
        ∑ p, (curlC (Pi.single · 1) (ScaledSup.toFun A') p *
          curlC (Pi.single · 1) (ScaledSup.toFun (χ δ)) p).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (Fintype.card n : ℂ) * ((Fintype.card n : ℂ)⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]
      exact traceCLM_apply _
    rw [hsum, re_sum_trace_curlC_mul_curlC_hermitianPart_eq χ ScaledSup.toFun hχ _ hherm δ,
      dotProduct_add, Complex.add_re]
    exact add_comm _ _

end LatticeGauge
