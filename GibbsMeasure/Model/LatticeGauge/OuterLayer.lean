/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.WilsonConvolution
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# An outer layer is determined through the Wilson block convolution

The step of YM4/LP §5 that removes an outer layer (`YM4/LP/YM4_LP.tex` L847–943, upstream
`58f1e2e`), in uniqueness form. Let `W`, `U` be two arrays of a finite block of bonds and `R`
further variables, and let a law `P` resample `U` given `(W, R)` with the density
`C_B(W, u) K(u, R) / Z(W, R)` against Haar, `C_B(w, u) = ∏_b e^{β Re tr ρ(w_b u_b⁻¹)}` the Wilson
block kernel and `K > 0` bounded (`outerNormalizer` is `Z`). Then the law of `(U, R)` determines
the law of `(W, U, R)` (`map_eq_of_outerLayer`).

Proof: for a coordinate polynomial `p` choose `q` with `C_B q = p` (`exists_blockConvolution_eq`,
`β > 0`); resampling `U` in `Re q(U) ψ(R) / K(U, R)` gives `Re p(W) ψ(R) / Z(W, R)`, so the laws
of `(W, R)` with the density `1 / Z` agree on these tests; the coordinate polynomials are
uniformly dense (`exists_mem_blockPolynomials_norm_sub_lt`), so they agree on `f(W) ψ(R) / Z` for
continuous `f`, hence on rectangles, hence the laws of `(W, R)` agree, and the resampling identity
gives the law of `(W, U, R)`.

This replaces LP's elimination `f̂` on smooth functions (eq:lp-smooth-transfer, L714–735, which
needs the Peter–Weyl series of `C_B`): only the bijectivity of `C_B` on each finite-degree
polynomial space is used.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Filter Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace LatticeGauge

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  (ρ : G →* unitaryGroup n ℂ) {B : Type*} [Fintype B]

/-- **The normaliser of the outer-layer density** `Z(w, r) = ∫ C_B(w, u) K(u, r) du`,
`C_B(w, u) = ∏_b e^{β Re tr ρ(w_b u_b⁻¹)}`. -/
def outerNormalizer [MeasurableSpace G] (ν : Measure G) (β : ℝ) {Y : Type*}
    (K : (B → G) → Y → ℝ) (w : B → G) (r : Y) : ℝ :=
  ∫ u, (∏ b, bondWeight ρ β (w b * (u b)⁻¹)) * K u r ∂Measure.pi fun _ : B ↦ ν

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

theorem measurable_prod_bondWeight_mul_inv
    (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l) (β : ℝ) :
    Measurable fun p : (B → G) × (B → G) ↦ ∏ b, bondWeight ρ β (p.1 b * (p.2 b)⁻¹) :=
  Finset.measurable_prod _ fun b _ ↦ (measurable_bondWeight ρ hρ β).comp
    (((measurable_pi_apply b).comp measurable_fst).mul
      ((measurable_pi_apply b).comp measurable_snd).inv)

theorem measurable_outerNormalizer (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l)
    (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) {Y : Type*} [MeasurableSpace Y]
    {K : (B → G) → Y → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable fun x : (B → G) × Y ↦ outerNormalizer ρ ν β K x.1 x.2 := by
  have hF : Measurable fun q : ((B → G) × Y) × (B → G) ↦
      (∏ b, bondWeight ρ β (q.1.1 b * (q.2 b)⁻¹)) * K q.2 q.1.2 :=
    ((measurable_prod_bondWeight_mul_inv ρ hρ β).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hK.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : B ↦ ν)).measurable

/-- `e^{-|β| n |B|} c ≤ Z(w, r)` for `K ≥ c ≥ 0`. -/
theorem le_outerNormalizer (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l)
    (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) {Y : Type*} [MeasurableSpace Y]
    {K : (B → G) → Y → ℝ} (hK : Measurable (Function.uncurry K)) {c M : ℝ} (hc : 0 ≤ c)
    (hKc : ∀ u r, c ≤ K u r) (hKM : ∀ u r, K u r ≤ M) (w : B → G) (r : Y) :
    Real.exp (-(|β| * Fintype.card n)) ^ Fintype.card B * c ≤ outerNormalizer ρ ν β K w r := by
  have hlow : ∀ u, Real.exp (-(|β| * Fintype.card n)) ^ Fintype.card B * c ≤
      (∏ b, bondWeight ρ β (w b * (u b)⁻¹)) * K u r := fun u ↦
    mul_le_mul (exp_neg_pow_le_prod_bondWeight ρ β _) (hKc u r) hc
      (Finset.prod_nonneg fun b _ ↦ (bondWeight_pos ρ β _).le)
  have hm : Measurable fun u : B → G ↦ (∏ b, bondWeight ρ β (w b * (u b)⁻¹)) * K u r :=
    ((measurable_prod_bondWeight_mul_inv ρ hρ β).comp (measurable_const.prodMk measurable_id)).mul
      (hK.comp (measurable_id.prodMk measurable_const))
  have hi : Integrable (fun u ↦ (∏ b, bondWeight ρ β (w b * (u b)⁻¹)) * K u r)
      (Measure.pi fun _ : B ↦ ν) := by
    refine Integrable.of_bound hm.aestronglyMeasurable
      (Real.exp (|β| * Fintype.card n) ^ Fintype.card B * M) (Eventually.of_forall fun u ↦ ?_)
    have hC := norm_prod_bondWeight_le ρ β fun b ↦ w b * (u b)⁻¹
    rw [Complex.norm_real] at hC
    rw [norm_mul]
    have hK0 : 0 ≤ K u r := hc.trans (hKc u r)
    rw [Real.norm_of_nonneg hK0]
    exact mul_le_mul hC (hKM u r) hK0 (by positivity)
  calc Real.exp (-(|β| * Fintype.card n)) ^ Fintype.card B * c
      = ∫ _u, Real.exp (-(|β| * Fintype.card n)) ^ Fintype.card B * c
          ∂Measure.pi fun _ : B ↦ ν := by simp
    _ ≤ outerNormalizer ρ ν β K w r := integral_mono (integrable_const _) hi hlow

end LatticeGauge

namespace MeasureTheory.Measure

/-- **Finite measures on a product agreeing on `f(x) 1_E(y) g(x, y)`** for bounded continuous `f`
and measurable `E`, with a positive bounded measurable density `g`, are equal: the
measures `g L` agree on rectangles (`ext_of_forall_integral_eq_of_IsFiniteMeasure` in the first
factor), hence are equal, and `L = (1/g)(g L)`. -/
theorem ext_prod_of_forall_integral_mul_indicator {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X] [MeasurableSpace Y]
    {L L' : Measure (X × Y)} [IsFiniteMeasure L] [IsFiniteMeasure L'] {g : X × Y → ℝ}
    (hg : Measurable g) {C : ℝ} (hg0 : ∀ x, 0 < g x) (hgC : ∀ x, g x ≤ C)
    (h : ∀ (f : X →ᵇ ℝ) (E : Set Y), MeasurableSet E →
      ∫ x, f x.1 * E.indicator 1 x.2 * g x ∂L = ∫ x, f x.1 * E.indicator 1 x.2 * g x ∂L') :
    L = L' := by
  set gN : X × Y → ℝ≥0 := fun x ↦ (g x).toNNReal with hgN
  have hgNm : Measurable gN := hg.real_toNNReal
  have hgN0 : ∀ x, (gN x : ℝ) = g x := fun x ↦ Real.coe_toNNReal _ (hg0 x).le
  have hfin : ∀ L₀ : Measure (X × Y), IsFiniteMeasure L₀ →
      IsFiniteMeasure (L₀.withDensity fun x ↦ (gN x : ℝ≥0∞)) := by
    intro L₀ _
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _x, (C.toNNReal : ℝ≥0∞) ∂L₀)
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (lintegral_mono fun x ↦ ?_))
    exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (hgC x))
  have := hfin L inferInstance
  have := hfin L' inferInstance
  -- the integral of `f(x) 1_E(y)` against `g L`
  have hint : ∀ (L₀ : Measure (X × Y)) (f : X →ᵇ ℝ) (E : Set Y), MeasurableSet E →
      ∫ a, f a ∂((L₀.withDensity fun x ↦ (gN x : ℝ≥0∞)).restrict (univ ×ˢ E)).map Prod.fst =
        ∫ x, f x.1 * E.indicator 1 x.2 * g x ∂L₀ := by
    intro L₀ f E hE
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_indicator (MeasurableSet.univ.prod hE),
      integral_withDensity_eq_integral_smul hgNm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x.2 ∈ E
    · simp [Set.indicator, hx, NNReal.smul_def, hgN0, mul_comm]
    · simp [Set.indicator, hx]
  have hrect : ∀ A : Set X, MeasurableSet A → ∀ E : Set Y, MeasurableSet E →
      (L.withDensity fun x ↦ (gN x : ℝ≥0∞)) (A ×ˢ E) =
        (L'.withDensity fun x ↦ (gN x : ℝ≥0∞)) (A ×ˢ E) := by
    intro A hA E hE
    have hE' : ((L.withDensity fun x ↦ (gN x : ℝ≥0∞)).restrict (univ ×ˢ E)).map Prod.fst =
        ((L'.withDensity fun x ↦ (gN x : ℝ≥0∞)).restrict (univ ×ˢ E)).map Prod.fst :=
      ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ by
        rw [hint L f E hE, hint L' f E hE, h f E hE]
    have hset : Prod.fst ⁻¹' A ∩ univ ×ˢ E = A ×ˢ E := by
      ext x
      simp
    have key := congrArg (fun μ : Measure X ↦ μ A) hE'
    simp only [Measure.map_apply measurable_fst hA,
      Measure.restrict_apply (measurable_fst hA), hset] at key
    exact key
  have hm : (L.withDensity fun x ↦ (gN x : ℝ≥0∞)) = L'.withDensity fun x ↦ (gN x : ℝ≥0∞) := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, E, hE, rfl⟩
      exact hrect A hA E hE
    · rw [← Set.univ_prod_univ]
      exact hrect _ MeasurableSet.univ _ MeasurableSet.univ
  have hinv : ∀ L₀ : Measure (X × Y), L₀ = (L₀.withDensity fun x ↦ (gN x : ℝ≥0∞)).withDensity
      fun x ↦ (gN x : ℝ≥0∞)⁻¹ := by
    intro L₀
    rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
    conv_lhs => rw [← withDensity_one (μ := L₀)]
    congr 1
    funext x
    have hpos : (gN x : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero, hgN0]
      exact (hg0 x).ne'
    simp only [Pi.mul_apply, Pi.one_apply]
    exact (ENNReal.mul_inv_cancel hpos ENNReal.coe_ne_top).symm
  rw [hinv L, hinv L', hm]

end MeasureTheory.Measure

namespace LatticeGauge

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  (ρ : G →* unitaryGroup n ℂ) {B : Type*} [Fintype B]
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (ν : Measure G) [IsProbabilityMeasure ν]
  {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- **The resampling identity, read on the law of `(W, R)`**: if `P` resamples `U` given `(W, R)`
with the density `C_B(W, u) K(u, R) / Z(W, R)`, then `∫ H(W, U, R) dP` is the integral of the
resampled `H` against the law of `(W, R)`. -/
theorem integral_eq_integral_map_of_outerResampling
    (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l) {β : ℝ} {P : Measure Ω}
    {W U : Ω → B → G} {R : Ω → Y} (hW : Measurable W) (hR : Measurable R)
    {K : (B → G) → Y → ℝ} (hK : Measurable (Function.uncurry K))
    (hP : ∀ H : (B → G) × (B → G) × Y → ℝ, Measurable H → (∃ C, ∀ x, |H x| ≤ C) →
      ∫ ω, H (W ω, U ω, R ω) ∂P = ∫ ω, (∫ u, (∏ b, bondWeight ρ β (W ω b * (u b)⁻¹)) *
        K u (R ω) * H (W ω, u, R ω) ∂Measure.pi fun _ : B ↦ ν) /
          outerNormalizer ρ ν β K (W ω) (R ω) ∂P)
    {H : (B → G) × (B → G) × Y → ℝ} (hH : Measurable H) (hHb : ∃ C, ∀ x, |H x| ≤ C) :
    ∫ ω, H (W ω, U ω, R ω) ∂P = ∫ x, (∫ u, (∏ b, bondWeight ρ β (x.1 b * (u b)⁻¹)) *
        K u x.2 * H (x.1, u, x.2) ∂Measure.pi fun _ : B ↦ ν) /
          outerNormalizer ρ ν β K x.1 x.2 ∂P.map fun ω ↦ (W ω, R ω) := by
  have hF : Measurable fun q : ((B → G) × Y) × (B → G) ↦
      (∏ b, bondWeight ρ β (q.1.1 b * (q.2 b)⁻¹)) * K q.2 q.1.2 * H (q.1.1, q.2, q.1.2) :=
    (((measurable_prod_bondWeight_mul_inv ρ hρ β).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hK.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).mul
      (hH.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have hI := (hF.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : B ↦ ν)).measurable
  rw [hP H hH hHb]
  exact (integral_map (hW.prodMk hR).aemeasurable
    (hI.div (measurable_outerNormalizer ρ hρ ν β hK)).aestronglyMeasurable).symm

/-- **The polynomial step**: for `C_B q = p`, the integral of `Re p(W) ψ(R) / Z(W, R)` is that
of `Re q(U) ψ(R) / K(U, R)`, a function of `(U, R)`. -/
theorem integral_re_mul_div_outerNormalizer
    (hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l) {β : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W U : Ω → B → G} {R : Ω → Y} (hW : Measurable W)
    (hU : Measurable U) (hR : Measurable R) {K : (B → G) → Y → ℝ}
    (hK : Measurable (Function.uncurry K)) {c : ℝ} (hc : 0 < c) (hKc : ∀ u r, c ≤ K u r)
    (hP : ∀ H : (B → G) × (B → G) × Y → ℝ, Measurable H → (∃ C, ∀ x, |H x| ≤ C) →
      ∫ ω, H (W ω, U ω, R ω) ∂P = ∫ ω, (∫ u, (∏ b, bondWeight ρ β (W ω b * (u b)⁻¹)) *
        K u (R ω) * H (W ω, u, R ω) ∂Measure.pi fun _ : B ↦ ν) /
          outerNormalizer ρ ν β K (W ω) (R ω) ∂P)
    {q : (B → G) → ℂ} (hqm : Measurable q) {Cq : ℝ} (hqC : ∀ x, ‖q x‖ ≤ Cq)
    {ψ : Y → ℝ} (hψ : Measurable ψ) {Cψ : ℝ} (hψC : ∀ y, |ψ y| ≤ Cψ) :
    ∫ x, (blockConvolution ρ ν β q x.1).re * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2
        ∂P.map (fun ω ↦ (W ω, R ω)) =
      ∫ y, (q y.1).re * ψ y.2 / K y.1 y.2 ∂P.map (fun ω ↦ (U ω, R ω)) := by
  set H : (B → G) × (B → G) × Y → ℝ := fun x ↦ (q x.2.1).re * ψ x.2.2 / K x.2.1 x.2.2 with hHd
  have hHm : Measurable H :=
    ((Complex.measurable_re.comp (hqm.comp (measurable_fst.comp measurable_snd))).mul
      (hψ.comp (measurable_snd.comp measurable_snd))).div
      (hK.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  have hHb : ∃ C, ∀ x, |H x| ≤ C := by
    refine ⟨Cq * Cψ / c, fun x ↦ ?_⟩
    have hK0 : 0 < K x.2.1 x.2.2 := hc.trans_le (hKc _ _)
    rw [hHd, abs_div, abs_mul, abs_of_pos hK0]
    have h1 : |(q x.2.1).re| ≤ Cq := (Complex.abs_re_le_norm _).trans (hqC _)
    have hCq : 0 ≤ Cq := (norm_nonneg _).trans (hqC x.2.1)
    exact div_le_div₀ (mul_nonneg hCq ((abs_nonneg _).trans (hψC x.2.2)))
      (mul_le_mul h1 (hψC _) (abs_nonneg _) hCq) hc (hKc _ _)
  have h1 := integral_eq_integral_map_of_outerResampling ρ ν hρ hW hR hK hP hHm hHb
  have hinner : ∀ x : (B → G) × Y, (∫ u, (∏ b, bondWeight ρ β (x.1 b * (u b)⁻¹)) *
      K u x.2 * H (x.1, u, x.2) ∂Measure.pi fun _ : B ↦ ν) =
        (blockConvolution ρ ν β q x.1).re * ψ x.2 := by
    intro x
    have hpt : ∀ u, (∏ b, bondWeight ρ β (x.1 b * (u b)⁻¹)) * K u x.2 * H (x.1, u, x.2) =
        ψ x.2 * ((∏ b, bondWeight ρ β (x.1 b * (u b)⁻¹)) * (q u).re) := fun u ↦ by
      have hK0 : K u x.2 ≠ 0 := (hc.trans_le (hKc _ _)).ne'
      simp only [hHd]
      field_simp
    simp only [hpt]
    rw [integral_const_mul, mul_comm]
    congr 1
    have hre := integral_re (𝕜 := ℂ) (integrable_bondWeight_mul ρ ν β hρ x.1 hqm hqC)
    simp only [RCLike.re_to_complex] at hre
    rw [blockConvolution, ← hre]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ (Complex.re_ofReal_mul _ _).symm)
  have hH'm : Measurable fun y : (B → G) × Y ↦ (q y.1).re * ψ y.2 / K y.1 y.2 :=
    ((Complex.measurable_re.comp (hqm.comp measurable_fst)).mul (hψ.comp measurable_snd)).div hK
  calc ∫ x, (blockConvolution ρ ν β q x.1).re * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2
        ∂P.map (fun ω ↦ (W ω, R ω))
      = ∫ x, (∫ u, (∏ b, bondWeight ρ β (x.1 b * (u b)⁻¹)) * K u x.2 * H (x.1, u, x.2)
          ∂Measure.pi fun _ : B ↦ ν) / outerNormalizer ρ ν β K x.1 x.2
          ∂P.map (fun ω ↦ (W ω, R ω)) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [hinner])
    _ = ∫ ω, (q (U ω)).re * ψ (R ω) / K (U ω) (R ω) ∂P := h1.symm
    _ = ∫ y, (q y.1).re * ψ y.2 / K y.1 y.2 ∂P.map (fun ω ↦ (U ω, R ω)) :=
        (integral_map (hU.prodMk hR).aemeasurable hH'm.aestronglyMeasurable).symm

omit [IsTopologicalGroup G] [IsProbabilityMeasure ν] in
variable [CompactSpace G] in
/-- **From the polynomial tests to the continuous tests**: two laws of `(W, R)` that agree on
`Re p(W) ψ(R) / Z(W, R)` for every coordinate polynomial `p` agree on `f(W) ψ(R) / Z(W, R)` for
every continuous `f` (`exists_mem_blockPolynomials_norm_sub_lt`, `Z ≥ m₀ c > 0`). -/
theorem integral_mul_div_eq_of_forall_poly (hρc : Continuous fun g ↦ (ρ g : Matrix n n ℂ))
    (hρi : Function.Injective ρ) {β : ℝ} {K : (B → G) → Y → ℝ} {m₀ c : ℝ} (hm₀ : 0 < m₀)
    (hc : 0 < c) (hZ : ∀ w r, m₀ * c ≤ outerNormalizer ρ ν β K w r)
    (hZm : Measurable fun x : (B → G) × Y ↦ outerNormalizer ρ ν β K x.1 x.2)
    {L L' : Measure ((B → G) × Y)} [IsProbabilityMeasure L] [IsProbabilityMeasure L']
    (f : C(B → G, ℝ)) {ψ : Y → ℝ} (hψ : Measurable ψ) {Cψ : ℝ} (hψC : ∀ y, |ψ y| ≤ Cψ)
    (h : ∀ (N : ℕ) (p : (B → G) → ℂ), p ∈ blockPolynomials ρ B N →
      ∫ x, (p x.1).re * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 ∂L =
        ∫ x, (p x.1).re * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 ∂L') :
    ∫ x, f x.1 * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 ∂L =
      ∫ x, f x.1 * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 ∂L' := by
  have hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l := fun k l ↦
    (hρc.matrix_elem k l).measurable
  set A := (|Cψ| + 1) / (m₀ * c) with hA
  have hmc : 0 < m₀ * c := mul_pos hm₀ hc
  have hA0 : 0 < A := div_pos (by positivity) hmc
  have hψ' : ∀ y, |ψ y| ≤ |Cψ| + 1 := fun y ↦
    (hψC y).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hZp : ∀ x : (B → G) × Y, 0 < outerNormalizer ρ ν β K x.1 x.2 := fun x ↦
    hmc.trans_le (hZ _ _)
  -- a bounded measurable `F(W) ψ(R) / Z` is integrable
  have hint : ∀ (L₀ : Measure ((B → G) × Y)) [IsProbabilityMeasure L₀] (F : (B → G) → ℝ),
      Measurable F → ∀ CF, (∀ w, |F w| ≤ CF) →
      Integrable (fun x ↦ F x.1 * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2) L₀ := by
    intro L₀ _ F hF CF hCF
    refine Integrable.of_bound (((hF.comp measurable_fst).mul (hψ.comp measurable_snd)).div
      hZm).aestronglyMeasurable (CF * A) (Eventually.of_forall fun x ↦ ?_)
    have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF x.1)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hZp x)]
    calc |F x.1| * |ψ x.2| / outerNormalizer ρ ν β K x.1 x.2 ≤ CF * (|Cψ| + 1) / (m₀ * c) :=
          div_le_div₀ (by positivity) (mul_le_mul (hCF x.1) (hψ' _) (abs_nonneg _) hCF0) hmc
            (hZ _ _)
      _ = CF * A := by rw [hA]; ring
  -- one approximation, against one law
  have happrox : ∀ (L₀ : Measure ((B → G) × Y)) [IsProbabilityMeasure L₀] (N : ℕ)
      (p : (B → G) → ℂ), p ∈ blockPolynomials ρ B N → ∀ δ, (∀ x, ‖(f x : ℂ) - p x‖ < δ) →
      dist (∫ x, f x.1 * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 ∂L₀)
        (∫ x, (p x.1).re * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 ∂L₀) ≤ δ * A := by
    intro L₀ _ N p hp δ hδ
    obtain ⟨hpm, Cp, hpC⟩ := measurable_and_bounded_of_mem_blockPolynomials ρ hρ hp
    have hfi := hint L₀ f f.continuous.measurable ‖f‖ fun w ↦ by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm w
    have hpi := hint L₀ (fun w ↦ (p w).re) (Complex.measurable_re.comp hpm) Cp fun w ↦
      (Complex.abs_re_le_norm _).trans (hpC w)
    rw [Real.dist_eq, ← integral_sub hfi hpi, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := δ * A)
      (Eventually.of_forall fun x ↦ ?_)).trans_eq (by rw [probReal_univ, mul_one])
    have hfp : |f x.1 - (p x.1).re| ≤ δ := by
      have hre : ((f x.1 : ℂ) - p x.1).re = f x.1 - (p x.1).re := by simp
      rw [← hre]
      exact (Complex.abs_re_le_norm _).trans (hδ x.1).le
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hfp
    have hsub : f x.1 * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 -
        (p x.1).re * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 =
          (f x.1 - (p x.1).re) * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 := by ring
    rw [hsub, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hZp x)]
    calc |f x.1 - (p x.1).re| * |ψ x.2| / outerNormalizer ρ ν β K x.1 x.2 ≤
          δ * (|Cψ| + 1) / (m₀ * c) :=
          div_le_div₀ (by positivity) (mul_le_mul hfp (hψ' _) (abs_nonneg _) hδ0) hmc (hZ _ _)
      _ = δ * A := by rw [hA]; ring
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨N, p, hp, hfp⟩ := exists_mem_blockPolynomials_norm_sub_lt ρ hρc hρi
    ⟨fun x ↦ (f x : ℂ), by fun_prop⟩ (ε := ε / (2 * A)) (by positivity)
  have e1 := happrox L N p hp _ hfp
  have e2 := happrox L' N p hp _ hfp
  rw [h N p hp] at e1
  rw [dist_comm] at e2
  calc dist (∫ x, f x.1 * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 ∂L)
        (∫ x, f x.1 * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 ∂L') ≤
        ε / (2 * A) * A + ε / (2 * A) * A := (dist_triangle _ _ _).trans (add_le_add e1 e2)
    _ = ε := by field_simp; ring

variable [CompactSpace G] [TopologicalSpace.PseudoMetrizableSpace G] in
/-- **The law of an outer layer is determined through the Wilson block convolution** (YM4/LP
L847–943, in uniqueness form; module docstring). Let `G` be a compact metrizable group with a
faithful continuous unitary representation `ρ` and a probability `ν` invariant under right
multiplication and inversion and positive on open sets (Haar), `β > 0`, and let `P`, `P'` both
resample `U` given `(W, R)` with the density `C_B(W, u) K(u, R) / Z(W, R)` against `ν^B`, for a
measurable `K` with `0 < c ≤ K ≤ M`. If `(U, R)` has the same law under `P` and `P'`, so has
`(W, U, R)`. -/
theorem map_eq_of_outerLayer (hρc : Continuous fun g ↦ (ρ g : Matrix n n ℂ))
    (hρi : Function.Injective ρ) [ν.IsMulRightInvariant] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {β : ℝ} (hβ : 0 < β) {P P' : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {W U : Ω → B → G} {R : Ω → Y} (hW : Measurable W) (hU : Measurable U) (hR : Measurable R)
    {K : (B → G) → Y → ℝ} (hK : Measurable (Function.uncurry K)) {c M : ℝ} (hc : 0 < c)
    (hKc : ∀ u r, c ≤ K u r) (hKM : ∀ u r, K u r ≤ M)
    (hP : ∀ H : (B → G) × (B → G) × Y → ℝ, Measurable H → (∃ C, ∀ x, |H x| ≤ C) →
      ∫ ω, H (W ω, U ω, R ω) ∂P = ∫ ω, (∫ u, (∏ b, bondWeight ρ β (W ω b * (u b)⁻¹)) *
        K u (R ω) * H (W ω, u, R ω) ∂Measure.pi fun _ : B ↦ ν) /
          outerNormalizer ρ ν β K (W ω) (R ω) ∂P)
    (hP' : ∀ H : (B → G) × (B → G) × Y → ℝ, Measurable H → (∃ C, ∀ x, |H x| ≤ C) →
      ∫ ω, H (W ω, U ω, R ω) ∂P' = ∫ ω, (∫ u, (∏ b, bondWeight ρ β (W ω b * (u b)⁻¹)) *
        K u (R ω) * H (W ω, u, R ω) ∂Measure.pi fun _ : B ↦ ν) /
          outerNormalizer ρ ν β K (W ω) (R ω) ∂P')
    (hUR : P.map (fun ω ↦ (U ω, R ω)) = P'.map (fun ω ↦ (U ω, R ω))) :
    P.map (fun ω ↦ (W ω, U ω, R ω)) = P'.map (fun ω ↦ (W ω, U ω, R ω)) := by
  have hρ : ∀ k l, Measurable fun g ↦ (ρ g : Matrix n n ℂ) k l := fun k l ↦
    (hρc.matrix_elem k l).measurable
  have hWR : Measurable fun ω ↦ (W ω, R ω) := hW.prodMk hR
  have : IsProbabilityMeasure (P.map fun ω ↦ (W ω, R ω)) :=
    (Measure.isProbabilityMeasure_map_iff hWR.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P'.map fun ω ↦ (W ω, R ω)) :=
    (Measure.isProbabilityMeasure_map_iff hWR.aemeasurable).2 inferInstance
  set m₀ := Real.exp (-(|β| * Fintype.card n)) ^ Fintype.card B with hm₀d
  have hm₀ : 0 < m₀ := pow_pos (Real.exp_pos _) _
  have hZ : ∀ w r, m₀ * c ≤ outerNormalizer ρ ν β K w r :=
    le_outerNormalizer ρ hρ ν β hK hc.le hKc hKM
  have hZpos : ∀ w r, 0 < outerNormalizer ρ ν β K w r := fun w r ↦
    (mul_pos hm₀ hc).trans_le (hZ w r)
  have hZm := measurable_outerNormalizer ρ hρ ν β hK
  -- the polynomial tests
  have h1 : ∀ (N : ℕ) (p : (B → G) → ℂ), p ∈ blockPolynomials ρ B N → ∀ ψ : Y → ℝ,
      Measurable ψ → ∀ Cψ, (∀ y, |ψ y| ≤ Cψ) →
      ∫ x, (p x.1).re * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 ∂P.map (fun ω ↦ (W ω, R ω)) =
        ∫ x, (p x.1).re * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2
          ∂P'.map (fun ω ↦ (W ω, R ω)) := by
    intro N p hp ψ hψ Cψ hψC
    obtain ⟨q, hq, rfl⟩ := exists_blockConvolution_eq ρ ν hρc hβ hp
    obtain ⟨hqm, Cq, hqC⟩ := measurable_and_bounded_of_mem_blockPolynomials ρ hρ hq
    rw [integral_re_mul_div_outerNormalizer ρ ν hρ hW hU hR hK hc hKc hP hqm hqC hψ hψC,
      integral_re_mul_div_outerNormalizer ρ ν hρ hW hU hR hK hc hKc hP' hqm hqC hψ hψC, hUR]
  -- the continuous tests
  have h2 : ∀ (f : C(B → G, ℝ)) (ψ : Y → ℝ), Measurable ψ → ∀ Cψ, (∀ y, |ψ y| ≤ Cψ) →
      ∫ x, f x.1 * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2 ∂P.map (fun ω ↦ (W ω, R ω)) =
        ∫ x, f x.1 * ψ x.2 / outerNormalizer ρ ν β K x.1 x.2
          ∂P'.map (fun ω ↦ (W ω, R ω)) := by
    intro f ψ hψ Cψ hψC
    exact integral_mul_div_eq_of_forall_poly ρ ν hρc hρi hm₀ hc hZ hZm f hψ hψC
      (fun N p hp ↦ h1 N p hp ψ hψ Cψ hψC)
  -- the laws of `(W, R)`
  have hLL : P.map (fun ω ↦ (W ω, R ω)) = P'.map (fun ω ↦ (W ω, R ω)) := by
    refine Measure.ext_prod_of_forall_integral_mul_indicator
      (g := fun x ↦ (outerNormalizer ρ ν β K x.1 x.2)⁻¹) hZm.inv
      (fun x ↦ inv_pos.2 (hZpos _ _)) (C := (m₀ * c)⁻¹)
      (fun x ↦ inv_anti₀ (mul_pos hm₀ hc) (hZ _ _)) fun f E hE ↦ ?_
    have h := h2 f.toContinuousMap (E.indicator 1) (measurable_one.indicator hE) 1
      fun y ↦ by by_cases hy : y ∈ E <;> simp [hy]
    simp only [BoundedContinuousFunction.coe_toContinuousMap, div_eq_mul_inv] at h
    exact h
  -- the laws of `(W, U, R)`
  refine Measure.ext fun S hS ↦ ?_
  have hSm : Measurable (S.indicator (1 : (B → G) × (B → G) × Y → ℝ)) :=
    measurable_one.indicator hS
  have hSb : ∃ C, ∀ x, |S.indicator (1 : (B → G) × (B → G) × Y → ℝ) x| ≤ C :=
    ⟨1, fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]⟩
  have e := integral_eq_integral_map_of_outerResampling ρ ν hρ hW hR hK hP hSm hSb
  have e' := integral_eq_integral_map_of_outerResampling ρ ν hρ hW hR hK hP' hSm hSb
  have hWUR : Measurable fun ω ↦ (W ω, U ω, R ω) := hW.prodMk (hU.prodMk hR)
  have hreal : (P.map fun ω ↦ (W ω, U ω, R ω)).real S =
      (P'.map fun ω ↦ (W ω, U ω, R ω)).real S := by
    rw [← integral_indicator_one hS, ← integral_indicator_one hS,
      integral_map hWUR.aemeasurable hSm.aestronglyMeasurable,
      integral_map hWUR.aemeasurable hSm.aestronglyMeasurable, e, e', hLL]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal

end LatticeGauge
