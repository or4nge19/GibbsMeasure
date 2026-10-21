/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SiteReflectionPositivity
public import GibbsMeasure.Specification.BlockView
public import GibbsMeasure.Specification.ReflectionPositivity.Complex
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# The chessboard estimate for the Wilson weight

Split every link of the cubic torus `(ℤ/2N)ᵈ` at its midpoint, `U l = (V (.inl l))⁻¹ * V (.inr l)`.
Every half-link is at exactly one site, so the half-link field is a spin system on the sites
with the star of `2d` half-links at a site as spin (`halfLinkStar`). The Wilson measure of these
stars (`wilsonStarMeasure`: independent half-links weighted by `exp (β ∑ₚ re tr ρ (U_p))`) is
periodic (`measurePreserving_shift_wilsonStarMeasure`), invariant under the reflections
`x_k ↦ -1 - x_k` between the sites, which act on stars as GibbsMeasure's generalized reflections
with the exchange `starReflAt k` of the two half-links of direction `k` as spin involution
(`halfLinkStar_comp_halfLinkReflAt`, `measurePreserving_genReflectionAt_wilsonStarMeasure`), and
reflection positive for them (`isReflectionPositive_wilsonStarMeasure`, from link reflection
positivity in half-link variables, Osterwalder–Seiler). These are the hypotheses of Georgii's
chessboard estimate (17.11): for bounded functions `f_x` of the stars,
`|μ(∏ₓ f_x)|^{(2N)^d} ≤ ∏_y μ(∏ₓ f_y ∘ τ^x)` (`abs_integral_wilsonStarMeasure_prod_pow_le`).

On `(ℤ/2Nℓ)ᵈ` the blocks `ℓ c + {0, …, ℓ - 1}ᵈ`, `c ∈ (ℤ/2N)ᵈ`, are the cells. The
coarse-graining `GibbsMeasure.blockView` gives the chessboard estimate for bounded functions of
the half-link stars of the cells, `|μ(∏_c f_c)|^{(2N)^d} ≤ ∏_{c'} μ(∏_c f_{c'} ∘ τ^c)`, where
`τ^c` carries `f_{c'}` to the cell `c` by the block reflections
(`abs_integral_wilsonStarMeasure_prod_blockView_pow_le`; in half-link integrals,
`abs_integral_prod_blockView_halfLinkStar_mul_exp_pow_le`). A link with both ends in a cell
(`cellLinks`) is glued from the stars of the cell (`inv_mul_eq_cellGlue_blockView`), so this is
the chessboard estimate for real observables `F_c` of the links of the cells
(`abs_integral_prod_mul_exp_pow_le_of_cellLinks`).

For a unitary representation over `ℂ` the Wilson measure of the stars is reflection positive in
the complex (Hermitian) sense, `0 ≤ μ(conj (F ∘ r̃_k) F)` for complex bounded `F`
(`isReflectionPositiveOn_wilsonStarMeasure`), and the chessboard estimate holds for complex
observables, the copies at the cells of odd parity being conjugated
(`norm_integral_prod_mul_exp_pow_le_of_cellLinks_complex`, with the chessboard values real and
nonnegative, `integral_prod_chessCopy_blockView_halfLinkStar_mul_exp_nonneg`). For one observable
`F` of a cell `c₀` (all others `1`) this is `‖⟨F⟩‖^{|𝒞|} ≤ ⟨∏_c F^{[c]}⟩`
(`norm_integral_mul_exp_pow_le_of_cellLinks_complex`), the copy `F^{[c]}` reading the half-link
stars of `c` through the block reflections `τ^c` as stars of `c₀`: [Y] Proposition 6.2(i), the
chessboard estimate for complex cell observables, Lemma 3.9 with one cell occupied, with the
copies carried from the origin cell (by periodicity of the measure the same chessboard value as
the copies based at `c₀`; that identification and the reading of `F^{[c]}` as
`(F(U ∘ ω))^{⟨sg ω⟩}` on links are not made here). Normalised by
`Z₀ = ∫ w > 0`, `‖Z‖ / Z₀ ≤ ∏_c P_c^{1/|𝒞|}` (`norm_div_le_prod_rpow_of_cellLinks_complex`), the
chessboard hypothesis of `norm_iteratedFDeriv_log_le_of_chessboard`.
-/

public section

open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate ENNReal NNReal

namespace LatticeGauge

variable {G 𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {d N : ℕ}

/-! ### Half-link stars -/

/-- The star of half-links at the site `x`: `.inl μ` is the half of the link `⟨x, μ⟩` at `x`,
`.inr μ` the half of the link `⟨x - e_μ, μ⟩` at `x`. -/
@[expose]
def halfLinkStar
    (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) →
      G)
    (x : Fin d → ZMod (2 * N)) : Fin d ⊕ Fin d → G :=
  Sum.elim (fun μ ↦ V (.inl ⟨x, μ⟩)) fun μ ↦ V (.inr ⟨x - Pi.single μ 1, μ⟩)

theorem measurable_halfLinkStar [MeasurableSpace G] :
    Measurable (halfLinkStar (G := G) (d := d) (N := N)) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun s ↦ by
    rcases s with μ | μ <;> exact measurable_pi_apply _

/-- The exchange of the two half-links of direction `k` in a star: the spin involution of the
reflection across `x_k = -1/2` (`halfLinkStar_comp_halfLinkReflAt`). -/
@[expose]
def starReflAt [MeasurableSpace G] (k : Fin d) : (Fin d ⊕ Fin d → G) ≃ᵐ (Fin d ⊕ Fin d → G) :=
  MeasurableEquiv.ofInvolutive (fun s ↦ s ∘ Equiv.swap (.inl k) (.inr k))
    (fun s ↦ by funext; simp) (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

theorem starReflAt_apply [MeasurableSpace G] (k : Fin d) (s : Fin d ⊕ Fin d → G) :
    starReflAt k s = s ∘ Equiv.swap (.inl k) (.inr k) :=
  rfl

theorem starReflAt_starReflAt [MeasurableSpace G] (k : Fin d) (s : Fin d ⊕ Fin d → G) :
    starReflAt k (starReflAt k s) = s := by
  funext
  simp [starReflAt_apply]

/-- **The reflection across `x_k = -1/2` acts on stars as a generalized reflection**:
`halfLinkReflAt N k` maps the star at `x` onto the star at `R x`, exchanging its two half-links
of direction `k`. -/
theorem halfLinkStar_comp_halfLinkReflAt [MeasurableSpace G] (k : Fin d)
    (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) →
      G) :
    halfLinkStar (V ∘ halfLinkReflAt N k) =
      (GibbsMeasure.genReflectionAt N starReflAt k).toFun (halfLinkStar V) := by
  funext x s
  rw [GibbsMeasure.genReflectionAt_toFun_apply, starReflAt_apply]
  rcases s with μ | μ <;> by_cases hμ : μ = k
  · subst hμ
    simp [halfLinkStar, halfLinkReflAt_inl_self]
  · simp [halfLinkStar, halfLinkReflAt_inl_of_ne hμ, Equiv.swap_apply_of_ne_of_ne, hμ]
  · subst hμ
    simp [halfLinkStar, halfLinkReflAt_inr_self, GibbsMeasure.torusReflAt_sub_single_self]
  · simp [halfLinkStar, halfLinkReflAt_inr_of_ne hμ, GibbsMeasure.torusReflAt_sub_single_of_ne hμ,
      Equiv.swap_apply_of_ne_of_ne, hμ]

/-- The translation `⟨x, μ⟩ ↦ ⟨x + a, μ⟩` of the half-links. -/
@[expose]
def halfLinkTranslate (a : Fin d → ZMod (2 * N)) :
    LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ≃
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) :=
  Equiv.sumCongr (LatticeLink.congr (Equiv.addRight a) (Equiv.refl _))
    (LatticeLink.congr (Equiv.addRight a) (Equiv.refl _))

/-- The translation by `-j` acts on stars as GibbsMeasure's shift by `j`. -/
theorem halfLinkStar_comp_halfLinkTranslate [MeasurableSpace G] (j : Fin d → ZMod (2 * N))
    (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) →
      G) :
    halfLinkStar (V ∘ halfLinkTranslate (-j)) =
      (GibbsMeasure.shift (Fin d ⊕ Fin d → G) j).toFun (halfLinkStar V) := by
  funext x s
  rcases s with μ | μ
  · simp [halfLinkStar, halfLinkTranslate, sub_eq_add_neg]
  · simp [halfLinkStar, halfLinkTranslate, sub_eq_add_neg, add_right_comm]

variable [Group G] [NeZero N]

/-! ### Symmetries of the Wilson action -/

/-- The Wilson action is translation invariant. -/
theorem sum_re_trace_plaquetteHolonomy_translate (ρ : G →* unitaryGroup n 𝕜)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) (a : Fin d → ZMod (2 * N)) :
    ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ U ⟨l.site + a, l.dir⟩) p) : Matrix n n 𝕜)) =
    ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n n 𝕜)) := by
  refine Fintype.sum_equiv (LatticePlaquette.translate a) _ _ ?_
  rintro ⟨x, μ, ν, h⟩
  exact congrArg (fun g ↦ RCLike.re (trace (ρ g : Matrix n n 𝕜)))
    (squareHolonomy_translate _ U a x μ ν)

/-- The Wilson action is invariant under the reflection across `x_k = -1/2`. -/
theorem sum_re_trace_plaquetteHolonomy_gaugeReflAt (ρ : G →* unitaryGroup n 𝕜) (k : Fin d)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) (gaugeReflAt N k U) p) :
        Matrix n n 𝕜)) =
    ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n n 𝕜)) := by
  refine Fintype.sum_equiv (plaquetteReflAt N k) _ _ ?_
  rintro ⟨x, μ, ν, h⟩
  rw [plaquetteReflAt_apply k x h]
  exact re_trace_squareHolonomy_gaugeReflAt ρ k U x h.ne

/-! ### The Wilson measure of the stars -/

theorem measurable_exp_re_trace_halfLink [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (ρ : G →* unitaryGroup n 𝕜)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j) (β : ℝ) :
    Measurable fun V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
        LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G ↦
      Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜))) := by
  have hΦ : Measurable fun (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G)
      (l : LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ↦ (V (.inl l))⁻¹ * V (.inr l) :=
    Measurable.of_eval fun l ↦ (measurable_pi_apply _).inv.mul (measurable_pi_apply _)
  exact Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
    RCLike.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      (hρ i i).comp ((measurable_plaquetteHolonomy _ p).comp hΦ))))

/-- **The Wilson measure of the half-link stars** (unnormalized): independent half-links of law
`ν`, weighted by the Wilson weight `exp (β ∑ₚ re tr ρ (U_p))` of the glued field
`U l = (V (.inl l))⁻¹ * V (.inr l)`, read site by site through `halfLinkStar`. -/
@[expose]
noncomputable def wilsonStarMeasure [MeasurableSpace G] (d N : ℕ) [NeZero N] (ν : Measure G)
    (ρ : G →* unitaryGroup n 𝕜) (β : ℝ) :
    Measure ((Fin d → ZMod (2 * N)) → Fin d ⊕ Fin d → G) :=
  (((Measure.pi fun _ : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ↦ ν)).withDensity fun V ↦ ENNReal.ofReal
    (Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜))))).map halfLinkStar

instance [MeasurableSpace G] {ν : Measure G} [IsFiniteMeasure ν] (ρ : G →* unitaryGroup n 𝕜)
    (β : ℝ) : IsFiniteMeasure (wilsonStarMeasure d N ν ρ β) := by
  have hfin : IsFiniteMeasure ((Measure.pi fun _ : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ↦ ν).withDensity fun V ↦ ENNReal.ofReal
        (Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜))))) := by
    refine isFiniteMeasure_withDensity_ofReal (HasFiniteIntegral.of_bounded
      (C := Real.exp (|β| * ∑ _p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
        (Fintype.card n : ℝ))) (Filter.Eventually.of_forall fun V ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun p _ ↦ UnitaryGroup.abs_re_trace_le_card _)) (abs_nonneg β)
  unfold wilsonStarMeasure
  infer_instance

/-- Integrals against the Wilson measure of the stars are Wilson-weighted half-link integrals. -/
theorem integral_wilsonStarMeasure [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    {ν : Measure G} (ρ : G →* unitaryGroup n 𝕜)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j) (β : ℝ)
    {g : ((Fin d → ZMod (2 * N)) → Fin d ⊕ Fin d → G) → ℝ} (hg : Measurable g) :
    ∫ ω, g ω ∂wilsonStarMeasure d N ν ρ β = ∫ V, g (halfLinkStar V) *
      Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜))) ∂Measure.pi fun _ ↦ ν := by
  have hw := measurable_exp_re_trace_halfLink (d := d) (N := N) ρ hρ β
  rw [wilsonStarMeasure, integral_map measurable_halfLinkStar.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  ring

/-- The Wilson weight of the half-links is translation invariant. -/
theorem exp_re_trace_halfLink_comp_halfLinkTranslate (ρ : G →* unitaryGroup n 𝕜) (β : ℝ)
    (a : Fin d → ZMod (2 * N))
    (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) →
      G) :
    Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ ((V ∘ halfLinkTranslate a) (.inl l))⁻¹ * (V ∘ halfLinkTranslate a) (.inr l)) p) :
          Matrix n n 𝕜))) =
    Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜))) := by
  have h : (fun l ↦ ((V ∘ halfLinkTranslate a) (.inl l))⁻¹ * (V ∘ halfLinkTranslate a) (.inr l)) =
      fun l ↦ (V (.inl ⟨l.site + a, l.dir⟩))⁻¹ * V (.inr ⟨l.site + a, l.dir⟩) := by
    funext ⟨x, μ⟩
    rfl
  rw [h, sum_re_trace_plaquetteHolonomy_translate ρ (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) a]

/-- The Wilson weight of the half-links is invariant under the reflection across
`x_k = -1/2`. -/
theorem exp_re_trace_halfLink_comp_halfLinkReflAt (ρ : G →* unitaryGroup n 𝕜) (β : ℝ)
    (k : Fin d)
    (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) →
      G) :
    Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ ((V ∘ halfLinkReflAt N k) (.inl l))⁻¹ * (V ∘ halfLinkReflAt N k) (.inr l)) p) :
          Matrix n n 𝕜))) =
    Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜))) := by
  rw [inv_mul_comp_halfLinkReflAt, sum_re_trace_plaquetteHolonomy_gaugeReflAt]

/-- **The Wilson measure of the stars is periodic.** -/
theorem measurePreserving_shift_wilsonStarMeasure [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] {ν : Measure G} [IsFiniteMeasure ν] (ρ : G →* unitaryGroup n 𝕜)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j) (β : ℝ)
    (j : Fin d → ZMod (2 * N)) :
    MeasurePreserving (GibbsMeasure.shift (Fin d ⊕ Fin d → G) j).toFun
      (wilsonStarMeasure d N ν ρ β) (wilsonStarMeasure d N ν ρ β) := by
  have hpi : MeasurePreserving
      (fun V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
        LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G ↦ V ∘ halfLinkTranslate (-j))
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
    measurePreserving_arrowCongr' (fun _ ↦ ν) (fun _ ↦ ν) (halfLinkTranslate (-j)).symm
      (MeasurableEquiv.refl G) fun _ ↦ MeasurePreserving.id ν
  exact (hpi.withDensity_of_comp_eq (measurable_exp_re_trace_halfLink ρ hρ β).ennreal_ofReal
    fun V ↦ congrArg ENNReal.ofReal (exp_re_trace_halfLink_comp_halfLinkTranslate ρ β (-j) V)
    ).map_of_comp_eq measurable_halfLinkStar measurable_halfLinkStar
      (GibbsMeasure.Transformation.measurable_toFun _)
      (funext fun V ↦ (halfLinkStar_comp_halfLinkTranslate j V).symm)

/-- **The Wilson measure of the stars is invariant under the reflections across `x_k = -1/2`.** -/
theorem measurePreserving_genReflectionAt_wilsonStarMeasure [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {ν : Measure G} [IsFiniteMeasure ν]
    (ρ : G →* unitaryGroup n 𝕜) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j)
    (β : ℝ) (k : Fin d) :
    MeasurePreserving (GibbsMeasure.genReflectionAt N starReflAt k).toFun
      (wilsonStarMeasure d N ν ρ β) (wilsonStarMeasure d N ν ρ β) := by
  have hpi : MeasurePreserving
      (fun V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
        LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G ↦ V ∘ halfLinkReflAt N k)
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
    measurePreserving_arrowCongr' (fun _ ↦ ν) (fun _ ↦ ν) (halfLinkReflAt N k).symm
      (MeasurableEquiv.refl G) fun _ ↦ MeasurePreserving.id ν
  exact (hpi.withDensity_of_comp_eq (measurable_exp_re_trace_halfLink ρ hρ β).ennreal_ofReal
    fun V ↦ congrArg ENNReal.ofReal (exp_re_trace_halfLink_comp_halfLinkReflAt ρ β k V)
    ).map_of_comp_eq measurable_halfLinkStar measurable_halfLinkStar
      (GibbsMeasure.Transformation.measurable_toFun _)
      (funext fun V ↦ (halfLinkStar_comp_halfLinkReflAt k V).symm)

/-- **The Wilson measure of the stars is reflection positive** for the reflections across
`x_k = -1/2` (Osterwalder–Seiler), in GibbsMeasure's sense: `0 ≤ μ(f · f ∘ r̃_k)` for every
bounded `f` of the stars in `x_k < N`. -/
theorem isReflectionPositive_wilsonStarMeasure [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] {ν : Measure G} [IsFiniteMeasure ν] (ρ : G →* unitaryGroup n 𝕜)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j) {β : ℝ} (hβ : 0 ≤ β)
    (k : Fin d) :
    GibbsMeasure.IsReflectionPositive (GibbsMeasure.torusPosAt N k)
      (GibbsMeasure.genReflectionAt N starReflAt k) (wilsonStarMeasure d N ν ρ β) := by
  intro f hf hfb
  obtain ⟨C, hC⟩ := hfb
  have hfm : Measurable f := hf.mono cylinderEvents_le_pi le_rfl
  have hdep := hf.dependsOn_of_cylinderEvents
  rw [integral_wilsonStarMeasure ρ hρ β
    (g := fun ω ↦ f ω * f ((GibbsMeasure.genReflectionAt N starReflAt k).toFun ω))
    (hfm.mul (hfm.comp (GibbsMeasure.Transformation.measurable_toFun _)))]
  simp only [← halfLinkStar_comp_halfLinkReflAt]
  have h := integral_conj_halfLinkReflAt_mul_mul_exp_re_trace_nonneg (ν := ν) k ρ hρ hβ
    (F := fun V ↦ ((f (halfLinkStar V) : ℝ) : 𝕜))
    (RCLike.continuous_ofReal.measurable.comp (hfm.comp measurable_halfLinkStar))
    (fun V V' hV ↦ congrArg _ (hdep fun x hx ↦ funext fun s ↦ by
      rcases s with μ | μ
      · exact hV (.inl ⟨x, μ⟩) hx
      · refine hV (.inr ⟨x - Pi.single μ 1, μ⟩) ?_
        change ((x - Pi.single μ 1 + Pi.single μ 1 : Fin d → ZMod (2 * N)) k).val < N
        rwa [sub_add_cancel]))
    (C := C) fun V ↦ by rw [RCLike.norm_ofReal]; exact hC _
  simp only [RCLike.conj_ofReal, ← RCLike.ofReal_mul, integral_ofReal, RCLike.ofReal_nonneg] at h
  refine h.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_))
  ring

/-! ### The chessboard estimate -/

/-- **The chessboard estimate for the Wilson weight, on stars** (Georgii (17.11) for the Wilson
measure of the stars): for bounded measurable functions `f_x` of the half-link stars,
`|μ(∏ₓ f_x)|^{(2N)^d} ≤ ∏_y μ(∏ₓ f_y ∘ τ^x)`, `τ^x` iterating the exchanges `starReflAt`. -/
theorem abs_integral_wilsonStarMeasure_prod_pow_le [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {ν : Measure G} [IsFiniteMeasure ν]
    (ρ : G →* unitaryGroup n 𝕜) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j)
    {β : ℝ} (hβ : 0 ≤ β)
    {f : (Fin (d + 1) → ZMod (2 * N)) → (Fin (d + 1) ⊕ Fin (d + 1) → G) → ℝ}
    (hf : ∀ x, Measurable (f x)) {C : ℝ} (hC : ∀ x s, |f x s| ≤ C) :
    |∫ ω, ∏ x, f x (ω x) ∂wilsonStarMeasure (d + 1) N ν ρ β| ^ ((2 * N) ^ (d + 1)) ≤
      ∏ y, ∫ ω, ∏ x, f y (GibbsMeasure.tauPow starReflAt x (ω x))
        ∂wilsonStarMeasure (d + 1) N ν ρ β :=
  GibbsMeasure.abs_integral_prod_pow_le_pi (fun k s ↦ starReflAt_starReflAt k s)
    (measurePreserving_shift_wilsonStarMeasure ρ hρ β)
    (measurePreserving_genReflectionAt_wilsonStarMeasure ρ hρ β)
    (isReflectionPositive_wilsonStarMeasure ρ hρ hβ) hf hC

/-- **The chessboard estimate for the Wilson weight, on cells** (real observables). On
`(ℤ/2Nℓ)^d`, `d ≥ 1`, with cells the blocks `ℓ c + {0, …, ℓ - 1}^d`,
`c ∈ (ℤ/2N)^d`: for bounded measurable functions `f_c` of the half-link stars of a cell,
`|μ(∏_c f_c)|^{(2N)^d} ≤ ∏_{c'} μ(∏_c f_{c'} ∘ τ^c)`, where `τ^c` carries `f_{c'}` to the cell `c`
by the block reflections (`GibbsMeasure.blockReflAt`) and `μ` is the Wilson measure of the
stars. -/
theorem abs_integral_wilsonStarMeasure_prod_blockView_pow_le {ℓ : ℕ} [NeZero ℓ]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {ν : Measure G} [IsFiniteMeasure ν]
    (ρ : G →* unitaryGroup n 𝕜) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j)
    {β : ℝ} (hβ : 0 ≤ β)
    {f : (Fin (d + 1) → ZMod (2 * N)) → ((Fin (d + 1) → Fin ℓ) → Fin (d + 1) ⊕ Fin (d + 1) → G)
      → ℝ} (hf : ∀ c, Measurable (f c)) {C : ℝ} (hC : ∀ c s, |f c s| ≤ C) :
    |∫ ω, ∏ c, f c (GibbsMeasure.blockView ω c) ∂wilsonStarMeasure (d + 1) (N * ℓ) ν ρ β| ^
        ((2 * N) ^ (d + 1)) ≤
      ∏ c', ∫ ω, ∏ c, f c' (GibbsMeasure.tauPow (GibbsMeasure.blockReflAt ℓ starReflAt) c
        (GibbsMeasure.blockView ω c)) ∂wilsonStarMeasure (d + 1) (N * ℓ) ν ρ β :=
  GibbsMeasure.abs_integral_prod_blockView_pow_le (fun k s ↦ starReflAt_starReflAt k s)
    (measurePreserving_shift_wilsonStarMeasure ρ hρ β)
    (measurePreserving_genReflectionAt_wilsonStarMeasure ρ hρ β)
    (isReflectionPositive_wilsonStarMeasure ρ hρ hβ) hf hC

/-- **The chessboard estimate for the Wilson weight** in half-link variables, on cells (real
observables): on `(ℤ/2Nℓ)^d`, `d ≥ 1`, with independent half-links of a
finite law `ν` and `w = exp (β ∑ₚ re tr ρ (U_p))`, `β ≥ 0`, for bounded measurable functions
`f_c` of the half-links of the cell `c`,
`|∫ (∏_c f_c) w|^{(2N)^d} ≤ ∏_{c'} ∫ (∏_c f_{c'} reflected to c) w`. -/
theorem abs_integral_prod_blockView_halfLinkStar_mul_exp_pow_le {ℓ : ℕ} [NeZero ℓ]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {ν : Measure G} [IsFiniteMeasure ν]
    (ρ : G →* unitaryGroup n 𝕜) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j)
    {β : ℝ} (hβ : 0 ≤ β)
    {f : (Fin (d + 1) → ZMod (2 * N)) → ((Fin (d + 1) → Fin ℓ) → Fin (d + 1) ⊕ Fin (d + 1) → G)
      → ℝ} (hf : ∀ c, Measurable (f c)) {C : ℝ} (hC : ∀ c s, |f c s| ≤ C) :
    |∫ V, (∏ c, f c (GibbsMeasure.blockView (halfLinkStar V) c)) *
      Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜)))
        ∂Measure.pi fun _ ↦ ν| ^ ((2 * N) ^ (d + 1)) ≤
      ∏ c', ∫ V, (∏ c, f c' (GibbsMeasure.tauPow (GibbsMeasure.blockReflAt ℓ starReflAt) c
          (GibbsMeasure.blockView (halfLinkStar V) c))) *
        Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜)))
          ∂Measure.pi fun _ ↦ ν := by
  have h := abs_integral_wilsonStarMeasure_prod_blockView_pow_le (ν := ν) ρ hρ hβ hf hC
  rwa [integral_wilsonStarMeasure ρ hρ β (g := fun ω ↦ ∏ c, f c (GibbsMeasure.blockView ω c))
      (Finset.measurable_prod _ fun c _ ↦ (hf c).comp
        ((measurable_pi_apply c).comp GibbsMeasure.measurable_blockView)),
    Finset.prod_congr rfl fun c' _ ↦ integral_wilsonStarMeasure ρ hρ β
      (g := fun ω ↦ ∏ c, f c' (GibbsMeasure.tauPow (GibbsMeasure.blockReflAt ℓ starReflAt) c
        (GibbsMeasure.blockView ω c)))
      (Finset.measurable_prod _ fun c _ ↦ (hf c').comp ((GibbsMeasure.measurable_tauPow _ c).comp
        ((measurable_pi_apply c).comp GibbsMeasure.measurable_blockView)))] at h

/-! ### Observables of the links of a cell -/

/-- The links of the cell `c` of `(ℤ/2Nℓ)ᵈ`: those with both ends in the block
`ℓ c + {0, …, ℓ - 1}ᵈ`. -/
@[expose]
def cellLinks (ℓ : ℕ) (c : Fin d → ZMod (2 * N)) :
    Set (LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d)) :=
  {l | ∃ r r' : Fin d → Fin ℓ, l.site = (fun m ↦ GibbsMeasure.blockSite N ℓ (c m) (r m)) ∧
    l.site + Pi.single l.dir 1 = fun m ↦ GibbsMeasure.blockSite N ℓ (c m) (r' m)}

/-- The gauge field on the links of the cell `c` glued from half-link stars `e` of the cell,
`U ⟨x, μ⟩ = (e_x (.inl μ))⁻¹ * e_{x + e_μ} (.inr μ)`, and `1` off the cell. -/
@[expose]
noncomputable def cellGlue {ℓ : ℕ} (c : Fin d → ZMod (2 * N))
    (e : (Fin d → Fin ℓ) → Fin d ⊕ Fin d → G) :
    LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G :=
  open Classical in fun l ↦
    if h : l ∈ cellLinks ℓ c then (e h.choose (.inl l.dir))⁻¹ * e h.choose_spec.choose (.inr l.dir)
    else 1

omit [NeZero N] in
theorem measurable_cellGlue [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {ℓ : ℕ}
    (c : Fin d → ZMod (2 * N)) : Measurable (cellGlue (G := G) (ℓ := ℓ) c) :=
  Measurable.of_eval fun l ↦ by
    unfold cellGlue
    split_ifs <;> fun_prop

omit [NeZero N] in
/-- The links of a cell are glued from the half-link stars of the cell. -/
theorem inv_mul_eq_cellGlue_blockView {ℓ : ℕ} (c : Fin d → ZMod (2 * N))
    (V : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) ⊕
      LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G)
    {l : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d)} (hl : l ∈ cellLinks ℓ c) :
    (V (.inl l))⁻¹ * V (.inr l) = cellGlue c (GibbsMeasure.blockView (halfLinkStar V) c) l := by
  obtain ⟨h₁, h₂⟩ := hl.choose_spec.choose_spec
  rw [cellGlue, dite_eq_left hl]
  simp only [GibbsMeasure.blockView, halfLinkStar, Sum.elim_inl, Sum.elim_inr, ← h₁, ← h₂,
    add_sub_cancel_right]

/-- **The chessboard estimate for the Wilson weight, for observables of the links of the cells**
(real observables): on `(ℤ/2Nℓ)^d`, `d ≥ 1`, with independent half-links of a
finite law `ν`, `U l = (V (.inl l))⁻¹ * V (.inr l)` and `w = exp (β ∑ₚ re tr ρ (U_p))`, `β ≥ 0`,
for bounded measurable functions `F_c` of the links of the cell `c`,
`|∫ (∏_c F_c(U)) w|^{(2N)^d} ≤ ∏_{c'} ∫ (∏_c F_{c'}(cellGlue c' (τ^c V_c))) w`: the copy of
`F_{c'}` at `c` reads the half-link stars of `c`, carried by the reflections `τ^c` of the faces
between, as stars of `c'`. -/
theorem abs_integral_prod_mul_exp_pow_le_of_cellLinks {ℓ : ℕ} [NeZero ℓ] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {ν : Measure G} [IsFiniteMeasure ν]
    (ρ : G →* unitaryGroup n 𝕜) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j)
    {β : ℝ} (hβ : 0 ≤ β)
    {F : (Fin (d + 1) → ZMod (2 * N)) →
      (LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) → ℝ}
    (hF : ∀ c, Measurable (F c)) (hFc : ∀ c, DependsOn (F c) (cellLinks ℓ c)) {C : ℝ}
    (hC : ∀ c U, |F c U| ≤ C) :
    |∫ V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
        LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G,
      (∏ c, F c fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) *
      Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜)))
        ∂Measure.pi fun _ ↦ ν| ^ ((2 * N) ^ (d + 1)) ≤
      ∏ c', ∫ V, (∏ c, F c' (cellGlue c' (GibbsMeasure.tauPow
          (GibbsMeasure.blockReflAt ℓ starReflAt) c (GibbsMeasure.blockView (halfLinkStar V) c)))) *
        Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜)))
          ∂Measure.pi fun _ ↦ ν := by
  have h := abs_integral_prod_blockView_halfLinkStar_mul_exp_pow_le (ν := ν) (ℓ := ℓ) ρ hρ hβ
    (f := fun c e ↦ F c (cellGlue c e)) (fun c ↦ (hF c).comp (measurable_cellGlue c))
    fun c e ↦ hC c _
  have hprod (V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
      LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) :
      ∏ c, F c (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) =
        ∏ c, F c (cellGlue c (GibbsMeasure.blockView (halfLinkStar V) c)) :=
    Finset.prod_congr rfl fun c _ ↦ hFc c fun l hl ↦ inv_mul_eq_cellGlue_blockView c V hl
  simpa only [hprod] using h

/-! ### Complex observables -/

section Complex

/-- Integrals of complex observables against the Wilson measure of the stars are Wilson-weighted
half-link integrals. -/
theorem integral_wilsonStarMeasure_complex [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] {ν : Measure G} (ρ : G →* unitaryGroup n 𝕜)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j) (β : ℝ)
    {g : ((Fin d → ZMod (2 * N)) → Fin d ⊕ Fin d → G) → ℂ} (hg : Measurable g) :
    ∫ ω, g ω ∂wilsonStarMeasure d N ν ρ β = ∫ V, g (halfLinkStar V) *
      (Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜))) : ℂ)
        ∂Measure.pi fun _ ↦ ν := by
  have hw := measurable_exp_re_trace_halfLink (d := d) (N := N) ρ hρ β
  rw [wilsonStarMeasure, integral_map measurable_halfLinkStar.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul]
  ring

/-- **The Wilson measure of the stars is reflection positive for complex observables**
(Osterwalder–Seiler) for the reflections across `x_k = -1/2`: `0 ≤ μ(conj (F ∘ r̃_k) F)` in `ℂ` for
every bounded complex `F` of the stars in `x_k < N`, for a unitary representation over `ℂ`. -/
theorem isReflectionPositiveOn_wilsonStarMeasure [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] {ν : Measure G} [IsFiniteMeasure ν] (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    (k : Fin d) :
    RandomField.IsReflectionPositiveOn (wilsonStarMeasure d N ν ρ β)
      (GibbsMeasure.genReflectionAt N starReflAt k).toFun (GibbsMeasure.torusPosAt N k) := by
  intro F hF hFb
  obtain ⟨C, hC⟩ := hFb
  have hFm : Measurable F := hF.mono cylinderEvents_le_pi le_rfl
  have hdep := hF.dependsOn_of_cylinderEvents
  rw [integral_wilsonStarMeasure_complex ρ hρ β
    (g := fun ω ↦ conj (F ((GibbsMeasure.genReflectionAt N starReflAt k).toFun ω)) * F ω)
    ((Complex.continuous_conj.measurable.comp
      (hFm.comp (GibbsMeasure.Transformation.measurable_toFun _))).mul hFm)]
  simp only [← halfLinkStar_comp_halfLinkReflAt]
  exact integral_conj_halfLinkReflAt_mul_mul_exp_re_trace_nonneg (ν := ν) k ρ hρ hβ
    (F := fun V ↦ F (halfLinkStar V)) (hFm.comp measurable_halfLinkStar)
    (fun V V' hV ↦ hdep fun x hx ↦ funext fun s ↦ by
      rcases s with μ | μ
      · exact hV (.inl ⟨x, μ⟩) hx
      · refine hV (.inr ⟨x - Pi.single μ 1, μ⟩) ?_
        change ((x - Pi.single μ 1 + Pi.single μ 1 : Fin d → ZMod (2 * N)) k).val < N
        rwa [sub_add_cancel])
    (C := C) fun V ↦ hC _

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {ν : Measure G}
  [IsFiniteMeasure ν]

/-- **The chessboard estimate for the Wilson weight, complex observables, in half-link
variables, on cells**: on `(ℤ/2Nℓ)^d`, `d ≥ 1`, for bounded measurable complex functions `f_c`
of the half-link stars of the cell `c`,
`‖∫ (∏_c f_c) w‖^{(2N)^d} ≤ ∏_{c'} ∫ (∏_c f_{c'}^{[c]}) w`, the copies `f_{c'}^{[c]}` carried to the
cell `c` by the block reflections and conjugated at the cells of odd parity. -/
theorem norm_integral_prod_blockView_halfLinkStar_mul_exp_pow_le_complex {ℓ : ℕ} [NeZero ℓ]
    (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β)
    {f : (Fin (d + 1) → ZMod (2 * N)) → ((Fin (d + 1) → Fin ℓ) → Fin (d + 1) ⊕ Fin (d + 1) → G)
      → ℂ} (hf : ∀ c, Measurable (f c)) {C : ℝ} (hC : ∀ c s, ‖f c s‖ ≤ C) :
    ‖∫ V, (∏ c, f c (GibbsMeasure.blockView (halfLinkStar V) c)) *
      (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
        ∂Measure.pi fun _ ↦ ν‖ ^ ((2 * N) ^ (d + 1)) ≤
      ∏ c', (∫ V, (∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt) (f c') c
          (GibbsMeasure.blockView (halfLinkStar V) c)) *
        (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
          ∂Measure.pi fun _ ↦ ν).re := by
  have h := GibbsMeasure.norm_integral_prod_blockView_pow_le_complex
    (μ := wilsonStarMeasure (d + 1) (N * ℓ) ν ρ β) (τ := starReflAt)
    (fun k s ↦ starReflAt_starReflAt k s) (measurePreserving_shift_wilsonStarMeasure ρ hρ β)
    (measurePreserving_genReflectionAt_wilsonStarMeasure ρ hρ β)
    (isReflectionPositiveOn_wilsonStarMeasure ρ hρ hβ) hf hC
  rwa [integral_wilsonStarMeasure_complex ρ hρ β
      (g := fun ω ↦ ∏ c, f c (GibbsMeasure.blockView ω c))
      (Finset.measurable_prod _ fun c _ ↦ (hf c).comp
        ((measurable_pi_apply c).comp GibbsMeasure.measurable_blockView)),
    Finset.prod_congr rfl fun c' _ ↦ congrArg Complex.re (integral_wilsonStarMeasure_complex ρ hρ β
      (g := fun ω ↦ ∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt) (f c') c
        (GibbsMeasure.blockView ω c))
      (Finset.measurable_prod _ fun c _ ↦ (GibbsMeasure.measurable_chessCopy _ (hf c') c).comp
        ((measurable_pi_apply c).comp GibbsMeasure.measurable_blockView)))] at h

/-- The chessboard values of the Wilson weight are nonnegative reals. -/
theorem integral_prod_chessCopy_blockView_halfLinkStar_mul_exp_nonneg {ℓ : ℕ} [NeZero ℓ]
    (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β)
    {f : ((Fin (d + 1) → Fin ℓ) → Fin (d + 1) ⊕ Fin (d + 1) → G) → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ s, ‖f s‖ ≤ C) :
    0 ≤ ∫ V, (∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt) f c
          (GibbsMeasure.blockView (halfLinkStar V) c)) *
        (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
          ∂Measure.pi fun _ ↦ ν := by
  have h := GibbsMeasure.integral_prod_chessCopy_blockView_nonneg
    (μ := wilsonStarMeasure (d + 1) (N * ℓ) ν ρ β) (τ := starReflAt)
    (fun k s ↦ starReflAt_starReflAt k s) (isReflectionPositiveOn_wilsonStarMeasure ρ hρ hβ) hf hC
  rwa [integral_wilsonStarMeasure_complex ρ hρ β
    (g := fun ω ↦ ∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt) f c
      (GibbsMeasure.blockView ω c))
    (Finset.measurable_prod _ fun c _ ↦ (GibbsMeasure.measurable_chessCopy _ hf c).comp
      ((measurable_pi_apply c).comp GibbsMeasure.measurable_blockView))] at h

/-- **The chessboard estimate for the Wilson weight, for complex observables of the links of the
cells**: on `(ℤ/2Nℓ)^d`, `d ≥ 1`, with independent half-links of a finite law `ν`,
`U l = (V (.inl l))⁻¹ * V (.inr l)` and `w = exp (β ∑ₚ re tr ρ (U_p))`, `β ≥ 0`, `ρ` unitary over
`ℂ`, for bounded measurable complex functions `F_c` of the links of the cell `c`,
`‖∫ (∏_c F_c(U)) w‖^{(2N)^d} ≤ ∏_{c'} ∫ (∏_c F_{c'}^{[c]}) w`: the copy of `F_{c'}` at `c` reads
the half-link stars of `c`, carried by the block reflections, as stars of `c'`, and is
conjugated when `c` has odd parity. -/
theorem norm_integral_prod_mul_exp_pow_le_of_cellLinks_complex {ℓ : ℕ} [NeZero ℓ]
    (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β)
    {F : (Fin (d + 1) → ZMod (2 * N)) →
      (LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) → ℂ}
    (hF : ∀ c, Measurable (F c)) (hFc : ∀ c, DependsOn (F c) (cellLinks ℓ c)) {C : ℝ}
    (hC : ∀ c U, ‖F c U‖ ≤ C) :
    ‖∫ V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
        LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G,
      (∏ c, F c fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) *
      (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
        ∂Measure.pi fun _ ↦ ν‖ ^ ((2 * N) ^ (d + 1)) ≤
      ∏ c', (∫ V, (∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt)
          (fun e ↦ F c' (cellGlue c' e)) c (GibbsMeasure.blockView (halfLinkStar V) c)) *
        (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
          ∂Measure.pi fun _ ↦ ν).re := by
  have h := norm_integral_prod_blockView_halfLinkStar_mul_exp_pow_le_complex (ν := ν) (ℓ := ℓ)
    ρ hρ hβ (f := fun c e ↦ F c (cellGlue c e)) (fun c ↦ (hF c).comp (measurable_cellGlue c))
    fun c e ↦ hC c _
  have hprod (V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
      LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) :
      ∏ c, F c (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) =
        ∏ c, F c (cellGlue c (GibbsMeasure.blockView (halfLinkStar V) c)) :=
    Finset.prod_congr rfl fun c _ ↦ hFc c fun l hl ↦ inv_mul_eq_cellGlue_blockView c V hl
  simpa only [hprod] using h

/-- **[Y] Proposition 6.2(i): the chessboard estimate for one complex cell observable.** For a
bounded measurable complex function `F` of the links of one cell `c₀` of `(ℤ/2Nℓ)^d`, `d ≥ 1`,
`‖∫ F(U) w‖^{|𝒞|} ≤ ∫ (∏_c F^{[c]}) w · Z^{|𝒞| - 1}`, `Z = ∫ w`, `|𝒞| = (2N)^d`: with the Wilson
expectation `⟨·⟩ = Z⁻¹ ∫ · w`, `‖⟨F⟩‖ ≤ ⟨∏_c F^{[c]}⟩^{1/|𝒞|}`, the chessboard value being real
and nonnegative (`integral_prod_chessCopy_blockView_halfLinkStar_mul_exp_nonneg`). The copy
`F^{[c]}` reads the half-link stars of `c`, carried by the block reflections `τ^c` from the origin
cell and conjugated at odd parity, as stars of `c₀` (`GibbsMeasure.chessCopy`). -/
theorem norm_integral_mul_exp_pow_le_of_cellLinks_complex {ℓ : ℕ} [NeZero ℓ]
    (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) (c₀ : Fin (d + 1) → ZMod (2 * N))
    {F : (LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) → ℂ}
    (hF : Measurable F) (hFc : DependsOn F (cellLinks ℓ c₀)) {C : ℝ} (hC : ∀ U, ‖F U‖ ≤ C) :
    ‖∫ V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
        LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G,
      F (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) *
      (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
        ∂Measure.pi fun _ ↦ ν‖ ^ ((2 * N) ^ (d + 1)) ≤
      (∫ V, (∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt)
          (fun e ↦ F (cellGlue c₀ e)) c (GibbsMeasure.blockView (halfLinkStar V) c)) *
        (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
          ∂Measure.pi fun _ ↦ ν).re *
      (∫ V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
          LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G,
        Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) ∂Measure.pi fun _ ↦ ν) ^
        ((2 * N) ^ (d + 1) - 1) := by
  classical
  set Fc : (Fin (d + 1) → ZMod (2 * N)) →
      (LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) → ℂ :=
    fun c ↦ if c = c₀ then F else fun _ ↦ 1 with hFc_def
  have hFcm : ∀ c, Measurable (Fc c) := fun c ↦ by
    by_cases h : c = c₀
    · simpa [hFc_def, h] using hF
    · simp only [hFc_def, h, ite_false]; exact measurable_const
  have hFcd : ∀ c, DependsOn (Fc c) (cellLinks ℓ c) := fun c ↦ by
    by_cases h : c = c₀
    · subst h; simpa [hFc_def] using hFc
    · simp only [hFc_def, h, ite_false]; exact fun _ _ _ ↦ rfl
  have hFcC : ∀ c U, ‖Fc c U‖ ≤ max C 1 := fun c U ↦ by
    by_cases h : c = c₀
    · simp only [hFc_def, h, ite_true]; exact (hC U).trans (le_max_left _ _)
    · simp only [hFc_def, h, ite_false, norm_one]; exact le_max_right _ _
  have h := norm_integral_prod_mul_exp_pow_le_of_cellLinks_complex (ν := ν) (ℓ := ℓ) ρ hρ hβ
    hFcm hFcd hFcC
  have hL : ∀ U, ∏ c, Fc c U = F U := fun U ↦ by
    rw [Finset.prod_eq_single c₀ (fun c _ hc ↦ by simp [hFc_def, hc]) (by simp)]
    simp [hFc_def]
  simp only [hL] at h
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ c₀)]
  have hone : ∀ c' ∈ Finset.univ \ {c₀}, (∫ V, (∏ c, GibbsMeasure.chessCopy
      (GibbsMeasure.blockReflAt ℓ starReflAt) (fun e ↦ Fc c' (cellGlue c' e)) c
        (GibbsMeasure.blockView (halfLinkStar V) c)) *
      (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
        ∂Measure.pi fun _ ↦ ν).re =
      ∫ V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
          LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G,
        Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) ∂Measure.pi fun _ ↦ ν := by
    intro c' hc'
    have hne : c' ≠ c₀ := by simpa using hc'
    have h1 : ∀ (c : Fin (d + 1) → ZMod (2 * N)) (e : (Fin (d + 1) → Fin ℓ) →
        Fin (d + 1) ⊕ Fin (d + 1) → G),
        GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt)
          (fun e ↦ Fc c' (cellGlue c' e)) c e = 1 := fun c e ↦ by
      simp [GibbsMeasure.chessCopy, hFc_def, hne]
    simp only [h1, Finset.prod_const_one, one_mul, integral_complex_ofReal, Complex.ofReal_re]
  have hc₀ : Fc c₀ = F := by simp [hFc_def]
  have hcard : (Finset.univ \ {c₀} : Finset (Fin (d + 1) → ZMod (2 * N))).card =
      (2 * N) ^ (d + 1) - 1 := by
    rw [Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Fintype.card_pi,
      Finset.card_singleton]
    simp [ZMod.card]
  rw [Finset.prod_congr rfl hone, Finset.prod_const, hcard, hc₀]

/-- The Wilson weight of the half-links is integrable for a finite law `ν`. -/
theorem integrable_exp_re_trace_halfLink {ℓ : ℕ} [NeZero ℓ] (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) (β : ℝ) :
    Integrable (fun V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
        LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G ↦
      Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ)))) (Measure.pi fun _ ↦ ν) := by
  refine Integrable.of_bound (measurable_exp_re_trace_halfLink ρ hρ β).aestronglyMeasurable
    (Real.exp (|β| * ∑ _p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
      (Fintype.card n : ℝ))) (Filter.Eventually.of_forall fun V ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ ↦ UnitaryGroup.abs_re_trace_le_card _)) (abs_nonneg β)

/-- **The chessboard estimate for complex cell observables, normalised** ([Y] Lemma 3.9 with
Lemma 3.12 (i)): for a probability law `ν`, with `Z = ∫ (∏_c F_c(U)) w`, `Z₀ = ∫ w > 0` and the
chessboard values `P_{c'} = Re ∫ (∏_c F_{c'}^{[c]}) w / Z₀ ≥ 0`,
`‖Z‖ / Z₀ ≤ ∏_{c'} P_{c'}^{1/|𝒞|}`, `|𝒞| = (2N)^d`. A cell with `F_{c'} = 1` contributes
`P_{c'} = 1`. This is the hypothesis `hch` of `norm_iteratedFDeriv_log_le_of_chessboard`. -/
theorem norm_div_le_prod_rpow_of_cellLinks_complex [IsProbabilityMeasure ν] {ℓ : ℕ} [NeZero ℓ]
    (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β)
    {F : (Fin (d + 1) → ZMod (2 * N)) →
      (LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) → ℂ}
    (hF : ∀ c, Measurable (F c)) (hFc : ∀ c, DependsOn (F c) (cellLinks ℓ c)) {C : ℝ}
    (hC : ∀ c U, ‖F c U‖ ≤ C) :
    ‖∫ V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
        LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G,
      (∏ c, F c fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) *
      (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
        ∂Measure.pi fun _ ↦ ν‖ /
      (∫ V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
          LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G,
        Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) ∂Measure.pi fun _ ↦ ν) ≤
      ∏ c', ((∫ V, (∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt)
          (fun e ↦ F c' (cellGlue c' e)) c (GibbsMeasure.blockView (halfLinkStar V) c)) *
        (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
            (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
          ∂Measure.pi fun _ ↦ ν).re /
        (∫ V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
            LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G,
          Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
            RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
              (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) ∂Measure.pi fun _ ↦ ν)) ^
        (1 / ((2 * N) ^ (d + 1) : ℕ) : ℝ) := by
  set Z₀ := ∫ V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
      LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G,
    Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) ∂Measure.pi fun _ ↦ ν with hZ₀
  have hZ₀pos : 0 < Z₀ := integral_exp_pos (integrable_exp_re_trace_halfLink ρ hρ β)
  set M : ℕ := (2 * N) ^ (d + 1) with hM
  have hMpos : 0 < M := pow_pos (by have := NeZero.ne N; omega) _
  have h := norm_integral_prod_mul_exp_pow_le_of_cellLinks_complex (ν := ν) (ℓ := ℓ) ρ hρ hβ hF
    hFc hC
  set x := ‖∫ V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
        LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G,
      (∏ c, F c fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) *
      (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
        ∂Measure.pi fun _ ↦ ν‖ with hx
  set y : (Fin (d + 1) → ZMod (2 * N)) → ℝ := fun c' ↦ (∫ V, (∏ c, GibbsMeasure.chessCopy
      (GibbsMeasure.blockReflAt ℓ starReflAt) (fun e ↦ F c' (cellGlue c' e)) c
        (GibbsMeasure.blockView (halfLinkStar V) c)) *
      (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n ℂ))) : ℂ)
        ∂Measure.pi fun _ ↦ ν).re with hy
  have hy0 : ∀ c', 0 ≤ y c' / Z₀ := fun c' ↦ div_nonneg
    (Complex.nonneg_iff.1 (integral_prod_chessCopy_blockView_halfLinkStar_mul_exp_nonneg
      (ν := ν) ρ hρ hβ ((hF c').comp (measurable_cellGlue c')) fun e ↦ hC c' _)).1 hZ₀pos.le
  have hx0 : 0 ≤ x / Z₀ := div_nonneg (norm_nonneg _) hZ₀pos.le
  have hcard : (Finset.univ : Finset (Fin (d + 1) → ZMod (2 * N))).card = M := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
      Fintype.card_fin]
  have hpow : (x / Z₀) ^ M ≤ ∏ c', y c' / Z₀ := by
    rw [div_pow, Finset.prod_div_distrib, Finset.prod_const, hcard]
    exact div_le_div_of_nonneg_right h (pow_nonneg hZ₀pos.le _)
  rw [Real.finsetProd_rpow _ _ fun c' _ ↦ hy0 c']
  calc x / Z₀ = ((x / Z₀) ^ M) ^ (1 / (M : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast hx0 hMpos.ne']
    _ ≤ (∏ c', y c' / Z₀) ^ (1 / (M : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg hx0 _) hpow (by positivity)

end Complex

end LatticeGauge
