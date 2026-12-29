/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalPolynomialApriori
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The exponential moments of the tilted diagonal functionals

QED3.tex 31a47c5:3383–3401 (eq:diag-tilted-domination): "Repeat eq:diag-amplified-power with
`G = e^{⟨β,F⟩}` supported in `B`. It is an admissible local integrand … Its diagonal copies have
disjoint supports. … The fold of one exponential has `N''_i` disjoint copies of `β`, and hence
squared norm `N''_i ‖β‖²`. Gaussian domination on `T_i` bounds its chessboard root by
`e^{‖β‖²/2} Z_{T_i}[1]^{1/N''_i}`. … The same denominator and pressure bounds therefore yield
`μ_i^t(e^{⟨β,F⟩}) ≤ e^{‖β‖²/2} γ_{t,i}(k)`."

* `AbelianGauge.coordWordObs_algebraMap_ofReal`, `AbelianGauge.coordWordObs_exp_pairing`: **the
  images of a real bosonic integrand are its pullbacks**; a word `W` of the coordinate group
  carries `e^{⟨β, dÂ⟩}` to `e^{⟨β, W^* dÂ⟩}` (the Grassmann reflections conjugate a real scalar to
  itself).
* `AbelianGauge.integrable_and_integral_photonFermionWeight_mul_exp_pairing_le`: a Gaussian
  dominated field-strength law of `chamberLaw` gives `∫ W e^{⟨B, F⟩} ≤ e^{C ‖B‖²} ∫ W` against
  the photon–fermion weight `W`.
* `AbelianGauge.coordinateBound_exp_pairing`: **the coordinate bound `e^{‖β‖²/2}` of the
  exponential moment `e^{⟨β, F⟩}` of a box** (eq:diag-coordinate-bound at `G = e^{⟨β,F⟩}`, the
  "second chessboard estimate" input of :3388–3395). The `k` images of a placement are
  `e^{⟨β_a, F⟩}` with the transported `β_a`, read on plaquettes of the disjoint image boxes, so
  their product is `e^{⟨B, F⟩}` on `C(L)` with `‖B‖² = k ‖β‖²`
  (`CubicalCochain.EmbedsDisjointly.eq_of_cell_map_eq`); the functional of a scalar does not see
  the presentation, the antiperiodic background `cubicBackground L 1` has a covering presentation
  with the characters `-1` (`cubicBackground_linkEquiv_trivialization`), the weight is nonnegative
  and `|φ_β| = 1`, and Gaussian domination on `C(L)` ([LP] Proposition `thm:slab-gaussian`,
  `isGaussianDominated_map_fieldStrength_chamberLaw_cubicBackground`) gives
  `|Z[φ_β e^{⟨B, F⟩}]| ≤ e^{‖B‖²/2} Z[1] = (e^{‖β‖²/2})^k Z[1]`.
* `AbelianGauge.diag_tilted_domination_norm`: the modulus form
  `|μ_i^t(e^{⟨β,F⟩})| ≤ e^{‖β‖²/2} γ_{t,i}(k)` (`diag_amplification` at the coordinate bound of
  `coordinateBound_exp_pairing`, with the admissibility `exp_pairing_mem_boxObsEven`).
* `AbelianGauge.tiltedValue_exp_pairing_eq_integral_tilted`: the tilted exponential moment is the
  real integral of `e^{⟨β, F⟩}` against the tilted curvature law `(𝒫 ∘ F⁻¹).tilted (tV)`.
* `AbelianGauge.diag_tilted_domination`: **[QED3, eq:diag-tilted-domination]**, in the order of
  `ℂ` (so the moment is real): with the standing data and widths of thm:diag-amplification at the
  radius `R` of a box `B`, for all large `i`, every real `β` supported in the plaquettes of `B`
  and `t ≥ 0`, `μ_i^t(e^{⟨β,F⟩}) ≤ e^{‖β‖²/2} γ_{t,i}(k)`. The source removes the tilt from the
  numerator by its pointwise bound and folds the exponentials directly; here the exponential is
  one more integrand of thm:diag-amplification, whose proof contains that fold, so the printed
  constant `e^{‖β‖²/2} γ_{t,i}(k)` is obtained with the same `k`.
* `AbelianGauge.integrable_exp_pairing_tilted`, `AbelianGauge.integrable_exp_mul_apply_tilted`,
  `AbelianGauge.diag_tilted_tail`: **the uniform coordinate tail** (:3402–3404)
  `ν_i^t(|F_σ| ≥ R') ≤ 2 e^{-sR' + s²/2} γ_{t,i}(k)` of the tilted curvature law, at a box of any
  radius containing `σ` (the source's `k(h, 1)` is radius `1`), by the Chernoff bound at `±F_σ`.
* `AbelianGauge.diag_limit_domination`: **[QED3, eq:diag-limit-domination]** (:3405–3414): every
  weak limit `ν`, along a filter finer than `atTop`, of laws on the plaquette fields of `ℤ³` that
  are eventually the periodic extensions of `ν_i^t` has
  `∫ e^{⟨β,F⟩} dν ≤ e^{‖β‖²/2 + 2t|O|₁k³}` (lower semicontinuity,
  `RandomField.lintegral_le_of_tendsto`, and `Δ_i → 0`).
* `AbelianGauge.isProbabilityMeasure_tilted_map_fieldStrength`,
  `AbelianGauge.ae_coboundary_tilted_map_fieldStrength`: `ν_i^t` is a probability measure carried
  by the closed fields.
* `RandomField.isTightMeasureSet_range_of_eventually_measure_lt_abs_le`,
  `RandomField.exists_tendsto_subseq_of_isTightMeasureSet`: an eventual common coordinate tail
  makes a sequence of laws on `S → ℝ` tight (the initial laws are tight individually), and a tight
  sequence has a weakly convergent subsequence (Prokhorov).
* `AbelianGauge.diag_tilted_tight`: **[QED3, tightness on `Ω`]** (:3402–3408): the laws of
  `diag_limit_domination` form a tight set and are eventually carried by
  `Ω = {F : dF = 0}`; `AbelianGauge.diag_tilted_weakLimit`: they have a weakly convergent
  subsequence, and every weak limit is carried by `Ω`; `AbelianGauge.exists_diag_tilted_laws`:
  these laws exist at every datum (presentations and finite types built).

## References

* [QED3] `QED3/QED3.tex` (31a47c5), §subsec:diag-amplification, eq:diag-tilted-domination.
* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions*, Proposition
  `thm:slab-gaussian`.
* [LP1] *Reflection positivity for chamber QED on the infinite lattice*, eq:slab-tilted-law.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField
open scoped ComplexOrder Pointwise ENNReal Topology

namespace AbelianGauge

/-! ### Two finite sums -/

section Sums

variable {α β : Type*} [Fintype β] [DecidableEq β]

/-- **Pairing a pushed-forward family**:
`∑_y (∑_{x ∈ S, f x = y} c x) F y = ∑_{x ∈ S} c x F (f x)`. -/
theorem sum_sum_ite_eq_mul (S : Finset α) (f : α → β) (c : α → ℝ) (F : β → ℝ) :
    ∑ y, (∑ x ∈ S, if f x = y then c x else 0) * F y = ∑ x ∈ S, c x * F (f x) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by simp

/-- **The squared norm of an injectively pushed-forward family**: if `f` is injective on `S`,
`∑_y (∑_{x ∈ S, f x = y} c x)² = ∑_{x ∈ S} (c x)²`. -/
theorem sum_sq_sum_ite_eq_of_injOn {S : Finset α} {f : α → β} (hf : Set.InjOn f S)
    (c : α → ℝ) : ∑ y, (∑ x ∈ S, if f x = y then c x else 0) ^ 2 = ∑ x ∈ S, c x ^ 2 := by
  have h : ∀ y, (∑ x ∈ S, if f x = y then c x else 0) ^ 2 =
      ∑ x ∈ S, if f x = y then c x ^ 2 else 0 := fun y ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hle : (S.filter fun x ↦ f x = y).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦
      hf (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1
        ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
    · rw [Finset.card_eq_zero.1 h0]
      simp
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
      rw [ha]
      simp
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by simp

end Sums

/-! ### The images of a real bosonic integrand -/

section Image

variable {n : ℕ} {s : Type*} [Fintype s]

/-- **The images of a real bosonic integrand are its pullbacks**: a word `W` of the coordinate
group carries `Â ↦ g(Â) · 1`, `g` real, to `Â ↦ g(W^* Â) · 1`,
`W^* = fieldPull (coordWordAff W) 1` (a translation moves the reading, `fieldPull_translation_one`;
a Grassmann reflection conjugates the real scalar to itself; `fieldPull_mul`). -/
theorem coordWordObs_algebraMap_ofReal (γ : Fin (n + 1) → Matrix s s ℂ)
    (W : List ((Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ)))
    (g : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) → ℝ) :
    coordWordObs γ W (fun Â ↦ algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) (g Â : ℂ)) =
      fun Â ↦ algebraMap ℂ _ (g (fieldPull (coordWordAff W) 1 Â) : ℂ) := by
  induction W with
  | nil => simp
  | cons m W ih =>
    rw [coordWordObs_cons, ih, coordWordAff_cons]
    funext Â
    rw [fieldPull_mul]
    rcases m with v | m
    · change coverShift v (algebraMap ℂ _ (g (fieldPull (coordWordAff W) 1
        (fun b ↦ Â ⟨b.site + v, b.dirs⟩)) : ℂ)) = _
      rw [AlgHom.commutes, show coordMoveAff (n := n) (.inl v) = translation v from rfl,
        fieldPull_translation_one]
    · change coverReflect (coordMoveAff (.inr m)) (γ m.1) (algebraMap ℂ _ (g (fieldPull
        (coordWordAff W) 1 (fieldPull (coordMoveAff (.inr m)) 1 Â)) : ℂ)) = _
      rw [coverReflect_algebraMap]
      exact congrArg _ (Complex.conj_ofReal _)

/-- **The images of an exponential moment** (QED3.tex 31a47c5:3388–3389, "its diagonal copies"): a
word `W` carries `e^{⟨β, dÂ⟩} · 1`, `β` on a finite set `P` of plaquettes, to
`e^{⟨β, W^* dÂ⟩} · 1` (`coordWordObs_algebraMap_ofReal`, `coboundary_fieldPull`). -/
theorem coordWordObs_exp_pairing (γ : Fin (n + 1) → Matrix s s ℂ)
    (W : List ((Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ)))
    (P : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)))
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ) :
    coordWordObs γ W (fun Â ↦ algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))
      (Real.exp (∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ) : ℂ)) =
      fun Â ↦ algebraMap ℂ _ (Real.exp (∑ σ ∈ P, β σ * fieldPull (coordWordAff W) (1 + 1)
        (coboundary (fun i ↦ Pi.single i 1) 1 Â) σ) : ℂ) := by
  rw [coordWordObs_algebraMap_ofReal γ W
    (fun Â ↦ Real.exp (∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ))]
  funext Â
  rw [coboundary_fieldPull]

end Image

/-! ### Gaussian domination against the photon–fermion weight -/

section Domination

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **Gaussian domination against the photon–fermion weight**: if the field-strength law of
`chamberLaw` is Gaussian dominated with constant `C`, then for every finitely supported real `B`,
`c ↦ W(c) e^{⟨B, F(c)⟩}` is integrable and `∫ W e^{⟨B, F⟩} ≤ e^{C ‖B‖²} ∫ W`, `W` the
photon–fermion weight (`chamberLaw` is `W / ∫ W` times the volume, `0 < ∫ W`). -/
theorem integrable_and_integral_photonFermionWeight_mul_exp_pairing_le (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {C : NNReal}
    (hGD : IsGaussianDominated C ((chamberLaw p σ w ρ M τ r).map
      (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)))
    (B : CubicalCell X (Fin (n + 1)) (1 + 1) →₀ ℝ) :
    Integrable (fun c ↦ photonFermionWeight p σ w ρ M τ c *
      Real.exp (pairing B (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c))) ∧
    ∫ c, photonFermionWeight p σ w ρ M τ c *
      Real.exp (pairing B (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c)) ≤
      Real.exp (C * normSq B) *
        ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, photonFermionWeight p σ w ρ M τ c := by
  set Z := ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
    photonFermionWeight p σ w ρ M τ c with hZdef
  have hZ : 0 < Z := integral_photonFermionWeight_pos p σ w ρ M τ hr hσσ hw hρ
  have hW := measurable_photonFermionWeight p σ w ρ M τ (r := r)
  have hm : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      Real.exp (pairing B (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c)) :=
    Real.measurable_exp.comp ((measurable_pairing B).comp measurable_fieldStrength)
  have hnn : ∀ c, 0 ≤ photonFermionWeight p σ w ρ M τ c *
      Real.exp (pairing B (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c)) := fun c ↦
    mul_nonneg (photonFermionWeight_nonneg p σ w ρ M τ c) (Real.exp_pos _).le
  have hlaw : ∫⁻ c, ENNReal.ofReal (photonFermionWeight p σ w ρ M τ c *
      Real.exp (pairing B (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c))) =
      ENNReal.ofReal Z * ∫⁻ F, ENNReal.ofReal (Real.exp (pairing B F)) ∂((chamberLaw p σ w ρ M τ
        r).map (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)) := by
    rw [lintegral_map (f := fun F ↦ ENNReal.ofReal (Real.exp (pairing B F)))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_pairing B)))
      measurable_fieldStrength, chamberLaw,
      lintegral_withDensity_eq_lintegral_mul _ (hW.div_const _).ennreal_ofReal
        (show Measurable fun c ↦ ENNReal.ofReal (Real.exp (pairing B
          (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c))) from
            ENNReal.measurable_ofReal.comp hm), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun c ↦ ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (photonFermionWeight_nonneg p σ w ρ M τ c) hZ.le),
      ← ENNReal.ofReal_mul hZ.le]
    congr 1
    field_simp
  have hle : ∫⁻ c, ENNReal.ofReal (photonFermionWeight p σ w ρ M τ c *
      Real.exp (pairing B (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c))) ≤
      ENNReal.ofReal (Real.exp (C * normSq B) * Z) := by
    rw [hlaw, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (ENNReal.ofReal (Real.exp _))]
    gcongr
    exact hGD B
  have hint : Integrable (fun c ↦ photonFermionWeight p σ w ρ M τ c *
      Real.exp (pairing B (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c))) :=
    ⟨(hW.mul hm).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).2
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.exp_pos _).le hZ.le) hle

end Domination

/-! ### The coordinate bound of an exponential moment -/

section Bound

/-- **The coordinate bound of an exponential moment** (QED3.tex 31a47c5:3388–3395,
eq:diag-coordinate-bound at `G = e^{⟨β,F⟩}`: "The fold of one exponential has `N''_i` disjoint
copies of `β`, and hence squared norm `N''_i ‖β‖²`. Gaussian domination on `T_i` bounds its
chessboard root by `e^{‖β‖²/2} Z_{T_i}[1]^{1/N''_i}`"): for `r > 0`, `w > 0`, `|ρ| < 1`, every
mass `M` and real `β` on a finite set `P` of plaquettes of the box `B = cube y R`,
`Â ↦ e^{⟨β, dÂ⟩} · 1` satisfies the coordinate bound `e^{‖β‖²/2}`, `‖β‖² = ∑_{σ ∈ P} β_σ²`, in
`B`. The images of a placement are `e^{⟨β, g_a^* dÂ⟩}` (`coordWordObs_exp_pairing`), read on the
torus plaquettes of `g_a B`; these are distinct for distinct `(a, σ)`
(`CubicalCochain.EmbedsDisjointly.eq_of_cell_map_eq`), so the product is `e^{⟨B, F⟩}` with
`‖B‖² = k ‖β‖²`. The functional of the scalar `φ_β e^{⟨B, F⟩}` is the same in the antiperiodic
background `cubicBackground L 1` (`chamberFunctional_smul_one_eq_of_presentations`,
`cubicBackground_linkEquiv_trivialization`), where the weight is nonnegative, `|φ_β| = 1` and
Gaussian domination (`isGaussianDominated_map_fieldStrength_chamberLaw_cubicBackground`) bounds it
by `e^{‖B‖²/2} Z[1]`. -/
theorem coordinateBound_exp_pairing {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {y : Fin 3 → ℝ} {R : ℝ}
    (P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))) (hP : ∀ σ ∈ P, cellSet σ ⊆ cube y R)
    (β : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ) :
    CoordinateBound r w ρ M (fun Â ↦ algebraMap ℂ _
      (Real.exp (∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ) : ℂ)) y R
      (Real.exp ((∑ σ ∈ P, β σ ^ 2) / 2)) := by
  classical
  refine ⟨(Real.exp_pos _).le, fun L _ _ hL τ b hτ hb k W hp β' ↦ ?_⟩
  -- the torus plaquettes of the images and their coefficients
  set e : Fin k × CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) →
      CubicalCell (∀ i, ZMod (L i)) (Fin 3) (1 + 1) := fun x ↦
    ⟨cubicProjHom L (AffineSignedPerm.cellEquiv (coordWordAff (W x.1)) (1 + 1) x.2).site,
      (AffineSignedPerm.cellEquiv (coordWordAff (W x.1)) (1 + 1) x.2).dirs⟩ with he
  set o : Fin k × CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ := fun x ↦
    β x.2 * orientation (AffineSignedPerm.dirs (coordWordAff (W x.1)))
      (AffineSignedPerm.signs (coordWordAff (W x.1))) (x.2.dirs : Finset (Fin 3)) with ho
  set B : CubicalCell (∀ i, ZMod (L i)) (Fin 3) (1 + 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm
    fun τ' ↦ ∑ x ∈ Finset.univ ×ˢ P, if e x = τ' then o x else 0 with hB
  -- the images are read on distinct torus plaquettes
  have hinj : Set.InjOn e ((Finset.univ ×ˢ P :
      Finset (Fin k × CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))) : Set _) := by
    rintro ⟨a, σ⟩ hx ⟨a', σ'⟩ hx' hee
    have hσ : σ ∈ P := (Finset.mem_product.1 hx).2
    have hσ' : σ' ∈ P := (Finset.mem_product.1 hx').2
    have hc : ∀ a σ, σ ∈ P → cellSet (AffineSignedPerm.cellEquiv (coordWordAff (W a)) (1 + 1) σ) ⊆
        coordWordAff (W a) • cube y R := fun a σ hσ ↦
      (cellSet_cellEquiv_subset_smul _ σ).trans (Set.smul_set_mono (hP σ hσ))
    obtain ⟨rfl, h⟩ := hp.embedsDisjointly.eq_of_cell_map_eq (hc a σ hσ) (hc a' σ' hσ') hee
    exact Prod.ext rfl ((AffineSignedPerm.cellEquiv _ _).injective h)
  have hnorm : normSq B = k * ∑ σ ∈ P, β σ ^ 2 := by
    rw [normSq, Finsupp.sum_fintype _ _ (fun _ ↦ by norm_num), hB]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [sum_sq_sum_ite_eq_of_injOn hinj, Finset.sum_product]
    have h1 : ∀ a σ, o (a, σ) ^ 2 = β σ ^ 2 := fun a σ ↦ by
      rw [ho, mul_pow, sq (orientation _ _ _), orientation_mul_orientation, mul_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpair : ∀ F : CubicalCell (∀ i, ZMod (L i)) (Fin 3) (1 + 1) → ℝ,
      pairing B F = ∑ a, ∑ σ ∈ P, o (a, σ) * F (e (a, σ)) := fun F ↦ by
    rw [pairing, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), hB]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [sum_sum_ite_eq_mul, Finset.sum_product]
  -- the product of the images is `e^{⟨B, F⟩}`
  have hpt : ∀ c : Configuration (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1,
      (List.ofFn fun a ↦ coverTwist (cubicProjHom L) b (liftRead (cubicProjHom L)
        (coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (W a) (fun Â ↦
          algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))
            (Real.exp (∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ) : ℂ))) c)).prod =
        ((Real.exp (pairing B (fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c)) :
          ℝ) : ℂ) • 1 := by
    intro c
    have hε : IsLiftOn (cubicProjHom L) c Set.univ Set.univ
        (Classical.epsilon (IsLiftOn (cubicProjHom L) c Set.univ Set.univ)) :=
      Classical.epsilon_spec (exists_isLiftOn_univ (fun x i ↦ map_add _ _ _) c)
    simp only [coordWordObs_exp_pairing, liftRead, AlgHom.commutes]
    rw [list_prod_ofFn_algebraMap, Algebra.algebraMap_eq_smul_one]
    congr 1
    rw [← Complex.ofReal_prod, ← Real.exp_sum, hpair]
    congr 2
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [fieldPull_apply, hε.2 _ (Set.mem_univ _), ho, he]
    ring
  -- the presentation of the antiperiodic background
  have hτ₀ : ∀ v μ, cubicBackground L 1 (linkEquiv (cubicProjHom L v, μ)) =
      (coordTorusTrivialization L 0 v)⁻¹ * coordTorusTrivialization L 0 (v + Pi.single μ 1) :=
    cubicBackground_linkEquiv_trivialization
  have hper : ∀ v g, cubicProjHom L g = 0 →
      (b (v + g))⁻¹ * coordTorusTrivialization L 0 (v + g) =
        (b v)⁻¹ * coordTorusTrivialization L 0 v := fun v g hg ↦
    inv_mul_add_cubicProjHom hb (coordTorusTrivialization_add_smul_single 0) v g hg
  have hZ : ∀ f : Configuration (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 → ℂ,
      chamberFunctional (cubicProjHom L) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun c ↦ f c • 1) = ∫ c : Configuration (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1,
          (photonFermionWeight (cubicProjHom L) pauli w ρ M (cubicBackground L 1) c : ℂ) * f c :=
      fun f ↦ by
    rw [chamberFunctional_smul_one_eq_of_presentations (cubicProjHom_surjective L) _ w ρ M hτ hτ₀
      hper f, ← chamberFunctional_algebraMap_fromBlocks _ w ρ M _ r isHermitian_pauli f]
    simp only [Algebra.algebraMap_eq_smul_one]
  have h1 : chamberFunctional (cubicProjHom L) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      τ r 1 = ((∫ c : Configuration (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom L) pauli w ρ M (cubicBackground L 1) c : ℝ) : ℂ) := by
    have h := hZ fun _ ↦ 1
    simp only [one_smul, mul_one] at h
    rw [← integral_complex_ofReal]
    exact h
  -- Gaussian domination on `C(L)`
  have hGD := isGaussianDominated_map_fieldStrength_chamberLaw_cubicBackground (m := L)
    isHermitian_pauli pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne') (hw 0).le (hw _).le hρ M hr
    (l := [0, 1, 2]) (by decide) (by decide) (fun μ _ ↦ by have := hL μ; omega)
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro h
    have := abs_lt.1 hρ
    nlinarith
  have hdom := integrable_and_integral_photonFermionWeight_mul_exp_pairing_le (cubicProjHom L)
    pauli w ρ M (cubicBackground L 1) hr pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne') hρ2 hGD B
  have hC : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [hC, hnorm] at hdom
  simp only [hpt, smul_smul]
  rw [hZ, h1, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  refine Complex.real_le_real.2 ?_
  calc ‖∫ c, (photonFermionWeight (cubicProjHom L) pauli w ρ M (cubicBackground L 1) c : ℂ) *
        (Complex.exp ((∑ σ, β' σ * fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c σ :
          ℝ) * Complex.I) * ((Real.exp (pairing B
            (fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c)) : ℝ) : ℂ))‖
      ≤ ∫ c, photonFermionWeight (cubicProjHom L) pauli w ρ M (cubicBackground L 1) c *
          Real.exp (pairing B (fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c)) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ norm_nonneg _) hdom.1 (ae_of_all _ fun c ↦ ?_))
        simp only
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (photonFermionWeight_nonneg _ _ _ _ _ _ c),
          Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp (1 / 2 * (k * ∑ σ ∈ P, β σ ^ 2)) *
          ∫ c : Configuration (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1,
            photonFermionWeight (cubicProjHom L) pauli w ρ M (cubicBackground L 1) c := hdom.2
    _ = Real.exp ((∑ σ ∈ P, β σ ^ 2) / 2) ^ k *
          ∫ c : Configuration (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1,
            photonFermionWeight (cubicProjHom L) pauli w ρ M (cubicBackground L 1) c := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring

end Bound

/-! ### The modulus form of the tilted domination -/

open Classical in
/-- **The modulus form of eq:diag-tilted-domination** (a lemma; the printed real form is
`diag_tilted_domination`). With the standing data of `diag_amplification` (`nᵢ`, `h`, the radius
`R` of the box `B`), for every choice `h''`, `k` of eq:diag-coarse-widths at `R` there is a
threshold, quantified before the offsets `A`, the tilt `O`, `r`, `w`, `ρ`, `M`, the location `z`
of `B`, `β`, `t` and the presentation, after which for every real `β` on a finite set `P` of
plaquettes of `B = z + [-R, R]³` and every `t ≥ 0`, `|μ_i^t(e^{⟨β, F⟩})| ≤ e^{‖β‖²/2} γ_{t,i}(k)`,
`‖β‖² = ∑_{σ ∈ P} β_σ²`, `F = dÂ` read at the lift of the torus configuration:
thm:diag-amplification (`diag_amplification`) at `G = e^{⟨β, F⟩}`, which is in `𝒢^{ev}(B)`
(`exp_pairing_mem_boxObsEven`, the admissibility clause QED3.tex 31a47c5:3385–3388) with the
coordinate bound `e^{‖β‖²/2}` (`coordinateBound_exp_pairing`: the disjoint copies of `β` and
Gaussian domination on the coordinate tori, :3388–3395). The instance arguments are those of
`diag_amplification`. -/
theorem diag_tilted_domination_norm {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ r : ℝ, 0 < r → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        (z : Fin 3 → ℝ) (P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
        (∀ σ ∈ P, cellSet σ ⊆ cube z R) →
        ∀ β : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ,
        ∀ t : ℝ, 0 ≤ t →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                    (fun Â ↦ algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))
                      (Real.exp (∑ σ ∈ P, β σ *
                        coboundary (fun i ↦ Pi.single i 1) 1 Â σ) : ℂ)) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1)‖ ≤
          Real.exp ((∑ σ ∈ P, β σ ^ 2) / 2) *
            Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
              (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
                (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
                  cubicPressure pauli w ρ M r ![n i, n i, n i])) := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k
  filter_upwards [(diag_amplification hn h8 h𝒟 hh heven h4 R).2.2 h'' k hdiv hL h16 hdvd h4''
    h2k] with i hi
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M _ _ _ _ z P hP β t
    ht τ bD hτ hbD
  exact hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M z _ _
    (exp_pairing_mem_boxObsEven P hP β) (coordinateBound_exp_pairing hr hw hρ M P hP β) t ht τ bD
    hτ hbD

/-! ### The tilted moments are integrals against the tilted curvature law -/

section Integral

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  [LinearOrder ((X × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] (p : (Fin 3 → ℤ) →+ X)
  (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin 3) 1 → Circle) {r : ℝ}

/-- **The tilted exponential moment is a real integral** ([LP1, eq:slab-tilted-law] at
`G = e^{⟨β,F⟩}`): for a real character expression `V`, any covering presentation `b` and real `β`
on a finite set `P` of plaquettes of `ℤ³`, `μ^t(e^{⟨β, F⟩}) = ∫ e^{⟨β, F ∘ π⟩} dν_t`,
`ν_t = (𝒫 ∘ F⁻¹).tilted (t V)` the tilted curvature law of the torus and `π` the projection of
the plaquettes (the reading at the lift, `IsLiftOn`; `tiltedValue_algebraMap_eq_integral_tilted`).
In particular it is a nonnegative real number. -/
theorem tiltedValue_exp_pairing_eq_integral_tilted (hr : 0 < r) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (b : (Fin 3 → ℤ) → Circle)
    (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin 3) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin 3) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cV F = V F) (t : ℝ)
    (P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)))
    (β : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ) :
    tiltedValue p (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r cV t
        (fun c ↦ coverTwist p b (liftRead p (fun Â ↦
          algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))
            (Real.exp (∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ) : ℂ)) c)) =
      ((∫ F, Real.exp (∑ σ ∈ P, β σ * F ⟨p σ.site, σ.dirs⟩) ∂(((chamberLaw p pauli w ρ M τ
        r).map (fieldStrength _ r 1)).tilted fun F ↦ t * V F) : ℝ) : ℂ) := by
  have hread : ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      coverTwist p b (liftRead p (fun Â ↦
        algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))
          (Real.exp (∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ) : ℂ)) c) =
        algebraMap ℂ _ ((fun F : CubicalCell X (Fin 3) 2 → ℝ ↦
          Real.exp (∑ σ ∈ P, β σ * F ⟨p σ.site, σ.dirs⟩)) (fieldStrength _ r 1 c) : ℂ) := by
    intro c
    have hε : IsLiftOn p c Set.univ Set.univ (Classical.epsilon (IsLiftOn p c Set.univ Set.univ)) :=
      Classical.epsilon_spec (exists_isLiftOn_univ (fun x i ↦ map_add _ _ _) c)
    have hsum : ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1
        (Classical.epsilon (IsLiftOn p c Set.univ Set.univ)) σ =
        ∑ σ ∈ P, β σ * fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c ⟨p σ.site, σ.dirs⟩ :=
      Finset.sum_congr rfl fun σ _ ↦ by rw [hε.2 σ (Set.mem_univ _)]
    rw [liftRead, AlgHom.commutes, hsum]
  have hg : Measurable fun F : CubicalCell X (Fin 3) 2 → ℝ ↦
      Real.exp (∑ σ ∈ P, β σ * F ⟨p σ.site, σ.dirs⟩) :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun σ _ ↦
      measurable_const.mul (measurable_pi_apply _))
  have key := tiltedValue_algebraMap_eq_integral_tilted (n := 2) (t := Fin 2) p w ρ M τ
    isHermitian_pauli hr pauli_mul_add_pauli_mul hw hρ cV hV t hg
  simp only [hread]
  convert key using 2

end Integral

/-! ### The tilted domination -/

open Classical in
/-- **[QED3, eq:diag-tilted-domination]** (QED3.tex 31a47c5:3383–3401, the exponential moments of
the tilted laws, "Repeat eq:diag-amplified-power with `G = e^{⟨β,F⟩}` supported in `B` … therefore
yield `μ_i^t(e^{⟨β,F⟩}) ≤ e^{‖β‖²/2} γ_{t,i}(k)`", in the order of `ℂ`, so `μ_i^t(e^{⟨β,F⟩})` is
real). With the standing data of `diag_amplification` (`nᵢ`, `h`, the radius `R` of the box `B`),
for every choice `h''`, `k` of eq:diag-coarse-widths at `R` (the source's `k` "as above") there is
a threshold, quantified before the offsets `A`, the tilt `O`, `r`, `w`, `ρ`, `M`, the location `z`
of `B`, `β`, `t` and the presentation, after which for every real `β` on a finite set `P` of
plaquettes of `B = z + [-R, R]³` and every `t ≥ 0`,
`μ_i^t(e^{⟨β, F⟩}) ≤ e^{‖β‖²/2} γ_{t,i}(k)`, `‖β‖² = ∑_{σ ∈ P} β_σ²`, `F = dÂ` read at the lift
of the torus configuration. The modulus bound is `diag_tilted_domination_norm`
(thm:diag-amplification at the coordinate bound `e^{‖β‖²/2}` of `coordinateBound_exp_pairing`);
the value is the real integral against the tilted curvature law
(`tiltedValue_exp_pairing_eq_integral_tilted`, `O` real), so it is at most its modulus. The source
removes the tilt from the numerator by its pointwise bound and folds the exponentials directly;
the same fold is inside the proof of thm:diag-amplification, with the same `k` and `γ_{t,i}(k)`.
The instance arguments are those of `diag_amplification`. -/
theorem diag_tilted_domination {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ r : ℝ, 0 < r → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        (z : Fin 3 → ℝ) (P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
        (∀ σ ∈ P, cellSet σ ⊆ cube z R) →
        ∀ β : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ,
        ∀ t : ℝ, 0 ≤ t →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                    (fun Â ↦ algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))
                      (Real.exp (∑ σ ∈ P, β σ *
                        coboundary (fun i ↦ Pi.single i 1) 1 Â σ) : ℂ)) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1) ≤
          ((Real.exp ((∑ σ ∈ P, β σ ^ 2) / 2) *
            Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
              (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
                (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
                  cubicPressure pauli w ρ M r ![n i, n i, n i])) : ℝ) : ℂ) := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k
  filter_upwards [diag_tilted_domination_norm hn h8 h𝒟 hh heven h4 R h'' k hdiv hL h16 hdvd h4''
    h2k] with i hi
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M _ _ _ _ z P hP β t
    ht τ bD hτ hbD
  have hnorm := hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M z P hP β
    t ht τ bD hτ hbD
  have he := tiltedValue_exp_pairing_eq_integral_tilted
    (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) w ρ M τ hr
    (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne bD
    (arrayTilt diagFrame A (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2
      cO) (lift_arrayTilt_eq_torusFold 2 cO hO) t P β
  refine (le_of_eq he).trans (Complex.real_le_real.2 ((le_abs_self _).trans ?_))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← he]
  exact hnorm


/-! ### The coordinate tail -/

section Tail

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The exponential moments of the field strength are integrable for the tilted curvature law**:
for a real character expression `V`, every `t` and every real cochain `B` of the torus,
`F ↦ e^{⟨B, F⟩}` is integrable for `(𝒫 ∘ F⁻¹).tilted (t V)`. The tilt `e^{tV}` is bounded
(`V = Re (lift cV)` is a bounded continuous function), and against the photon–fermion weight
`W ≤ K e^{-‖F‖²/2}` (`exists_normSq_det_chamberDirac_le`) the moment is the shifted Gaussian
`e^{‖B‖²/2} e^{-‖F - B‖²/2}` (`lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top`). -/
theorem integrable_exp_pairing_tilted (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cV F = V F) (t : ℝ)
    (B : CubicalCell X (Fin (n + 1)) 2 → ℝ) :
    Integrable (fun F : CubicalCell X (Fin (n + 1)) 2 → ℝ ↦ Real.exp (∑ b, B b * F b))
      (((chamberLaw p σ w ρ M τ r).map (fieldStrength _ r 1)).tilted fun F ↦ t * V F) := by
  classical
  have := isProbabilityMeasure_chamberLaw p σ w ρ M τ hr hσσ hw hρ
  set C := ‖AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cV‖
  have hVb : ∀ F, |V F| ≤ C := fun F ↦ by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hV]
    exact BoundedContinuousFunction.norm_coe_le_norm _ F
  have hVm : Measurable V := by
    have h : V = fun F ↦ (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cV F).re :=
      funext fun F ↦ by rw [hV, Complex.ofReal_re]
    rw [h]
    exact (Complex.continuous_re.comp (BoundedContinuousFunction.continuous _)).measurable
  have hEm : Measurable fun F : CubicalCell X (Fin (n + 1)) 2 → ℝ ↦ Real.exp (t * V F) :=
    Real.measurable_exp.comp (hVm.const_mul t)
  have hEb : ∀ F, ‖Real.exp (t * V F)‖ ≤ Real.exp (|t| * C) := fun F ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    calc t * V F ≤ |t * V F| := le_abs_self _
      _ = |t| * |V F| := abs_mul _ _
      _ ≤ |t| * C := mul_le_mul_of_nonneg_left (hVb F) (abs_nonneg _)
  have hm : Measurable fun F : CubicalCell X (Fin (n + 1)) 2 → ℝ ↦ Real.exp (∑ b, B b * F b) :=
    Real.measurable_exp.comp (Finset.measurable_sum _ fun b _ ↦
      measurable_const.mul (measurable_pi_apply b))
  rw [integrable_tilted_iff (Integrable.of_bound hEm.aestronglyMeasurable _ (ae_of_all _ hEb))]
  simp only [smul_eq_mul]
  refine Integrable.bdd_mul ?_ hEm.aestronglyMeasurable (ae_of_all _ hEb)
  rw [integrable_map_measure hm.aestronglyMeasurable measurable_fieldStrength.aemeasurable,
    chamberLaw, integrable_withDensity_iff
      ((measurable_photonFermionWeight p σ w ρ M τ).div_const _).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  obtain ⟨K, hK⟩ := exists_normSq_det_chamberDirac_le p σ w ρ M
  set Z := ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
    photonFermionWeight p σ w ρ M τ c with hZdef
  have hZ : 0 ≤ Z := integral_nonneg (photonFermionWeight_nonneg p σ w ρ M τ)
  set β : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ := -B with hβ
  have hG : Integrable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      Real.exp (-(∑ b, (fieldStrength _ r 1 c b + β b) ^ 2) / 2)) :=
    ⟨(Real.measurable_exp.comp ((Finset.measurable_sum _ fun b _ ↦
      (((measurable_pi_apply b).comp measurable_fieldStrength).add_const _).pow_const
        2).neg.div_const 2)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2
        (lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top hr β)⟩
  refine (hG.const_mul (K / Z * Real.exp ((∑ b, B b ^ 2) / 2))).mono' ((hm.comp
    measurable_fieldStrength).mul ((measurable_photonFermionWeight p σ w ρ M τ).div_const
      _).ennreal_ofReal.ennreal_toReal).aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
  have hW := photonFermionWeight_nonneg p σ w ρ M τ c
  set S := ∑ b, fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c b ^ 2 with hS
  set Q := ∑ b, B b * fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c b with hQ
  have hsq : ∑ b, (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c b + β b) ^ 2 =
      S - 2 * Q + ∑ b, B b ^ 2 := by
    rw [hS, hQ, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [hβ, Pi.neg_apply]; ring
  have hE : Real.exp ((∑ b, B b ^ 2) / 2) * Real.exp (-(S - 2 * Q + ∑ b, B b ^ 2) / 2) =
      Real.exp Q * Real.exp (-S / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (div_nonneg hW hZ), norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (div_nonneg hW hZ), hsq, photonFermionWeight]
  calc Real.exp Q * (Real.exp (-S / 2) *
        Complex.normSq (det (chamberDirac p σ w ρ M (τ * linkField c))) / Z) =
        Complex.normSq (det (chamberDirac p σ w ρ M (τ * linkField c))) / Z *
          (Real.exp Q * Real.exp (-S / 2)) := by ring
    _ ≤ K / Z * (Real.exp Q * Real.exp (-S / 2)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hK _) hZ) (by positivity)
    _ = K / Z * Real.exp ((∑ b, B b ^ 2) / 2) * Real.exp (-(S - 2 * Q + ∑ b, B b ^ 2) / 2) := by
        rw [← hE]
        exact (mul_assoc _ _ _).symm

/-- **The exponential moments of one field strength are integrable for the tilted curvature law**:
`F ↦ e^{a F_{σ₀}}` (`integrable_exp_pairing_tilted` at `B = a 1_{σ₀}`). -/
theorem integrable_exp_mul_apply_tilted (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cV F = V F) (t a : ℝ)
    (σ₀ : CubicalCell X (Fin (n + 1)) 2) :
    Integrable (fun F : CubicalCell X (Fin (n + 1)) 2 → ℝ ↦ Real.exp (a * F σ₀))
      (((chamberLaw p σ w ρ M τ r).map (fieldStrength _ r 1)).tilted fun F ↦ t * V F) := by
  classical
  refine (integrable_exp_pairing_tilted p σ w ρ M τ hr hσσ hw hρ cV hV t
    (Pi.single σ₀ a)).congr (ae_of_all _ fun F ↦ ?_)
  simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The tilted curvature law is a probability measure**: for a real character expression `V`,
`e^{tV}` is bounded and measurable (`V = Re (lift cV)`), and the curvature law of `chamberLaw` is
a probability measure (`isProbabilityMeasure_chamberLaw`). -/
theorem isProbabilityMeasure_tilted_map_fieldStrength (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cV F = V F) (t : ℝ) :
    IsProbabilityMeasure
      (((chamberLaw p σ w ρ M τ r).map (fieldStrength _ r 1)).tilted fun F ↦ t * V F) := by
  have := isProbabilityMeasure_chamberLaw p σ w ρ M τ hr hσσ hw hρ
  set C := ‖AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cV‖
  have hVb : ∀ F, |V F| ≤ C := fun F ↦ by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hV]
    exact BoundedContinuousFunction.norm_coe_le_norm _ F
  have hVm : Measurable V := by
    have h : V = fun F ↦ (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cV F).re :=
      funext fun F ↦ by rw [hV, Complex.ofReal_re]
    rw [h]
    exact (Complex.continuous_re.comp (BoundedContinuousFunction.continuous _)).measurable
  have hEm : Measurable fun F : CubicalCell X (Fin (n + 1)) 2 → ℝ ↦ Real.exp (t * V F) :=
    Real.measurable_exp.comp (hVm.const_mul t)
  have hEb : ∀ F, ‖Real.exp (t * V F)‖ ≤ Real.exp (|t| * C) := fun F ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    calc t * V F ≤ |t * V F| := le_abs_self _
      _ = |t| * |V F| := abs_mul _ _
      _ ≤ |t| * C := mul_le_mul_of_nonneg_left (hVb F) (abs_nonneg _)
  exact isProbabilityMeasure_tilted
    (Integrable.of_bound hEm.aestronglyMeasurable _ (ae_of_all _ hEb))

/-- **The tilted curvature law is carried by closed fields**: `dF = 0` almost surely, for every
tilt (`coboundary_fieldStrength`; a tilted law is absolutely continuous). -/
theorem ae_coboundary_tilted_map_fieldStrength (f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ) :
    ∀ᵐ F ∂(((chamberLaw p σ w ρ M τ r).map (fieldStrength _ r 1)).tilted f),
      coboundary (fun μ ↦ p (Pi.single μ 1)) 2 F = 0 := by
  have hS : MeasurableSet {F : CubicalCell X (Fin (n + 1)) 2 → ℝ |
      coboundary (fun μ ↦ p (Pi.single μ 1)) 2 F = 0} :=
    (RandomField.isClosed_setOf_coboundary_eq_zero 2).measurableSet
  exact (tilted_absolutelyContinuous _ f).ae_le
    ((ae_map_iff measurable_fieldStrength.aemeasurable hS).2
      (ae_of_all _ fun c ↦ coboundary_fieldStrength c))

end Tail

open Classical in
/-- **The uniform coordinate tail of the tilted laws** (QED3.tex 31a47c5:3402–3404, "Markov's
inequality applied to `β = ±s1_σ` gives a uniform coordinate tail `2e^{-sR+s²/2} γ_{t,i}(k(h,1))`",
at a box of any radius `R` containing the plaquette, the source's `k(h, 1)` being `R = 1`): with
the standing data of `diag_amplification` and every choice `h''`, `k` of eq:diag-coarse-widths at
`R`, for all large `i` (the threshold before `A`, `O`, `r`, `w`, `ρ`, `M`, the plaquette, `t`, the
presentation, `s` and the tail radius `R'`), every plaquette `σ₀` of `ℤ³` with
`σ₀ ⊆ z + [-R, R]³`, `t ≥ 0`, `s ≥ 0` and `R'`, the tilted curvature law
`ν_i^t = (𝒫_{D_i} ∘ F⁻¹).tilted (t V_i)` (the bosonic part of `μ_i^t`,
`tiltedValue_exp_pairing_eq_integral_tilted`, `V_i = O^{fold}` the folded array) has
`ν_i^t(|F_{σ₀}| ≥ R') ≤ 2 e^{-sR' + s²/2} γ_{t,i}(k)`: the Chernoff bound
(`ProbabilityTheory.measure_ge_le_exp_mul_mgf`) at `±F_{σ₀}` with the moments
`diag_tilted_domination` at `β = ±s 1_{σ₀}` (integrable, `integrable_exp_mul_apply_tilted`). -/
theorem diag_tilted_tail {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ r : ℝ, 0 < r → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        (z : Fin 3 → ℝ) (σ₀ : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)),
        cellSet σ₀ ⊆ cube z R → ∀ t : ℝ, 0 ≤ t →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ∀ s : ℝ, 0 ≤ s → ∀ R' : ℝ,
        (((chamberLaw (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ))) pauli w ρ M τ r).map (fieldStrength _ r 1)).tilted
            fun F ↦ t * torusFold A (2 * h) 2 O F).real
          {F | R' ≤ |F ⟨QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)) σ₀.site, σ₀.dirs⟩|} ≤
          2 * Real.exp (-(s * R') + s ^ 2 / 2) *
            Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
              (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
                (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
                  cubicPressure pauli w ρ M r ![n i, n i, n i])) := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k
  filter_upwards [diag_tilted_domination hn h8 h𝒟 hh heven h4 R h'' k hdiv hL h16 hdvd h4''
    h2k] with i hi
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M _ _ _ _ z σ₀ hσ₀ t
    ht τ bD hτ hbD s hs R'
  have hρ2 : ρ ^ 2 ≠ 1 := ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  have hP : ∀ σ ∈ ({σ₀} : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
      cellSet σ ⊆ cube z R := fun σ hσ ↦ by rw [Finset.mem_singleton.1 hσ]; exact hσ₀
  have hmom : ∀ a : ℝ, ∫ F, Real.exp (a * F ⟨QuotientAddGroup.mk' (diagTorus (k' : ℤ)
      ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) σ₀.site, σ₀.dirs⟩) ∂(((chamberLaw
        (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) pauli
          w ρ M τ r).map (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold A (2 * h) 2 O F) ≤
      Real.exp (a ^ 2 / 2) * Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
        (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
          (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
            cubicPressure pauli w ρ M r ![n i, n i, n i])) := fun a ↦ by
    have h1 := hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M z {σ₀} hP
      (fun _ ↦ a) t ht τ bD hτ hbD
    have he := tiltedValue_exp_pairing_eq_integral_tilted
      (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) w ρ M τ
      hr (fun i ↦ (hw i).ne') hρ2 bD (arrayTilt diagFrame A (2 * h)
        ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO)
      (lift_arrayTilt_eq_torusFold 2 cO hO) t {σ₀} (fun _ ↦ a)
    have h2 := Complex.real_le_real.1 ((le_of_eq he.symm).trans h1)
    simpa only [Finset.sum_singleton] using h2
  have hint : ∀ a : ℝ, Integrable (fun F ↦ Real.exp (a * F ⟨QuotientAddGroup.mk' (diagTorus
      (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) σ₀.site, σ₀.dirs⟩)) (((chamberLaw
        (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) pauli
          w ρ M τ r).map (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold A (2 * h) 2 O F) :=
    fun a ↦ integrable_exp_mul_apply_tilted _ pauli w ρ M τ hr pauli_mul_add_pauli_mul
      (fun i ↦ (hw i).ne') hρ2 (arrayTilt diagFrame A (2 * h)
        ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO)
      (lift_arrayTilt_eq_torusFold 2 cO hO) t a _
  have hp := ProbabilityTheory.measure_ge_le_exp_mul_mgf (X := fun F : CubicalCell
    ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Fin 3) 2 → ℝ ↦
      F ⟨QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) σ₀.site,
        σ₀.dirs⟩) R' hs (hint s)
  have hm := ProbabilityTheory.measure_ge_le_exp_mul_mgf (X := fun F : CubicalCell
    ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Fin 3) 2 → ℝ ↦
      -F ⟨QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) σ₀.site,
        σ₀.dirs⟩) R' hs
    (by simpa only [mul_neg, neg_mul] using hint (-s))
  have hmp := hmom s
  have hmm := hmom (-s)
  simp only [ProbabilityTheory.mgf] at hp hm
  simp only [mul_neg, ← neg_mul, neg_sq] at hm hmm
  simp only [le_abs, Set.ofPred_or]
  refine (measureReal_union_le _ _).trans ?_
  have hx : 0 ≤ Real.exp (-s * R') := (Real.exp_pos _).le
  calc _ ≤ Real.exp (-s * R') * (Real.exp (s ^ 2 / 2) * Real.exp (2 * t *
        AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 + (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
          (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
            cubicPressure pauli w ρ M r ![n i, n i, n i]))) +
      Real.exp (-s * R') * (Real.exp (s ^ 2 / 2) * Real.exp (2 * t *
        AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 + (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
          (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
            cubicPressure pauli w ρ M r ![n i, n i, n i]))) :=
        add_le_add (hp.trans (mul_le_mul_of_nonneg_left hmp hx))
          (hm.trans (mul_le_mul_of_nonneg_left hmm hx))
    _ = _ := by
        rw [show -(s * R') + s ^ 2 / 2 = -s * R' + s ^ 2 / 2 by ring,
          Real.exp_add (-s * R') (s ^ 2 / 2)]
        ring


open Classical in
/-- **[QED3, eq:diag-limit-domination]** (QED3.tex 31a47c5:3405–3414, "Any weak limit `ν_t`
consequently satisfies `ν_t(e^{⟨β,F⟩}) ≤ e^{‖β‖²/2+2t|O|₁k³}`. This uses lower semicontinuity of
the exponential integral"): with the standing data of `diag_amplification`, every choice `h''`,
`k` of eq:diag-coarse-widths at the radius `R` of a box `B`, the offsets `A`, a real `O` as there,
`r > 0`, `w > 0`, `|ρ| < 1`, `M` and `t ≥ 0`, let `μ_i` be laws on the plaquette fields of `ℤ³`
that are eventually the periodic extensions of the tilted curvature laws
`ν_i^t = (𝒫_{D_i} ∘ F⁻¹).tilted (t O^{fold})` of `D_i = D(nᵢ/2, nᵢ, nᵢ)` (the bosonic part of
`μ_i^t`, `tiltedValue_exp_pairing_eq_integral_tilted`) in some covering presentation with the
characters `-1`. Then every weak limit `ν` of `μ_i` along a filter finer than `atTop` has
`∫ e^{⟨β, F⟩} dν ≤ e^{‖β‖²/2 + 2t|O|₁k³}` for every real `β` on plaquettes of
`B = z + [-R, R]³`, `‖β‖² = ∑_{σ ∈ P} β_σ²` (`RandomField.lintegral_le_of_tendsto` with the
moments of `diag_tilted_domination`, integrable by `integrable_exp_pairing_tilted`, and
`Δ_i → 0`). Such limits exist and are carried by `Ω` (tightness on `Ω`, :3402–3408:
`diag_tilted_tight`, `diag_tilted_weakLimit`), and the laws `μ_i` exist
(`exists_diag_tilted_laws`). -/
theorem diag_limit_domination {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) → Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ r : ℝ, 0 < r → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ ρ : ℝ, |ρ| < 1 → ∀ M t : ℝ, 0 ≤ t →
      ∀ μ : ℕ → MeasureTheory.ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
      (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]))
          (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) (Fin 3) 1 → Circle)
          (bD : (Fin 3 → ℤ) → Circle),
          (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) y, ν)) =
              (bD y)⁻¹ * bD (y + Pi.single ν 1)) ∧
          (∀ y, bD (y + ((n i / 2 : ℕ) : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (n i / 2) : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (n i / 2) : ℕ) : ℤ) • Pi.single 2 1) = -bD y) ∧
          (μ i : MeasureTheory.Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M τ r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold A (2 * h) 2 O F).map
                  (periodicExtension (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
                    ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) →
      ∀ (ν : MeasureTheory.ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
        (L : Filter ℕ) [L.NeBot], L ≤ Filter.atTop → Filter.Tendsto μ L (nhds ν) →
      ∀ (z : Fin 3 → ℝ) (P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
        (∀ σ ∈ P, cellSet σ ⊆ cube z R) →
        ∀ β : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ,
        ∫⁻ F, ENNReal.ofReal (Real.exp (∑ σ ∈ P, β σ * F σ))
            ∂(ν : MeasureTheory.Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
          ENNReal.ofReal (Real.exp ((∑ σ ∈ P, β σ ^ 2) / 2 +
            2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3)) := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ
    hρ M t ht μ hμ ν L _ hLle hlim z P hP β
  have hρ2 : ρ ^ 2 ≠ 1 := ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  have hΔ := (diag_amplification hn h8 h𝒟 hh heven h4 R).1 r w ρ M hr hw hρ
  have hcont : Continuous fun F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦
      Real.exp (∑ σ ∈ P, β σ * F σ) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun σ _ ↦
      continuous_const.mul (continuous_apply σ))
  refine RandomField.lintegral_le_of_tendsto hlim hcont (fun F ↦ (Real.exp_pos _).le)
    (b := fun i ↦ ENNReal.ofReal (Real.exp ((∑ σ ∈ P, β σ ^ 2) / 2) *
      Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 + (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
        (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
          cubicPressure pauli w ρ M r ![n i, n i, n i])))) ?_ ?_
  · have hγ : Filter.Tendsto (fun i ↦ Real.exp ((∑ σ ∈ P, β σ ^ 2) / 2) *
        Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 + (h : ℝ) ^ 3 / 2 *
          (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
            cubicPressure pauli w ρ M r ![n i, n i, n i]))) Filter.atTop
        (nhds (Real.exp ((∑ σ ∈ P, β σ ^ 2) / 2) * Real.exp (2 * t *
          AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 + (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * 0))) :=
      ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add
        (tendsto_const_nhds.mul hΔ))).const_mul _
    rw [mul_zero, add_zero, ← Real.exp_add] at hγ
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hγ.mono_left hLle)
  filter_upwards [hLle (diag_tilted_domination hn h8 h𝒟 hh heven h4 R h'' k hdiv hL h16 hdvd h4''
    h2k), hLle hμ, hLle h8] with i hi hμi h8i
  obtain ⟨_, _, τ, bD, hτ, hbD, heq⟩ := hμi
  have hk' : n i = 2 * (n i / 2) :=
    (Nat.mul_div_cancel' (dvd_trans ⟨4, rfl⟩ h8i)).symm
  let _ : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
      ((2 * (n i / 2) : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  have h1 := hi (n i / 2) hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M z P hP
    β t ht τ bD hτ hbD
  have he := tiltedValue_exp_pairing_eq_integral_tilted
    (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
      ((2 * (n i / 2) : ℕ) : ℤ))) w ρ M τ hr (fun i ↦ (hw i).ne') hρ2 bD
    (arrayTilt diagFrame A (2 * h) ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
      ((2 * (n i / 2) : ℕ) : ℤ)] 2 cO) (lift_arrayTilt_eq_torusFold 2 cO hO) t P β
  have h2 := Complex.real_le_real.1 ((le_of_eq he.symm).trans h1)
  have hint := (integrable_exp_pairing_tilted (QuotientAddGroup.mk' (diagTorus
    ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M τ hr
    pauli_mul_add_pauli_mul
    (fun i ↦ (hw i).ne') hρ2 (arrayTilt diagFrame A (2 * h) ![2 * ((n i / 2 : ℕ) : ℤ),
      2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)] 2 cO)
    (lift_arrayTilt_eq_torusFold 2 cO hO) t (fun b ↦ ∑ σ ∈ P, if (⟨QuotientAddGroup.mk'
      (diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))
        σ.site, σ.dirs⟩ : CubicalCell _ (Fin 3) 2) = b then β σ else 0))
  simp only [sum_sum_ite_eq_mul] at hint
  rw [heq, MeasureTheory.lintegral_map
    (f := fun F ↦ ENNReal.ofReal (Real.exp (∑ σ ∈ P, β σ * F σ)))
    (ENNReal.measurable_ofReal.comp hcont.measurable)
    (RandomField.measurable_periodicExtension _ 2)]
  simp only [RandomField.periodicExtension_apply]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal h2


end AbelianGauge

/-! ### Tightness from a common coordinate tail -/

namespace CubicalCochain

/-- A lattice cell lies in the cube of radius `1` about its lowest vertex. -/
theorem cellSet_subset_cube_site {ι : Type*} {k : ℕ}
    (c : CubicalCell (ι → ℤ) ι k) : cellSet c ⊆ cube (fun i ↦ (c.site i : ℝ)) 1 := by
  intro x hx i
  by_cases hi : i ∈ (c.dirs : Finset ι)
  · obtain ⟨l, u⟩ := (hx i).1 hi
    rw [abs_le]
    constructor <;> linarith
  · rw [(hx i).2 hi, sub_self, abs_zero]
    exact zero_le_one

end CubicalCochain

namespace RandomField

variable {S : Type*} [Countable S]

/-- **An eventual common coordinate tail gives tightness of a sequence**: if eventually
`μ_i {F | r < |F σ|} ≤ b r` for every coordinate `σ` and every `r`, with `b r → 0`, then the laws
`μ_i` form a tight set; the finitely many initial laws are tight individually
(`isTightMeasureSet_singleton`, `S → ℝ` is Polish). -/
theorem isTightMeasureSet_range_of_eventually_measure_lt_abs_le
    {μ : ℕ → ProbabilityMeasure (S → ℝ)} {b : ℝ → ℝ≥0∞} (hb : Filter.Tendsto b Filter.atTop (𝓝 0))
    (hμ : ∀ᶠ i in Filter.atTop, ∀ σ r, (μ i : Measure (S → ℝ)) {F | r < |F σ|} ≤ b r) :
    IsTightMeasureSet {x | ∃ i, (μ i : Measure (S → ℝ)) = x} := by
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 hμ
  have hT : IsTightMeasureSet {x | ∃ i, i₀ ≤ i ∧ (μ i : Measure (S → ℝ)) = x} :=
    isTightMeasureSet_of_forall_measure_lt_abs_le hb fun _ ⟨i, hi, hx⟩ σ r ↦ hx ▸ hi₀ i hi σ r
  have hI : ∀ m, IsTightMeasureSet {x | ∃ i < m, (μ i : Measure (S → ℝ)) = x} := by
    intro m
    induction m with
    | zero =>
      refine (isTightMeasureSet_singleton (μ := (μ 0 : Measure (S → ℝ)))).subset ?_
      rintro x ⟨i, hi, -⟩
      exact absurd hi (Nat.not_lt_zero i)
    | succ m ih =>
      refine (ih.union (isTightMeasureSet_singleton (μ := (μ m : Measure (S → ℝ))))).subset ?_
      rintro x ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr rfl
  refine ((hI i₀).union hT).subset ?_
  rintro x ⟨i, rfl⟩
  rcases lt_or_ge i i₀ with h | h
  · exact Or.inl ⟨i, h, rfl⟩
  · exact Or.inr ⟨i, h, rfl⟩

/-- **A tight sequence of laws has a weakly convergent subsequence** (Prokhorov,
`isCompact_closure_of_isTightMeasureSet`; the weak topology on `S → ℝ` is metrizable). -/
theorem exists_tendsto_subseq_of_isTightMeasureSet {μ : ℕ → ProbabilityMeasure (S → ℝ)}
    (hμ : IsTightMeasureSet {x | ∃ i, (μ i : Measure (S → ℝ)) = x}) :
    ∃ (ν : ProbabilityMeasure (S → ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (μ ∘ φ) Filter.atTop (𝓝 ν) := by
  have hc : IsCompact (closure (Set.range μ)) := by
    refine isCompact_closure_of_isTightMeasureSet (hμ.subset ?_)
    rintro x ⟨ν, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨ν, -, φ, hφ, hlim⟩ := hc.tendsto_subseq fun i ↦ subset_closure ⟨i, rfl⟩
  exact ⟨ν, φ, hφ, hlim⟩

end RandomField

namespace AbelianGauge

/-! ### Tightness on `Ω` -/

open Classical in
/-- **[QED3, tightness on `Ω`]** (QED3.tex 31a47c5:3402–3408, "For each fixed `t` this proves
tightness on `Ω`. Indeed, Markov's inequality applied to `β = ±s1_σ` gives a uniform coordinate
tail `2e^{-sR+s²/2}γ_{t,i}(k(h,1))`. Choose radii `R_σ` with these tails summable over
plaquettes; the intersection of `Ω` with their product of compact intervals is compact. The
finitely many initial laws are tight individually"): with the standing data of
`diag_amplification`, the offsets `A`, a real `O` as there, `r > 0`, `w > 0`, `|ρ| < 1`, `M` and
`t ≥ 0`, laws `μ_i` on the plaquette fields of `ℤ³` that are eventually the periodic extensions of
the tilted curvature laws `ν_i^t` of `D_i` in a covering presentation with the characters `-1`
(the laws of `diag_limit_domination`; they exist, `exists_diag_tilted_laws`) form a tight set and
are eventually carried by `Ω = {F : dF = 0}`. Tail: `diag_tilted_tail` at the cube
`σ.site + [-1, 1]³` of each plaquette (`cellSet_subset_cube_site`), `s = 1`, widths at radius `1`
(`exists_diagCoarseWidths`, the source's `k(h, 1)`), and `γ_{t,i}(k) ≤ e^{2t|O|₁k³ + 1}` for large
`i` (`Δ_i → 0`); intervals and initial laws:
`RandomField.isTightMeasureSet_range_of_eventually_measure_lt_abs_le`. Closedness:
`ae_coboundary_tilted_map_fieldStrength`, `RandomField.coboundary_periodicExtension_eq_zero`. -/
theorem diag_tilted_tight {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) :
      ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) → Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ r : ℝ, 0 < r → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ ρ : ℝ, |ρ| < 1 → ∀ M t : ℝ, 0 ≤ t →
      ∀ μ : ℕ → MeasureTheory.ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
      (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]))
          (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) (Fin 3) 1 → Circle)
          (bD : (Fin 3 → ℤ) → Circle),
          (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) y, ν)) =
              (bD y)⁻¹ * bD (y + Pi.single ν 1)) ∧
          (∀ y, bD (y + ((n i / 2 : ℕ) : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (n i / 2) : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (n i / 2) : ℕ) : ℤ) • Pi.single 2 1) = -bD y) ∧
          (μ i : MeasureTheory.Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M τ r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold A (2 * h) 2 O F).map
                  (periodicExtension (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
                    ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) →
      IsTightMeasureSet {x | ∃ i, (μ i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) = x} ∧
        ∀ᶠ i in Filter.atTop, ∀ᵐ F ∂(μ i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)),
          coboundary (fun j ↦ Pi.single j 1) 2 F = 0 := by
  intro A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M t ht μ hμ
  have hρ2 : ρ ^ 2 ≠ 1 := ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  obtain ⟨h'', k, hdiv, hL, h16, hdvd, h4'', h2k, -⟩ := exists_diagCoarseWidths h𝒟 hh h4 1
  have hΔ := (diag_amplification hn h8 h𝒟 hh heven h4 1).1 r w ρ M hr hw hρ
  have hΔ1 : ∀ᶠ i in Filter.atTop, (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
      (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
        cubicPressure pauli w ρ M r ![n i, n i, n i]) < 1 :=
    (tendsto_const_nhds.mul hΔ).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
  refine ⟨RandomField.isTightMeasureSet_range_of_eventually_measure_lt_abs_le
    (b := fun R' ↦ ENNReal.ofReal (2 * Real.exp (-(1 * R') + 1 ^ 2 / 2) *
      Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 + 1))) ?_ ?_, ?_⟩
  · have h0 : Filter.Tendsto (fun R' : ℝ ↦ -(1 * R') + 1 ^ 2 / 2) Filter.atTop Filter.atBot :=
      Filter.tendsto_atBot_add_const_right _ _ (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_id.const_mul_atTop one_pos))
    have h1 := ((Real.tendsto_exp_atBot.comp h0).const_mul 2).mul_const
      (Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 + 1))
    rw [mul_zero, zero_mul] at h1
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp h1
  · filter_upwards [diag_tilted_tail hn h8 h𝒟 hh heven h4 1 h'' k hdiv hL h16 hdvd h4'' h2k,
      hμ, h8, hΔ1] with i hi hμi h8i hΔi
    intro σ R'
    obtain ⟨_, _, τ, bD, hτ, hbD, heq⟩ := hμi
    have hk' : n i = 2 * (n i / 2) :=
      (Nat.mul_div_cancel' (dvd_trans ⟨4, rfl⟩ h8i)).symm
    let _ : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
        ((2 * (n i / 2) : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
      @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
        (@Encodable.encode_injective _ (Encodable.ofCountable _))
    let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
      @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
        (@Encodable.encode_injective _ (Encodable.ofCountable _))
    have h1 := hi (n i / 2) hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M
      (fun j ↦ (σ.site j : ℝ)) σ (cellSet_subset_cube_site σ) t ht τ bD hτ hbD 1 zero_le_one R'
    have hP := isProbabilityMeasure_tilted_map_fieldStrength
      (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
        ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M τ hr pauli_mul_add_pauli_mul
      (fun j ↦ (hw j).ne') hρ2 (arrayTilt diagFrame A (2 * h) ![2 * ((n i / 2 : ℕ) : ℤ),
        2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)] 2 cO)
      (lift_arrayTilt_eq_torusFold 2 cO hO) t
    have hmeas : MeasurableSet {F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ | R' < |F σ|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply σ))
    have hsub : periodicExtension (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
        ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2 ⁻¹'
          {F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ | R' < |F σ|} ⊆
        {F | R' ≤ |F ⟨QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) σ.site, σ.dirs⟩|} :=
      fun u hu ↦ Set.mem_ofPred.2 (le_of_lt (Set.mem_ofPred.1 (Set.mem_preimage.1 hu)))
    rw [heq, Measure.map_apply (RandomField.measurable_periodicExtension _ 2) hmeas]
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ((add_le_add_iff_left _).2 hΔi.le)) (by positivity)))
  · filter_upwards [hμ] with i hμi
    obtain ⟨_, _, τ, bD, hτ, hbD, heq⟩ := hμi
    have hS : MeasurableSet {F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ |
        coboundary (fun j ↦ Pi.single j 1) 2 F = 0} :=
      (RandomField.isClosed_setOf_coboundary_eq_zero 2).measurableSet
    rw [heq, ae_map_iff (RandomField.measurable_periodicExtension _ 2).aemeasurable hS]
    exact (ae_coboundary_tilted_map_fieldStrength _ pauli w ρ M τ _).mono fun u hu ↦
      RandomField.coboundary_periodicExtension_eq_zero (fun x j ↦ map_add _ x _) hu

open Classical in
/-- **The weak limits of the tilted laws** (QED3.tex 31a47c5:3402–3408, "For each fixed `t` this
proves tightness on `Ω`", and :2788–2792, `Ω` the closed plaquette fields with the product
topology): with the data of `diag_tilted_tight`, the laws `μ_i` have a weakly convergent
subsequence (Prokhorov, `RandomField.exists_tendsto_subseq_of_isTightMeasureSet`), and every weak
limit along a filter finer than `atTop` is carried by `Ω` (`RandomField.measure_eq_one_of_tendsto`,
`Ω` closed). These are the limits of `diag_limit_domination`. -/
theorem diag_tilted_weakLimit {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) :
      ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) → Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ r : ℝ, 0 < r → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ ρ : ℝ, |ρ| < 1 → ∀ M t : ℝ, 0 ≤ t →
      ∀ μ : ℕ → MeasureTheory.ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
      (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]))
          (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) (Fin 3) 1 → Circle)
          (bD : (Fin 3 → ℤ) → Circle),
          (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) y, ν)) =
              (bD y)⁻¹ * bD (y + Pi.single ν 1)) ∧
          (∀ y, bD (y + ((n i / 2 : ℕ) : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (n i / 2) : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (n i / 2) : ℕ) : ℤ) • Pi.single 2 1) = -bD y) ∧
          (μ i : MeasureTheory.Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M τ r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold A (2 * h) 2 O F).map
                  (periodicExtension (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
                    ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) →
      (∃ (ν : MeasureTheory.ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
        (φ : ℕ → ℕ), StrictMono φ ∧ Filter.Tendsto (μ ∘ φ) Filter.atTop (𝓝 ν)) ∧
      ∀ (ν : MeasureTheory.ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
        (L : Filter ℕ) [L.NeBot], L ≤ Filter.atTop → Filter.Tendsto μ L (𝓝 ν) →
        ∀ᵐ F ∂(ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)),
          coboundary (fun j ↦ Pi.single j 1) 2 F = 0 := by
  intro A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M t ht μ hμ
  have hT := diag_tilted_tight hn h8 h𝒟 hh heven h4 A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp
    hrOh r hr w hw ρ hρ M t ht μ hμ
  refine ⟨RandomField.exists_tendsto_subseq_of_isTightMeasureSet hT.1, fun ν L _ hLle hlim ↦ ?_⟩
  have hK : IsClosed {F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ |
      coboundary (fun j ↦ Pi.single j 1) 2 F = 0} :=
    RandomField.isClosed_setOf_coboundary_eq_zero 2
  have h1 := RandomField.measure_eq_one_of_tendsto hlim hK (hLle (hT.2.mono fun i hi ↦
    (prob_compl_eq_zero_iff hK.measurableSet).1 (ae_iff.1 hi)))
  exact ae_iff.2 ((prob_compl_eq_zero_iff hK.measurableSet).2 h1)

open Classical in
/-- **The periodic extensions of the tilted laws exist** (the sequence hypothesis of
`diag_limit_domination`, `diag_tilted_tight` and `diag_tilted_weakLimit` holds at every datum):
for sides `nᵢ → ∞` with `4h ∣ nᵢ` eventually, `h > 0`, even `A 0`, `A 1`, a real `O`, `r > 0`,
`w > 0`, `|ρ| < 1`, `M` and `t`, there are laws `μ_i` that are the periodic extensions
`(ν_i^t).map (periodicExtension π 2)` whenever `nᵢ ≥ 2` and `4h ∣ nᵢ`: the finite types of
`ℤ³ ⧸ D_i` (`finite_quotient_of_cubicTorus_le`, `cubicTorus_le_diagTorus`) and of the wall group
(`finite_torusWallGroup_diagTorus`, `nᵢ = 4hm`), the presentation of
`exists_diagTorus_presentation` at `v = 0`, and `ν_i^t` a probability measure
(`isProbabilityMeasure_tilted_map_fieldStrength`). -/
theorem exists_diag_tilted_laws {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {h : ℕ} (hh : 0 < h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (A : Fin 3 → ℤ)
    (hA0 : Even (A 0)) (hA1 : Even (A 1))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M t : ℝ) :
    ∃ μ : ℕ → MeasureTheory.ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
      (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]))
          (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) (Fin 3) 1 → Circle)
          (bD : (Fin 3 → ℤ) → Circle),
          (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) y, ν)) =
              (bD y)⁻¹ * bD (y + Pi.single ν 1)) ∧
          (∀ y, bD (y + ((n i / 2 : ℕ) : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (n i / 2) : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (n i / 2) : ℕ) : ℤ) • Pi.single 2 1) = -bD y) ∧
          (μ i : MeasureTheory.Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M τ r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold A (2 * h) 2 O F).map
                  (periodicExtension (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
                    ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) := by
  have hρ2 : ρ ^ 2 ≠ 1 := ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  have key : ∀ i, ∃ ν : MeasureTheory.ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
      2 ≤ n i → 4 * h ∣ n i →
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]))
          (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) (Fin 3) 1 → Circle)
          (bD : (Fin 3 → ℤ) → Circle),
          (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) y, ν)) =
              (bD y)⁻¹ * bD (y + Pi.single ν 1)) ∧
          (∀ y, bD (y + ((n i / 2 : ℕ) : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (n i / 2) : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
            bD (y + ((2 * (n i / 2) : ℕ) : ℤ) • Pi.single 2 1) = -bD y) ∧
          (ν : MeasureTheory.Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M τ r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold A (2 * h) 2 O F).map
                  (periodicExtension (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
                    ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2)) := by
    intro i
    by_cases hg : 2 ≤ n i ∧ 4 * h ∣ n i
    swap
    · exact ⟨⟨Measure.dirac 0, inferInstance⟩, fun h2 h4i ↦ absurd ⟨h2, h4i⟩ hg⟩
    obtain ⟨h2, m, hm⟩ := hg
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hm; omega
    have hk : n i / 2 = 2 * h * m := Nat.div_eq_of_eq_mul_left two_pos (by rw [hm]; ring)
    have : NeZero (n i / 2) := ⟨by rw [hk]; exact (Nat.mul_pos (Nat.mul_pos two_pos hh) hm0).ne'⟩
    let iQ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
        ((2 * (n i / 2) : ℕ) : ℤ)) :=
      @Fintype.ofFinite _ (finite_quotient_of_cubicTorus_le
        (cubicTorus_le_diagTorus (n i / 2) (2 * (n i / 2)) (2 * (n i / 2))))
    let iW : Fintype (torusWallGroup diagFrame A (2 * h)
        ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]) :=
      @Fintype.ofFinite _ (finite_torusWallGroup_diagTorus (even_iff_two_dvd.1 hA0)
        (even_iff_two_dvd.1 hA1) (w := (h : ℤ)) (by exact_mod_cast hh)
        (c := ![2 * m, 4 * m, 2 * m]) (fun j ↦ by fin_cases j <;> simp [hm0])
        (fun j ↦ by fin_cases j <;> simp [hk] <;> ring))
    obtain ⟨τ, bD, hτ, hbD⟩ := exists_diagTorus_presentation (m := n i / 2) 0
    have hP := isProbabilityMeasure_tilted_map_fieldStrength
      (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
        ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M τ hr pauli_mul_add_pauli_mul
      (fun j ↦ (hw j).ne') hρ2 (arrayTilt diagFrame A (2 * h) ![2 * ((n i / 2 : ℕ) : ℤ),
        2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)] 2 cO)
      (lift_arrayTilt_eq_torusFold 2 cO hO) t
    refine ⟨⟨_, ?_⟩, fun _ _ ↦ ⟨iQ, iW, τ, bD, hτ, hbD, rfl⟩⟩
    exact inferInstance
  choose μ hμ using key
  exact ⟨μ, by filter_upwards [hn.eventually_ge_atTop 2, h4] with i h2 h4i using hμ i h2 h4i⟩

end AbelianGauge
