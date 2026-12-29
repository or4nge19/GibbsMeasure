/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerWilsonNative
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldMeasureAnyMass
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Sidak

/-!
# The twist-averaged law `ν̄` of Step 7 of Proposition 6.2 as a measure

QED3_supplement.tex, proof of Proposition 6.2, Step 7 (l.5269–5310): the twist average
`ν̄ = ∫_{[-π, π]³} dθ/(2π)³ ν^θ`, `ν^θ = dens_N^{θ,0} γ_N`, with the density
`w_N(A(F) + H_θ)` of Definition qcm:zero-flux-law. Here `ν̄` is the image under the field
projection of `((dθ/(2π)³) ⊗ γ_N).withDensity (Re w_N)`, the fine weight being real and
nonnegative at real fields at every real mass (`fineWeight_ofReal_nonneg`). By Fubini's theorem
and Lemma qcm:terminal-coordinate-observable the two identities that Step 7 uses hold for it:
`ν̄({ζ ∈ 𝓑} ∩ 𝔊) = ∫ dθ/(2π)³ ∫ d𝗆_*(A) χ_*(A) Y(A + c_θ) 𝖯^{0,A+c_θ}(𝓑)` and the same at
`𝓑 = everything`. The twist enters through a scale `s_θ`: the fine twist is `L^{-k} s_θ θ`, and at
`s_θ = (qN)⁻¹` it is the print's `H_θ = θ/(qn)`, `n = L^k N` (Definition qcm:zero-flux-law,
l.8300), with `θ ∈ [-π, π]³` the holonomy.

* `LatticeGauge.Abelian.towerTerminalRoot_mulVec_eq_zero_of_curl_eq_zero`,
  `LatticeGauge.Abelian.divergence_towerTerminalRoot_mulVec`: the terminal field `S_* ξ` is
  coclosed; `ae_dirMean_eq_zero_and_divergence_eq_zero_towerTerminalLaw`: `𝗆_*` is carried by the
  coclosed mean-zero fields (l.5280);
* `twistAverage_measureReal_univ_le_towerGood_div`: the input `ν̄(1) ≤ ν̄(𝔊)/(1 - ε_3)` of Step 7
  at the print's twist scale with the antiperiodic seam, `ε_3 = ϖ₀` (l.5291);
* `fineWeight_ofReal_add_ofReal_eq_re`: at a real field plus a real external field the fine
  weight of the doubled spins is the real number `Re w_N ≥ 0`;
* `isFiniteMeasure_and_measureReal_twistWithDensity`: the projected law of a bounded density
  against `(dθ/(2π)³) ⊗ γ_N` is finite and its sets are measured by the iterated integral;
* `integrable_indicator_terminalSmall_mul`, `measurable_and_exists_norm_le_setIntegral_towerBox`:
  integrability on the pairs `(θ, A)`;
* `towerFineDensity_eq_ofReal_and_le`: `Y = ∫ Re w_N` is real and
  `0 ≤ ∫_{Box} 1_𝓑 Re w_N ≤ Y`;
* `twistAverage_fineWeight_law`: the identity of Step 7 for the measure `ν̄`;
* `exists_twistAverage_measure_identity`: `ν̄` as a measure, with `hident` and `hmass` of
  `exists_mem_le_varpi_mul_of_twistAverage` in measure form and the integrability it needs;
* `exists_twistAverage_measure_step_seven`: Step 7 composed on the native objects, in the
  print's units: a pair of `𝖭` (`θ ∈ [π - r_1, π]³`, `A` coclosed of mean zero with
  `|curl A| ≤ c_k r_1`) with `𝖯^{0,A+c_θ}(𝓑) ≤ ϖ μ̄(𝓑)` at the print's `ϖ`, from the inputs the
  print quotes from [QEDConstruction] on its domain only (`Y = K Rtw (1 + vrem)` with one constant
  `K > 0`, `|vrem| ≤ ε_1`, `|log Rtw| ≤ c_tw` where `χ_* = 1` and `A` has mean zero;
  `ν̄(1) ≤ ν̄(𝔊)/(1 - ε_3)`); the lower bound of `𝗆_*(|dA|_∞ ≤ r_1)` is proved by (K22), Šidák's
  inequality (`pow_le_measureReal_terminalSmall`). `Y ≠ 0` is not a premise: where `Y = 0` the
  box integral of the event vanishes too.
* `pow_le_measureReal_terminalSmall`: `𝗆_*(|curl A|_∞ ≤ c_k r) ≥ N(0, 1)[-r, r]^{#P}`.

## References

* QED3_supplement.tex (QED3.tex 31a47c5), proof of Proposition 6.2, Step 7, l.5269–5310;
  Definition qcm:zero-flux-law, l.8293–8306.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix LatticeGauge LatticeGauge.Abelian AffineSignedPerm
open scoped ComplexOrder

namespace LatticeGauge.Abelian

section Terminal

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The terminal root vanishes on the closed fields**: `S_* v = 0` when `curl v = 0`, since
`S_* = Δ_k^{+1/2}` vanishes on the kernel of `Δ_k` (`lineCoarseForm_mulVec_eq_zero`). -/
theorem towerTerminalRoot_mulVec_eq_zero_of_curl_eq_zero (k : ℕ)
    {v : LatticeLink (ι → ZMod N) ι → ℝ} (hv : curl (Pi.single · 1) v = 0) :
    towerTerminalRoot ι L N k *ᵥ v = 0 := by
  set Δ := lineCoarseForm (ι := ι) L N k
  set S := towerTerminalRoot ι L N k
  have hS : S = pseudoInvSqrt Δ := rfl
  have hsa : IsSelfAdjoint Δ := (posSemidef_lineCoarseForm (ι := ι) (L := L) (N := N) k).1
  have hcomm : S * Δ = Δ * S := by
    have h := (cfc_commute_cfc (fun t : ℝ ↦ if t = 0 then 0 else (√t)⁻¹) id Δ).eq
    rwa [cfc_id ℝ Δ hsa] at h
  have hΔv := lineCoarseForm_mulVec_eq_zero (L := L) k hv
  have hP : supportProjection Δ *ᵥ v = 0 := by
    rw [← pseudoInvSqrt_mul_mul_self (posSemidef_lineCoarseForm k), ← hS, Matrix.mul_assoc,
      ← hcomm, ← Matrix.mul_assoc, ← mulVec_mulVec, hΔv, mulVec_zero]
  rw [hS, ← pseudoInvSqrt_mul_supportProjection, ← mulVec_mulVec, ← hS, hP, mulVec_zero]

/-- **The terminal field `A_* = S_* ξ` is coclosed**: a gradient `∇χ` is closed, so `S_* ∇χ = 0`
and `⟨χ, δ(S_* ξ)⟩ = ⟨∇χ, S_* ξ⟩ = ⟨S_* ∇χ, ξ⟩ = 0` (`sum_gradient_mul`, `S_*` symmetric); at
`χ = δ(S_* ξ)` this is `∑ (δ(S_* ξ))² = 0`. -/
theorem divergence_towerTerminalRoot_mulVec (k : ℕ) (ξ : LatticeLink (ι → ZMod N) ι → ℝ) :
    LatticeGauge.Abelian.divergence (Pi.single · 1) (towerTerminalRoot ι L N k *ᵥ ξ) = 0 := by
  have hS : (towerTerminalRoot ι L N k)ᵀ = towerTerminalRoot ι L N k := transpose_pseudoInvSqrt _
  have hv := towerTerminalRoot_mulVec_eq_zero_of_curl_eq_zero (L := L) k
    (curl_gradient (e := fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod N))
      (LatticeGauge.Abelian.divergence (Pi.single · 1) (towerTerminalRoot ι L N k *ᵥ ξ)))
  have key := sum_gradient_mul (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod N))
    (LatticeGauge.Abelian.divergence (Pi.single · 1) (towerTerminalRoot ι L N k *ᵥ ξ))
    (towerTerminalRoot ι L N k *ᵥ ξ)
  have hdot : ∑ l, LatticeGauge.Abelian.gradient (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod N))
        (LatticeGauge.Abelian.divergence (Pi.single · 1) (towerTerminalRoot ι L N k *ᵥ ξ)) l *
        (towerTerminalRoot ι L N k *ᵥ ξ) l = 0 := by
    change LatticeGauge.Abelian.gradient (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod N))
        (LatticeGauge.Abelian.divergence (Pi.single · 1) (towerTerminalRoot ι L N k *ᵥ ξ)) ⬝ᵥ
      (towerTerminalRoot ι L N k *ᵥ ξ) = 0
    rw [dotProduct_mulVec, ← mulVec_transpose, hS, hv, zero_dotProduct]
  have h0 := key.symm.trans hdot
  funext x
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_self_nonneg _).1 h0 x
    (Finset.mem_univ x))

end Terminal

end LatticeGauge.Abelian

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The fine weight at a real field plus a real external field is a nonnegative real**
(QED3.tex 31a47c5 l.19122–19123, at every real mass): for the doubled spins of Hermitian `σ`,
nonnegative weights, `ρ ≥ 0` and `M - ρ/2 Σw > 0`, `w_N(B + r) = Re w_N(B + r) ≥ 0`. -/
theorem fineWeight_ofReal_add_ofReal_eq_re (T : ℕ) [NeZero T] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {M : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i) (m εv q : ℝ)
    (B r : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) :
    fineWeight (ZMod.torusCast T) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
        ((fun l ↦ (B l : ℂ)) + fun l ↦ (r l : ℂ)) =
      ((fineWeight (ZMod.torusCast T) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
        ((fun l ↦ (B l : ℂ)) + fun l ↦ (r l : ℂ))).re : ℂ) ∧
    0 ≤ (fineWeight (ZMod.torusCast T) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
        ((fun l ↦ (B l : ℂ)) + fun l ↦ (r l : ℂ))).re := by
  have e : ((fun l ↦ (B l : ℂ)) + fun l ↦ (r l : ℂ)) = fun l ↦ ((B + r) l : ℂ) := by
    funext l
    simp
  have h := fineWeight_ofReal_nonneg T hσ hw hρ hM m εv q (B + r)
  rw [e]
  exact ⟨Complex.eq_re_of_ofReal_le (Complex.ofReal_zero.trans_le h),
    (Complex.nonneg_iff.1 h).1⟩

/-- **The projected law of a bounded density against `(dθ/(2π)³) ⊗ γ_N`** (the form of `ν̄` in
Step 7 of Proposition 6.2, QED3_supplement.tex l.5276–5279): for a measurable `f ≥ 0` bounded by
`C`, the image under `(θ, F) ↦ F` of `((dθ/(2π)³) ⊗ γ_N).withDensity f` is a finite measure and
gives a measurable set `S` the mass `∫ dθ/(2π)³ ∫_S f(θ, F) dγ_N(F)`. -/
theorem isFiniteMeasure_and_measureReal_twistWithDensity (T : ℕ) [NeZero T]
    (f : (Fin 3 → ℝ) × EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod T) (Fin 3)) → ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {C : ℝ} (hC : ∀ x, f x ≤ C) :
    IsFiniteMeasure ((((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) T)).map
          (exactCurvatureSpace (Fin 3) T).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (f x)).map Prod.snd) ∧
    ∀ S, MeasurableSet S →
      ((((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) T)).map
          (exactCurvatureSpace (Fin 3) T).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (f x)).map Prod.snd).real S =
      ∫ θ, ∫ F in S, f (θ, F) ∂((stdGaussian (exactCurvatureSpace (Fin 3) T)).map
          (exactCurvatureSpace (Fin 3) T).subtypeL)
        ∂(volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) := by
  have := (integral_cond_twistBox fun _ ↦ 0).1
  have hb : ∀ x, ‖f x‖ ≤ C := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    exact hC x
  have hi : Integrable f ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
      ((stdGaussian (exactCurvatureSpace (Fin 3) T)).map
        (exactCurvatureSpace (Fin 3) T).subtypeL)) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
  have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  refine ⟨inferInstance, fun S hS ↦ ?_⟩
  rw [measureReal_def, Measure.map_apply measurable_snd hS,
    withDensity_apply _ (measurable_snd hS),
    ← integral_eq_lintegral_of_nonneg_ae (f := f) (ae_of_all _ fun x ↦ hf0 x)
      hf.aestronglyMeasurable.restrict,
    ← Set.univ_prod, setIntegral_prod f hi.integrableOn, Measure.restrict_univ]

variable {L : ℕ} [NeZero L]

/-- **A bounded measurable function of the pairs `(θ, A)` times `χ_*(A)` is integrable** for
`(dθ/(2π)³) ⊗ 𝗆_*`. -/
theorem integrable_indicator_terminalSmall_mul (k N : ℕ) [NeZero N] (t : ℝ)
    {g : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℝ} {D : ℝ}
    (hg : Measurable g) (hgD : ∀ x, ‖g x‖ ≤ D) :
    Integrable (fun x ↦ (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 * g x)
      ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        (towerTerminalLaw (Fin 3) L k N)) := by
  have := (integral_cond_twistBox fun _ ↦ 0).1
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
  refine Integrable.of_bound ((((measurable_const.indicator
    (isClosed_terminalSmall (ι := Fin 3) N t).measurableSet).comp measurable_snd).mul
      hg).aestronglyMeasurable) D (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul]
  calc _ ≤ 1 * D := mul_le_mul ?_ (hgD x) (norm_nonneg _) zero_le_one
    _ = D := one_mul D
  by_cases h : x.2 ∈ terminalSmall (Fin 3) N t <;> simp [h]

/-- **The box integral `(θ, A) ↦ ∫_{∏ Box_j} 1_𝓑(ζ) Re w_N(A_0^↓(A + c_θ, ζ) + a) dμ_I(ζ)` is
measurable and bounded** on the pairs. -/
theorem measurable_and_exists_norm_le_setIntegral_towerBox (k N : ℕ) [NeZero N]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (sθ εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ)
    {𝓑 : Set (TowerBasisIndex (Fin 3) L κ N k → ℝ)} (h𝓑 : MeasurableSet 𝓑) :
    Measurable (fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      ∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        (fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ sθ * x.1 l.dir) z l : ℂ)) +
            a)).re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ∧
    ∃ C, ∀ x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
      ‖∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        (fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ sθ * x.1 l.dir) z l : ℂ)) +
            a)).re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_fineWeight_le (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m a
  have hbd : ∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)) z,
      ‖𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        (fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ sθ * x.1 l.dir) z l : ℂ)) +
            a)).re‖ ≤ C := fun x z ↦ by
    rw [norm_mul]
    calc _ ≤ 1 * C := mul_le_mul ?_ (by
            rw [Real.norm_eq_abs]
            exact (Complex.abs_re_le_norm _).trans (hC _)) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
    by_cases hz : z ∈ 𝓑 <;> simp [hz]
  have hcont : Continuous fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      ∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        (fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ sθ * x.1 l.dir) z l : ℂ)) +
            a)).re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
    continuous_of_dominated (bound := fun _ ↦ C)
      (fun x ↦ ((measurable_const.indicator h𝓑).mul
        (Complex.continuous_re.comp ((continuous_fineWeight _ _ _ _ εv q M m).comp
          ((continuous_pi fun l ↦ Complex.continuous_ofReal.comp ((continuous_apply l).comp
            (continuous_towerFieldOfBasis b k N _))).add
              continuous_const))).measurable).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ (hbd x)) (integrable_const C)
      (ae_of_all _ fun z ↦ continuous_const.mul (Complex.continuous_re.comp
        ((continuous_fineWeight _ _ _ _ εv q M m).comp
          ((continuous_pi fun l ↦ Complex.continuous_ofReal.comp ((continuous_apply l).comp
            ((continuous_towerFieldOfBasis_uncurry b k N).comp
              ((continuous_snd.add (continuous_pi fun l ↦ continuous_const.mul
                ((continuous_apply l.dir).comp continuous_fst))).prodMk
                continuous_const)))).add continuous_const))))
  exact ⟨hcont.measurable,
    C * (Measure.pi fun _ : TowerBasisIndex (Fin 3) L κ N k ↦ gaussianReal 0 1).real
      (towerBox (Fin 3) L (κ := κ) k N qb),
    fun x ↦ norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun z _ ↦ hbd x z⟩

/-- **The box density is real, and bounds the box integral of an event** (QED3_supplement.tex
l.5272–5273, "dividing by this positive number gives the probability `𝖯^{0,A+c_θ}(𝓑)`"): at real
data and every real mass, `Y(A) = ∫_{∏ Box_j} Re w_N`, and
`0 ≤ ∫_{∏ Box_j} 1_𝓑 Re w_N ≤ ∫_{∏ Box_j} Re w_N`. -/
theorem towerFineDensity_eq_ofReal_and_le (k N : ℕ) [NeZero N] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {M : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i) (m εv q : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ)
    (r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ)
    (𝓑 : Set (TowerBasisIndex (Fin 3) L κ N k → ℝ))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M m
        (fun l ↦ (r l : ℂ)) A =
      ((∫ z in towerBox (Fin 3) L (κ := κ) k N qb,
        (fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w
          ρ εv q M m ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N A z l : ℂ)) +
            fun l ↦ (r l : ℂ))).re ∂(Measure.pi fun _ ↦ gaussianReal 0 1) : ℝ) : ℂ) ∧
    0 ≤ ∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        (fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w
          ρ εv q M m ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N A z l : ℂ)) +
            fun l ↦ (r l : ℂ))).re ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ∧
    ∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        (fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w
          ρ εv q M m ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N A z l : ℂ)) +
            fun l ↦ (r l : ℂ))).re ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      ∫ z in towerBox (Fin 3) L (κ := κ) k N qb,
        (fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w
          ρ εv q M m ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N A z l : ℂ)) +
            fun l ↦ (r l : ℂ))).re ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  obtain ⟨C, hC⟩ := exists_norm_fineWeight_le (ZMod.torusCast (towerSize L N k))
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m (fun l ↦ (r l : ℂ))
  have hre := fineWeight_ofReal_add_ofReal_eq_re (towerSize L N k) hσ hw hρ hM m εv q
  have hcont : Continuous fun z ↦ fineWeight (ZMod.torusCast (towerSize L N k))
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
        ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N A z l : ℂ)) + fun l ↦ (r l : ℂ)) :=
    (continuous_fineWeight _ _ _ _ εv q M m).comp ((continuous_pi fun l ↦
      Complex.continuous_ofReal.comp ((continuous_apply l).comp
        (continuous_towerFieldOfBasis b k N A))).add continuous_const)
  have hi : Integrable (fun z ↦ (fineWeight (ZMod.torusCast (towerSize L N k))
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
        ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N A z l : ℂ)) + fun l ↦ (r l : ℂ))).re)
      ((Measure.pi fun _ : TowerBasisIndex (Fin 3) L κ N k ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κ) k N qb)) :=
    Integrable.of_bound (Complex.continuous_re.comp hcont).aestronglyMeasurable C
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hC _))
  have hind : ∀ z, 0 ≤ 𝓑.indicator (fun _ ↦ (1 : ℝ)) z ∧ 𝓑.indicator (fun _ ↦ (1 : ℝ)) z ≤ 1 :=
    fun z ↦ by by_cases hz : z ∈ 𝓑 <;> simp [hz]
  refine ⟨?_, integral_nonneg fun z ↦ mul_nonneg (hind z).1 (hre _ r).2,
    integral_mono_of_nonneg (ae_of_all _ fun z ↦ mul_nonneg (hind z).1 (hre _ r).2) hi
      (ae_of_all _ fun z ↦ mul_le_of_le_one_left (hre _ r).2 (hind z).2)⟩
  unfold towerFineDensity
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun z ↦ (hre _ r).1)

/-- **The identity of Step 7 of Proposition 6.2 for the measure `ν̄`** (QED3_supplement.tex
l.5269–5279: "Apply Lemma qcm:terminal-coordinate-observable with `Φ(A, ζ) = 1_𝓑(ζ)`, and
average over `θ`"): for the doubled spins of Hermitian `σ`, nonnegative weights, `ρ ≥ 0`,
`M - ρ/2 Σw > 0`, every real mass `m` and a real fine external field `r`, the twist average
`ν̄` of `ν^θ = w_N(A(F) + H_θ + r) γ_N`, with the fine twist `H_θ = L^{-k} s_θ θ` of a twist scale
`s_θ` (the print's `H_θ = θ/(qn)`, l.8300, at `s_θ = (qN)⁻¹`) (the image under `(θ, F) ↦ F` of
`((dθ/(2π)³) ⊗ γ_N).withDensity (Re w_N)`) is a finite measure, and for every Borel set `𝓑` of
the basis coordinates
`ν̄({ζ ∈ 𝓑} ∩ 𝔊) = ∫ χ_*(A) ∫_{∏ Box_j} 1_𝓑(ζ) Re w_N(A_0^↓(A + c_θ, ζ) + r) dμ_I(ζ)
  d((dθ/(2π)³) ⊗ 𝗆_*)(θ, A)`. -/
theorem twistAverage_fineWeight_law (hL : Odd L) (k N : ℕ) [NeZero N]
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ) {M : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i)
    (m εv q : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (sθ t : ℝ)
    (r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) :
    IsFiniteMeasure ((((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (fineWeight (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
          ((fun l ↦ ((towerTransversePotential (Fin 3) L k N x.2 l +
            ((L : ℝ) ^ k)⁻¹ * (sθ * x.1 l.dir) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))).re).map
        Prod.snd) ∧
    ∀ 𝓑 : Set (TowerBasisIndex (Fin 3) L κ N k → ℝ), MeasurableSet 𝓑 →
    ((((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (fineWeight (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
          ((fun l ↦ ((towerTransversePotential (Fin 3) L k N x.2 l +
            ((L : ℝ) ^ k)⁻¹ * (sθ * x.1 l.dir) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))).re).map
        Prod.snd).real
      ({F | towerBasisCoord (Fin 3) L b k N
          (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈ 𝓑} ∩
        towerGood (Fin 3) L b k N qb t) =
    ∫ x, (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 *
        ∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
          (fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
            ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ sθ * x.1 l.dir) z l : ℂ)) +
              fun l ↦ (r l : ℂ))).re
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
      ∂((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        (towerTerminalLaw (Fin 3) L k N)) := by
  classical
  have := (integral_cond_twistBox fun _ ↦ 0).1
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
  -- the σ-finiteness of `𝗆_*` by name (the instance search for it exceeds its size bound)
  have := IsFiniteMeasure.toSigmaFinite (towerTerminalLaw (Fin 3) L k N)
  obtain ⟨C, hC⟩ := exists_norm_fineWeight_le (ZMod.torusCast (towerSize L N k))
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m (fun l ↦ (r l : ℂ))
  have hre := fineWeight_ofReal_add_ofReal_eq_re (towerSize L N k) hσ hw hρ hM m εv q
  have hfm : Measurable fun x : (Fin 3 → ℝ) × EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      (fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
        εv q M m ((fun l ↦ ((towerTransversePotential (Fin 3) L k N x.2 l +
          ((L : ℝ) ^ k)⁻¹ * (sθ * x.1 l.dir) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))).re :=
    (Complex.continuous_re.comp ((continuous_fineWeight _ _ _ _ εv q M m).comp
      ((continuous_pi fun l ↦ Complex.continuous_ofReal.comp
        (((continuous_apply l).comp ((continuous_towerTransversePotential k N).comp
          continuous_snd)).add (continuous_const.mul (continuous_const.mul
            ((continuous_apply l.dir).comp continuous_fst))))).add continuous_const))).measurable
  obtain ⟨hfin, hK⟩ := isFiniteMeasure_and_measureReal_twistWithDensity (towerSize L N k) _ hfm
    (fun x ↦ (hre _ r).2) (fun x ↦ (Complex.re_le_norm _).trans (hC _))
  refine ⟨hfin, fun 𝓑 h𝓑 ↦ ?_⟩
  have hζ : Continuous fun F : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      towerBasisCoord (Fin 3) L b k N fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c) :=
    (continuous_towerBasisCoord b k N).comp
      (continuous_pi fun c ↦ (PiLp.continuous_apply 2 _ _).comp (continuous_towerCoordOf k N))
  have hG : MeasurableSet {F : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) |
      towerBasisCoord (Fin 3) L b k N (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈ 𝓑} :=
    hζ.measurable h𝓑
  have h𝔊 : MeasurableSet (towerGood (Fin 3) L b k N qb t) :=
    (isClosed_towerGood b k N qb t).measurableSet
  have hS := (isClosed_terminalSmall (ι := Fin 3) N t).measurableSet
  obtain ⟨hZm, CZ, hZb⟩ := measurable_and_exists_norm_le_setIntegral_towerBox k N
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b qb sθ εv q M m (fun l ↦ (r l : ℂ)) h𝓑
  rw [hK _ (hG.inter h𝔊),
    integral_prod _ (integrable_indicator_terminalSmall_mul (L := L) k N t hZm hZb)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  have h := setIntegral_towerGood_indicator_mul_fineWeight_eq hL k N
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b qb t h𝓑 εv q M m (fun l ↦ (r l : ℂ))
    (fun a ↦ sθ * θ a)
  refine Complex.ofReal_injective ?_
  rw [Set.inter_comm, ← setIntegral_indicator hG, ← integral_complex_ofReal,
    ← integral_complex_ofReal]
  refine (integral_congr_ae (ae_of_all _ fun F ↦ ?_)).trans
    (h.trans ?_)
  · by_cases hF : towerBasisCoord (Fin 3) L b k N
        (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈ 𝓑
    · rw [Set.indicator_of_mem (show F ∈ {F : EuclideanSpace ℝ
          (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) |
          towerBasisCoord (Fin 3) L b k N (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈ 𝓑}
          from hF), Set.indicator_of_mem hF, Complex.ofReal_one, one_mul]
      exact ((hre _ r).1).symm
    · rw [Set.indicator_of_notMem (show F ∉ {F : EuclideanSpace ℝ
          (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) |
          towerBasisCoord (Fin 3) L b k N (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈ 𝓑}
          from hF), Set.indicator_of_notMem hF, Complex.ofReal_zero, zero_mul]
  · rw [← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
    dsimp only
    by_cases hA : A ∈ terminalSmall (Fin 3) N t
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, one_mul, ← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [Complex.ofReal_mul]
      congr 1
      exact (hre _ r).1
    · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA, zero_mul, Complex.ofReal_zero]

/-- **`ν̄` as a measure, with the two identities of Step 7 of Proposition 6.2 in measure form**
(QED3_supplement.tex l.5269–5293): at the data of `twistAverage_fineWeight_law`, the twist
average `ν̄` (tied to its definition, the image of `((dθ/(2π)³) ⊗ γ_N).withDensity (Re w_N)`
under `(θ, F) ↦ F`) is a finite measure, and for every Borel set `𝓑` of the basis coordinates,
with `Y(θ, A) = Re Y(A + c_θ)` (`towerFineDensity`) and
`𝖯(θ, A) = Y(θ, A)⁻¹ ∫_{∏ Box_j} 1_𝓑 Re w_N` the probability `𝖯^{0,A+c_θ}(𝓑)`:
`ν̄({ζ ∈ 𝓑} ∩ 𝔊) = ∫ χ_* Y 𝖯 d((dθ/(2π)³) ⊗ 𝗆_*)` (`hident` of
`exists_mem_le_varpi_mul_of_twistAverage`), `ν̄(𝔊) = ∫ χ_* Y` (`hmass`), the integrability of
`χ_* Y 𝖯`, `χ_* Y` and `𝖯`, and `0 ≤ 𝖯 ≤ 1`. No positivity of `Y` is used: where `Y = 0` the
box integral of the event vanishes too. -/
theorem exists_twistAverage_measure_identity (hL : Odd L) (k N : ℕ) [NeZero N]
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ) {M : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i)
    (m εv q : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (sθ t : ℝ)
    (r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) :
    ∃ ν : Measure (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))),
      ν = (((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (fineWeight (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
          ((fun l ↦ ((towerTransversePotential (Fin 3) L k N x.2 l +
            ((L : ℝ) ^ k)⁻¹ * (sθ * x.1 l.dir) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))).re).map
        Prod.snd ∧ IsFiniteMeasure ν ∧
      ∀ 𝓑 : Set (TowerBasisIndex (Fin 3) L κ N k → ℝ), MeasurableSet 𝓑 →
      ∀ Y P : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℝ,
      (∀ x, Y x = (towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q
        M m (fun l ↦ (r l : ℂ)) (x.2 + fun l ↦ sθ * x.1 l.dir)).re) →
      (∀ x, P x = (∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
          (fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
            ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ sθ * x.1 l.dir) z l : ℂ)) +
              fun l ↦ (r l : ℂ))).re
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) / Y x) →
      ν.real ({F | towerBasisCoord (Fin 3) L b k N
          (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈ 𝓑} ∩
          towerGood (Fin 3) L b k N qb t) =
        ∫ x, (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 * Y x * P x
          ∂((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
            (towerTerminalLaw (Fin 3) L k N)) ∧
      ν.real (towerGood (Fin 3) L b k N qb t) =
        ∫ x, (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 * Y x
          ∂((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
            (towerTerminalLaw (Fin 3) L k N)) ∧
      Integrable (fun x ↦ (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 * Y x * P x)
        ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
          (towerTerminalLaw (Fin 3) L k N)) ∧
      Integrable (fun x ↦ (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 * Y x)
        ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
          (towerTerminalLaw (Fin 3) L k N)) ∧
      Integrable P ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
          (towerTerminalLaw (Fin 3) L k N)) ∧
      ∀ x, 0 ≤ P x ∧ P x ≤ 1 := by
  classical
  have := (integral_cond_twistBox fun _ ↦ 0).1
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
  obtain ⟨hfin, hid⟩ := twistAverage_fineWeight_law hL k N hσ hw hρ hM m εv q b qb sθ t r
  refine ⟨_, rfl, hfin, fun 𝓑 h𝓑 Y P hYd hPd ↦ ?_⟩
  have aux : ∀ {c z y : ℝ}, 0 ≤ z → z ≤ y → c * z = c * y * (z / y) := by
    intro c z y h0 h1
    rcases eq_or_ne y 0 with hy | hy
    · have hz : z = 0 := le_antisymm (hy ▸ h1) h0
      simp [hz, hy]
    · rw [mul_assoc, mul_div_assoc', mul_div_cancel_left₀ z hy]
  obtain ⟨hZm, CZ, hZb⟩ := measurable_and_exists_norm_le_setIntegral_towerBox k N
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b qb sθ εv q M m (fun l ↦ (r l : ℂ)) h𝓑
  obtain ⟨hZ1m, CZ1, hZ1b⟩ := measurable_and_exists_norm_le_setIntegral_towerBox k N
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b qb sθ εv q M m (fun l ↦ (r l : ℂ))
    MeasurableSet.univ
  simp only [Set.indicator_univ, one_mul] at hZ1m hZ1b
  have hpt := fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
    towerFineDensity_eq_ofReal_and_le k N hσ hw hρ hM m εv q b qb r 𝓑
      (x.2 + fun l ↦ sθ * x.1 l.dir)
  have hYx : ∀ x, Y x = ∫ z in towerBox (Fin 3) L (κ := κ) k N qb,
      (fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w
        ρ εv q M m ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ sθ * x.1 l.dir) z l :
          ℂ)) + fun l ↦ (r l : ℂ))).re ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := fun x ↦ by
    rw [hYd x, (hpt x).1, Complex.ofReal_re]
  have hP01 : ∀ x, 0 ≤ P x ∧ P x ≤ 1 := fun x ↦ by
    rw [hPd x, hYx x]
    exact ⟨div_nonneg (hpt x).2.1 ((hpt x).2.1.trans (hpt x).2.2),
      div_le_one_of_le₀ (hpt x).2.2 ((hpt x).2.1.trans (hpt x).2.2)⟩
  have hYm : Measurable Y := by
    convert hZ1m using 1
    exact funext hYx
  have hPm : Measurable P := by
    convert hZm.div hYm using 1
    exact funext hPd
  have hχYP : ∀ x, (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 *
      ∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        (fineWeight (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
          ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ sθ * x.1 l.dir) z l : ℂ)) +
            fun l ↦ (r l : ℂ))).re ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 * Y x * P x := fun x ↦ by
    rw [hPd x, hYx x]
    exact aux (hpt x).2.1 (hpt x).2.2
  have hχY : ∀ x, (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 *
      ∫ z in towerBox (Fin 3) L (κ := κ) k N qb,
        (fineWeight (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
          ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ sθ * x.1 l.dir) z l : ℂ)) +
            fun l ↦ (r l : ℂ))).re ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 * Y x := fun x ↦ by
    rw [hYx x]
  have h1 := hid Set.univ MeasurableSet.univ
  simp only [Set.mem_univ, Set.ofPred_true, Set.univ_inter, Set.indicator_univ, one_mul] at h1
  refine ⟨(hid 𝓑 h𝓑).trans (integral_congr_ae (ae_of_all _ hχYP)),
    h1.trans (integral_congr_ae (ae_of_all _ hχY)),
    (integrable_indicator_terminalSmall_mul k N t hZm hZb).congr (ae_of_all _ hχYP),
    (integrable_indicator_terminalSmall_mul k N t hZ1m hZ1b).congr (ae_of_all _ hχY),
    Integrable.of_bound hPm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_), hP01⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hP01 x).1]
  exact (hP01 x).2

/-- **The lower bound of `𝗆_*(|dA|_∞ ≤ r)` by (K22)** (QED3_supplement.tex l.5294–5298: the
curvatures `(dA_*)(pl)` are centred Gaussian under `γ_N` "so (K22) of Section 6 gives
`𝗆_*(|dA|_∞ ≤ r_1) ≥ erf(r_1/√2)^{3ℓ_⋆³}`"): each terminal curvature `curl A_*(p)` is a linear
functional of the standard Gaussian of the tower coordinates of norm at most `c_k`
(`norm_towerTerminalCurl_le`), so Šidák's inequality gives, for every `r`,
`𝗆_*(|curl A|_∞ ≤ c_k r) ≥ N(0, 1)[-r, r]^{#P}`, `#P = 3 N³` the plaquettes of the terminal
torus. The print's variance bound `1` is `c_k²` in the carrier's lattice units. -/
theorem pow_le_measureReal_terminalSmall (hL : Odd L) (k N : ℕ) [NeZero N] (r : ℝ) :
    (gaussianReal 0 1).real {z | |z| ≤ r} ^
        Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) ≤
      (towerTerminalLaw (Fin 3) L k N).real
        (terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * r)) := by
  have hm : MeasurableSet (terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * r)) :=
    (isClosed_terminalSmall (ι := Fin 3) N _).measurableSet
  rw [towerTerminalLaw_eq (ι := Fin 3) k N hL,
    map_measureReal_apply (continuous_towerTerminalField k N).measurable hm]
  exact pow_le_stdGaussian_real_setOf_forall_abs_le (fun p ↦ towerTerminalCurl (Fin 3) L k N p)
    (fun p ↦ norm_towerTerminalCurl_le k N hL p) r

/-- **The input `ν̄(1) ≤ ν̄(𝔊)/(1 - ε_3)` of Step 7 with the seam, at every real mass**
(QED3_supplement.tex l.5291, [QEDConstruction, Proposition 22.7, (22.45)]; QED3.tex 31a47c5
l.19151–19152): the measure `ν̄` of `exists_twistAverage_measure_step_seven` at the print's twist
scale `s_θ = (qN)⁻¹` (`H_θ = θ/(qn)`, l.8300) and the antiperiodic seam field `r = A_χ`,
`α_χ = π/q`, satisfies `ν̄(1) ≤ ν̄(𝔊)/(1 - ϖ₀)`, with
`ϖ₀ = 18 ℓ_*³ e^{-p_{0*}/2} + 6 ℓ_*³ e^{-(p_*-1)²/(2C₀²)}` (eq:interacting-complement-constants),
under the hypotheses of `twistAverage_towerGood_div_eq_measureReal` and `ϖ₀ < 1`. Proof: the twist
average does not see the seam (`twistAverage_fineWeight_add_chamberSeamField`), and the seam-free
ratio `ν̄(𝔊)/ν̄(1)` is the zero-flux probability `μ̄(𝔊) ≥ 1 - ϖ₀`
(`twistAverage_towerGood_div_eq_measureReal`). -/
theorem twistAverage_measureReal_univ_le_towerGood_div (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
    [NeZero N] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ CubicalCochain.cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p)
    (hϖ : 18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
      6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2)) < 1)
    (r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ)
    (hr : ∀ c, (r c : ℂ) = chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q) c)
    (ν : Measure (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))))
    (hν : ν = (((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (fineWeight (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
          ((fun c ↦ ((towerTransversePotential (Fin 3) L k N x.2 c +
            ((L : ℝ) ^ k)⁻¹ * ((q * N)⁻¹ * x.1 c.dir) : ℝ) : ℂ)) + fun c ↦ (r c : ℂ))).re).map
        Prod.snd) :
    ν.real Set.univ ≤ ν.real (towerGood (Fin 3) L b k N
        (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * p)) /
      (1 - (18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2)))) := by
  have := (integral_cond_twistBox fun _ ↦ 0).1
  have hq0 : q ≠ 0 := hq.ne'
  have hsc : ∀ a : ℝ, ((L : ℝ) ^ k)⁻¹ * ((q * N)⁻¹ * a) =
      a / (q * ((towerSize L N k : ℕ) : ℝ)) := fun a ↦ by
    rw [towerSize_eq]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring
  -- the weight with the seam is the weight at `H_θ = θ/(qn)` plus `0 + A_χ`
  have hfield : ∀ (θ : Fin 3 → ℝ)
      (G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))),
      ((fun c ↦ ((towerTransversePotential (Fin 3) L k N G c +
        ((L : ℝ) ^ k)⁻¹ * ((q * N)⁻¹ * θ c.dir) : ℝ) : ℂ)) + fun c ↦ (r c : ℂ)) =
      (fun c ↦ ((towerTransversePotential (Fin 3) L k N G c +
        θ c.dir / (q * ((towerSize L N k : ℕ) : ℝ)) : ℝ) : ℂ)) +
        (0 + chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q) := fun θ G ↦ by
    funext c
    simp only [Pi.add_apply, zero_add, hsc, hr]
  obtain ⟨C, hC⟩ := exists_norm_fineWeight_le (ZMod.torusCast (towerSize L N k))
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m (fun c ↦ (r c : ℂ))
  have hre := fineWeight_ofReal_add_ofReal_eq_re (towerSize L N k) hσ (fun i ↦ (hw i).le) hρ0
    hM₀ m εv q
  have hfm : Measurable fun x : (Fin 3 → ℝ) × EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      (fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
        εv q M₀ m ((fun c ↦ ((towerTransversePotential (Fin 3) L k N x.2 c +
          ((L : ℝ) ^ k)⁻¹ * ((q * N)⁻¹ * x.1 c.dir) : ℝ) : ℂ)) + fun c ↦ (r c : ℂ))).re :=
    (Complex.continuous_re.comp ((continuous_fineWeight _ _ _ _ εv q M₀ m).comp
      ((continuous_pi fun c ↦ Complex.continuous_ofReal.comp
        (((continuous_apply c).comp ((continuous_towerTransversePotential k N).comp
          continuous_snd)).add (continuous_const.mul (continuous_const.mul
            ((continuous_apply c.dir).comp continuous_fst))))).add continuous_const))).measurable
  obtain ⟨hfin, hK⟩ := isFiniteMeasure_and_measureReal_twistWithDensity (towerSize L N k) _ hfm
    (fun x ↦ (hre _ r).2) (fun x ↦ (Complex.re_le_norm _).trans (hC _))
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  -- `ν̄(S)` as the complex twist average of the seam-free weight
  have key : ∀ S, MeasurableSet S → (ν.real S : ℂ) =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ •
        ∫ G, ((S.indicator 1 G : ℝ) : ℂ) *
          fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
            w ρ εv q M₀ m (fun c ↦ ((towerTransversePotential (Fin 3) L k N G c +
              θ c.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
    intro S hS
    have hseam := twistAverage_fineWeight_add_chamberSeamField (towerSize L N k) hq0
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
      (((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL).restrict S)
      (continuous_towerTransversePotential (ι := Fin 3) (L := L) k N).measurable 0
    rw [hν, hK S hS, (integral_cond_twistBox _).2, Complex.ofReal_mul,
      ← integral_complex_ofReal, ← integral_const_mul]
    refine (setIntegral_congr_fun hbox fun θ _ ↦ ?_).trans
      (hseam.trans (setIntegral_congr_fun hbox fun θ _ ↦ ?_))
    · rw [Complex.real_smul, ← integral_complex_ofReal]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
      exact (hre _ r).1.symm.trans (congrArg (fineWeight (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m) (hfield θ G))
    · congr 1
      rw [← integral_indicator hS]
      refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
      by_cases hG : G ∈ S
      · simp only [Set.indicator_of_mem hG, Pi.one_apply, Complex.ofReal_one, one_mul, add_zero]
      · simp only [Set.indicator_of_notMem hG, Complex.ofReal_zero, zero_mul]
  have h𝔊 := (isClosed_towerGood (ι := Fin 3) (L := L) b k N
    (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
    (towerCurlScale L (Fin 3) k * p)).measurableSet
  obtain ⟨hrat, hlo, -⟩ := twistAverage_towerGood_div_eq_measureReal hL hL2 k N b hq hσ hσσ hw
    hρ0 hρ1 M₀ m εv hM₀ f hf hl hk hm hv h28 hC₀ hp
  have hU := key Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, Pi.one_apply, Complex.ofReal_one, one_mul] at hU
  rw [← key _ h𝔊, ← hU, ← Complex.ofReal_div] at hrat
  have hlo' := hlo.trans_eq (Complex.ofReal_injective hrat).symm
  have ha0 : 0 ≤ ν.real (towerGood (Fin 3) L b k N
      (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * p)) :=
    measureReal_nonneg
  have hpos := sub_pos.2 hϖ
  rcases (measureReal_nonneg (μ := ν) (s := Set.univ)).eq_or_lt with hb | hb
  · rw [← hb]
    exact div_nonneg ha0 hpos.le
  · rw [le_div_iff₀ hpos]
    rw [le_div_iff₀ hb] at hlo'
    linarith only [hlo']

/-- **The terminal law is carried by the coclosed mean-zero fields** (QED3_supplement.tex l.5280:
`𝗆_*` is "a measure carried by `V_t(T⁰_{k_⋆})`"): `𝗆_*`-almost every terminal field has mean zero
and divergence zero (`ae_dirMean_eq_zero_towerTerminalLaw`,
`LatticeGauge.Abelian.divergence_towerTerminalRoot_mulVec`). -/
theorem ae_dirMean_eq_zero_and_divergence_eq_zero_towerTerminalLaw (hL : Odd L) (k N : ℕ)
    [NeZero N] :
    ∀ᵐ A ∂(towerTerminalLaw (Fin 3) L k N),
      dirMean A = 0 ∧ LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 := by
  have hdiv : Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      LatticeGauge.Abelian.divergence (Pi.single · 1) A :=
    LinearMap.continuous_of_finiteDimensional _
  have hmeas : MeasurableSet {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ |
      LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0} :=
    (isClosed_eq hdiv continuous_const).measurableSet
  refine (ae_dirMean_eq_zero_towerTerminalLaw hL k N).and ?_
  rw [towerTerminalLaw_eq k N hL,
    ae_map_iff (continuous_towerTerminalField k N).aemeasurable hmeas]
  exact ae_of_all _ fun x ↦ LatticeGauge.Abelian.divergence_towerTerminalRoot_mulVec k _

/-- **Step 7 of Proposition 6.2 on the native objects, in the print's twist units**
(QED3_supplement.tex l.5269–5310; Definition qcm:zero-flux-law l.8293–8306): at the data of
`twistAverage_fineWeight_law` with the twist scale `s_θ` (the fine twist `L^{-k} s_θ θ`; at
`s_θ = (q N)⁻¹` it is the print's `H_θ = θ/(q n)`, `n = L^k N`, l.8300, with `θ` the holonomy),
`0 < r_1 ≤ 2π` and `c_k r_1 ≤ t` (the print's `r_1 ≤ 1 ≤ p_⋆` of l.5293 in lattice units), the
twist average `ν̄` (tied to its definition) satisfies: for every Borel set `𝓑` of the basis
coordinates, with `Y(θ, A) = Re Y(A + c_θ)` and `𝖯 = Y⁻¹ ∫_{∏ Box_j} 1_𝓑 Re w_N` as in
`exists_twistAverage_measure_identity`, if at every pair of the print's domain (`χ_*(A) = 1`, `A`
of mean zero) `Y = K Rtw (1 + vrem)` with one constant `K > 0` (the carrier's normaliser of the
terminal density), `|vrem| ≤ ε_1 < 1`, `Rtw > 0` and `|log Rtw| ≤ c_tw` (l.5286–5290,
[QEDConstruction, Propositions 10.4, 22.1–22.6, Theorem 22.2]), `ε_3 < 1` and
`ν̄(1) ≤ ν̄(𝔊)/(1 - ε_3)` ([QEDConstruction, Proposition 22.7, (22.45)], l.5291), then some pair
`(θ, A)` of the print's set `𝖭` (l.5292 in lattice units: `θ ∈ [π - r_1, π]³`,
`|curl A| ≤ c_k r_1`, `A` coclosed of mean zero) has `𝖯^{0,A+c_θ}(𝓑) ≤ ϖ μ̄(𝓑)`, `μ̄ = ν̄/ν̄(1)`,
with the print's `ϖ = (1 + ε_1) e^{2 c_tw} ((1 - ε_1)(1 - ε_3))⁻¹ (2π/r_1)³ erf(r_1/√2)^{-3ℓ_⋆³}`
(l.5305–5307; `N(0, 1)[-r_1, r_1] = erf(r_1/√2)` and `#P = 3 N³`). The identities, the
integrability and the mass of `𝖭` are discharged on `ν̄` (`exists_twistAverage_measure_identity`,
`pow_le_measureReal_terminalSmall`, `ae_dirMean_eq_zero_and_divergence_eq_zero_towerTerminalLaw`);
the premises left are the inputs the print quotes from [QEDConstruction], asked on the print's
domain only. -/
theorem exists_twistAverage_measure_step_seven (hL : Odd L) (k N : ℕ) [NeZero N]
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ) {M : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i)
    (m εv q : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (sθ : ℝ)
    {t r₁ : ℝ} (hr₀ : 0 < r₁) (hr : r₁ ≤ 2 * Real.pi)
    (hrt : towerCurlScale L (Fin 3) k * r₁ ≤ t)
    (r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) :
    ∃ ν : Measure (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))),
      ν = (((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (fineWeight (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
          ((fun l ↦ ((towerTransversePotential (Fin 3) L k N x.2 l +
            ((L : ℝ) ^ k)⁻¹ * (sθ * x.1 l.dir) : ℝ) : ℂ)) + fun l ↦ (r l : ℂ))).re).map
        Prod.snd ∧
      ∀ 𝓑 : Set (TowerBasisIndex (Fin 3) L κ N k → ℝ), MeasurableSet 𝓑 →
      ∀ Y P Rtw vrem : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℝ,
      ∀ {K ε₁ ε₃ ctw : ℝ},
      (∀ x, Y x = (towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q
        M m (fun l ↦ (r l : ℂ)) (x.2 + fun l ↦ sθ * x.1 l.dir)).re) →
      (∀ x, P x = (∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
          (fineWeight (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
            ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ sθ * x.1 l.dir) z l :
              ℂ)) + fun l ↦ (r l : ℂ))).re
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) / Y x) →
      0 < K →
      (∀ x, x.2 ∈ terminalSmall (Fin 3) N t → dirMean x.2 = 0 →
        Y x = K * (Rtw x * (1 + vrem x)) ∧ |vrem x| ≤ ε₁ ∧ 0 < Rtw x ∧
          |Real.log (Rtw x)| ≤ ctw) →
      ε₁ < 1 → ε₃ < 1 →
      ν.real Set.univ ≤ ν.real (towerGood (Fin 3) L b k N qb t) / (1 - ε₃) →
      ∃ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - r₁) Real.pi) ×ˢ
          (terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * r₁) ∩
            {A | dirMean A = 0 ∧ LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0}),
        P x ≤ (1 + ε₁) * Real.exp (2 * ctw) / ((1 - ε₁) * (1 - ε₃)) *
          (2 * Real.pi / r₁) ^ 3 *
          ((gaussianReal 0 1).real {z | |z| ≤ r₁} ^
            Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)))⁻¹ *
          (ν.real {F | towerBasisCoord (Fin 3) L b k N
            (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈ 𝓑} / ν.real Set.univ) := by
  classical
  obtain ⟨ν, hν, hfin, hid⟩ :=
    exists_twistAverage_measure_identity hL k N hσ hw hρ hM m εv q b qb sθ t r
  refine ⟨ν, hν, fun 𝓑 h𝓑 Y P Rtw vrem K ε₁ ε₃ ctw hYd hPd hK hYR hε₁ hε₃ hνg ↦ ?_⟩
  have := hfin
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
  -- the σ-finiteness of `𝗆_*` by name (the instance search for it exceeds its size bound)
  have := IsFiniteMeasure.toSigmaFinite (towerTerminalLaw (Fin 3) L k N)
  have hc := towerCurlScale_pos (L := L) (ι := Fin 3) k
  have ht : 0 ≤ t := (mul_pos hc hr₀).le.trans hrt
  -- `ε_1 ≥ 0` and `c_tw ≥ 0`, read at the pair `(0, 0)` of the domain
  obtain ⟨-, hv₀, -, hR₀⟩ := hYR ((0 : Fin 3 → ℝ), (0 : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (fun p ↦ by simp [ht]) (funext fun μ ↦ by simp [dirMean])
  have hε₀ : 0 ≤ ε₁ := (abs_nonneg _).trans hv₀
  have hctw : 0 ≤ ctw := (abs_nonneg _).trans hR₀
  -- the data off the domain: `Rtw' = 1`, `vrem' = 0`
  obtain ⟨Rtw', hRtw'⟩ : ∃ f : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℝ,
      f = fun x ↦ if x.2 ∈ terminalSmall (Fin 3) N t ∧ dirMean x.2 = 0 then Rtw x else 1 :=
    ⟨_, rfl⟩
  obtain ⟨vrem', hvrem'⟩ : ∃ f : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℝ,
      f = fun x ↦ if x.2 ∈ terminalSmall (Fin 3) N t ∧ dirMean x.2 = 0 then vrem x else 0 :=
    ⟨_, rfl⟩
  have hRx : ∀ x, Rtw' x =
      if x.2 ∈ terminalSmall (Fin 3) N t ∧ dirMean x.2 = 0 then Rtw x else 1 := fun x ↦ by
    rw [hRtw']
  have hvx : ∀ x, vrem' x =
      if x.2 ∈ terminalSmall (Fin 3) N t ∧ dirMean x.2 = 0 then vrem x else 0 := fun x ↦ by
    rw [hvrem']
  have hvr : ∀ x, |vrem' x| ≤ ε₁ := fun x ↦ by
    rw [hvx x]
    split_ifs with h
    · exact (hYR x h.1 h.2).2.1
    · rw [abs_zero]
      exact hε₀
  have hR0' : ∀ x, 0 < Rtw' x := fun x ↦ by
    rw [hRx x]
    split_ifs with h
    · exact (hYR x h.1 h.2).2.2.1
    · exact one_pos
  have hR' : ∀ x, |Real.log (Rtw' x)| ≤ ctw := fun x ↦ by
    rw [hRx x]
    split_ifs with h
    · exact (hYR x h.1 h.2).2.2.2
    · rw [Real.log_one, abs_zero]
      exact hctw
  -- `χ_* Y = K χ_* Y'` almost everywhere: the terminal fields have mean zero
  have hae : ∀ᵐ x ∂((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
      (towerTerminalLaw (Fin 3) L k N)), dirMean x.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_dirMean_eq_zero_towerTerminalLaw hL k N)
  have hYY : ∀ᵐ x ∂((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
      (towerTerminalLaw (Fin 3) L k N)),
      (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 * (Rtw' x * (1 + vrem' x)) =
        K⁻¹ * ((terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 * Y x) := by
    filter_upwards [hae] with x hx
    by_cases hs : x.2 ∈ terminalSmall (Fin 3) N t
    · rw [Set.indicator_of_mem hs, one_mul, one_mul, hRx x, hvx x, ite_eq_left ⟨hs, hx⟩,
        ite_eq_left ⟨hs, hx⟩, (hYR x hs hx).1, ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
    · rw [Set.indicator_of_notMem hs, zero_mul, zero_mul, mul_zero]
  obtain ⟨h1, h2, hYP, hYi, hPi, hP01⟩ := hid 𝓑 h𝓑 Y P hYd hPd
  -- the measure `K⁻¹ ν̄`
  obtain ⟨ν', hν'⟩ : ∃ μ' : Measure (EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))),
      μ' = (Real.toNNReal K⁻¹) • ν := ⟨_, rfl⟩
  have hν'f : IsFiniteMeasure ν' := by
    rw [hν']
    infer_instance
  have hν'r : ∀ S, ν'.real S = K⁻¹ * ν.real S := fun S ↦ by
    rw [hν', measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (inv_nonneg.2 hK.le)]
  have hYP' : Integrable (fun x ↦ (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 *
      (Rtw' x * (1 + vrem' x)) * P x)
      ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        (towerTerminalLaw (Fin 3) L k N)) :=
    (hYP.const_mul K⁻¹).congr (by
      filter_upwards [hYY] with x hx
      rw [hx]
      ring)
  have hYi' : Integrable (fun x ↦ (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 *
      (Rtw' x * (1 + vrem' x)))
      ((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        (towerTerminalLaw (Fin 3) L k N)) :=
    (hYi.const_mul K⁻¹).congr (by
      filter_upwards [hYY] with x hx
      rw [hx])
  have hident : ν'.real ({F | towerBasisCoord (Fin 3) L b k N
      (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈ 𝓑} ∩ towerGood (Fin 3) L b k N qb t) =
      ∫ x, (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 *
        (Rtw' x * (1 + vrem' x)) * P x
        ∂((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
          (towerTerminalLaw (Fin 3) L k N)) := by
    rw [hν'r, h1, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hYY] with x hx
    rw [hx]
    ring
  have hmass : ν'.real (towerGood (Fin 3) L b k N qb t) =
      ∫ x, (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2 *
        (Rtw' x * (1 + vrem' x))
        ∂((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
          (towerTerminalLaw (Fin 3) L k N)) := by
    rw [hν'r, h2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hYY] with x hx
    rw [hx]
  have hνg' : ν'.real Set.univ ≤ ν'.real (towerGood (Fin 3) L b k N qb t) / (1 - ε₃) := by
    rw [hν'r, hν'r, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hνg (inv_nonneg.2 hK.le)
  -- the set `𝖭` in lattice units and its `𝗆_*`-mass
  have hdm : Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦ dirMean A := by
    refine continuous_pi fun μ ↦ ?_
    simp only [dirMean]
    exact continuous_const.mul (continuous_finsetSum _ fun z _ ↦ continuous_apply _)
  have hdiv : Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      LatticeGauge.Abelian.divergence (Pi.single · 1) A :=
    LinearMap.continuous_of_finiteDimensional _
  have hV : MeasurableSet {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ |
      dirMean A = 0 ∧ LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0} :=
    ((isClosed_eq hdm continuous_const).inter (isClosed_eq hdiv continuous_const)).measurableSet
  have hS := (isClosed_terminalSmall (ι := Fin 3) N
    (towerCurlScale L (Fin 3) k * r₁)).measurableSet.inter hV
  have hTV : (towerTerminalLaw (Fin 3) L k N).real
      (terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * r₁) ∩
        {A | dirMean A = 0 ∧ LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0}) =
      (towerTerminalLaw (Fin 3) L k N).real
        (terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * r₁)) := by
    rw [measureReal_def, measureReal_def, measure_inter_conull]
    rw [Set.compl_ofPred]
    exact ae_iff.1 (ae_dirMean_eq_zero_and_divergence_eq_zero_towerTerminalLaw hL k N)
  have hmS := pow_pos (gaussianReal_real_abs_le_pos hr₀)
    (Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)))
  have hSm := (pow_le_measureReal_terminalSmall hL k N r₁).trans_eq hTV.symm
  obtain ⟨x, hx, hle⟩ := exists_mem_twistCorner_le_varpi_mul (towerTerminalLaw (Fin 3) L k N) ν'
    (towerGood (Fin 3) L b k N qb t) {F | towerBasisCoord (Fin 3) L b k N
      (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈ 𝓑} hS
    (fun x ↦ (terminalSmall (Fin 3) N t).indicator (fun _ ↦ (1 : ℝ)) x.2)
    (fun x ↦ Rtw' x * (1 + vrem' x)) P Rtw' vrem' hr₀ hr
    (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun x ↦ by by_cases h : x.2 ∈ terminalSmall (Fin 3) N t <;> simp [h])
    (fun x hx ↦ Set.indicator_of_mem (show x.2 ∈ terminalSmall (Fin 3) N t from
      fun p ↦ (hx.2.1 p).trans hrt) _) (fun x ↦ (hP01 x).1) (fun _ ↦ rfl) hvr hR0' hR' hε₁ hε₃
    hYP' hYi' hPi.integrableOn hident hmass hνg' hmS hSm
  refine ⟨x, hx, hle.trans_eq ?_⟩
  rw [hν'r, hν'r, mul_div_mul_left _ _ (inv_ne_zero hK.ne')]

end AbelianGauge

open MeasureTheory ProbabilityTheory Matrix LatticeGauge LatticeGauge.Abelian AbelianGauge in
/-- The law `ν̄` of Step 7 is a finite measure at the doubled spins of `σ = 1`, unit weights,
`M = 3`, the negative mass `m = -1/2`, `L = 3`, depth one, `N = 2`, unit radii and the real fine
field `r(l) = dir l`. -/
example {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) 3)) :
    IsFiniteMeasure ((((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize 3 2 1))).map
          (exactCurvatureSpace (Fin 3) (towerSize 3 2 1)).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (fineWeight (ZMod.torusCast (towerSize 3 2 1))
          (fun μ ↦ fromBlocks ((fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) μ) 0 0
            (-(fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) μ)) (fun _ ↦ 1) 1 0 1 3 (-1 / 2)
          ((fun l ↦ ((towerTransversePotential (Fin 3) 3 1 2 x.2 l +
            ((3 : ℝ) ^ 1)⁻¹ * (1 / 2 * x.1 l.dir) : ℝ) : ℂ)) +
              fun l ↦ (((l.dir : ℕ) : ℝ) : ℂ))).re).map Prod.snd) :=
  (twistAverage_fineWeight_law (L := 3) (by decide) 1 2 (fun _ ↦ isHermitian_one)
    (fun _ ↦ zero_le_one) zero_le_one (M := 3) (by norm_num) (-1 / 2) 0 1 b (fun _ ↦ 1) (1 / 2) 1
    (fun l ↦ ((l.dir : ℕ) : ℝ))).1

open MeasureTheory ProbabilityTheory Matrix LatticeGauge LatticeGauge.Abelian AbelianGauge in
/-- The fine weight at a real field plus a real external field is a nonnegative real at the
doubled spins of `σ = 1`, unit weights, `M = 3` and the mass `m = -5`, at which the numerator
lattice mass `M + m - ρ/2 Σw = -4` is negative. -/
example : 0 ≤ (fineWeight (ZMod.torusCast 2)
      (fun μ ↦ fromBlocks ((fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) μ) 0 0
        (-(fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) μ)) (fun _ ↦ 1) 1 0 1 3 (-5)
      ((fun l ↦ (((l.dir : ℕ) : ℝ) : ℂ)) + fun _ ↦ ((1 : ℝ) : ℂ))).re :=
  (fineWeight_ofReal_add_ofReal_eq_re 2 (σ := fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (fun _ ↦ isHermitian_one) (fun _ ↦ zero_le_one) zero_le_one (M := 3) (by norm_num) (-5) 0 1
    (fun l ↦ ((l.dir : ℕ) : ℝ)) fun _ ↦ 1).2

open MeasureTheory ProbabilityTheory Matrix LatticeGauge LatticeGauge.Abelian AbelianGauge in
/-- `ν̄` and its two identities at the doubled spins of `σ = 1`, unit weights, `M = 3`, the
negative mass `m = -1/2`, `L = 3`, depth one, `N = 2`, unit radii, the real fine field
`r(l) = dir l`: `ν̄(𝔊) = ∫ χ_* Y` for every `Y` equal to the
real part of the box density (the event `𝓑 = univ`). -/
example {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) 3)) :
    ∃ ν : Measure (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize 3 2 1)) (Fin 3))),
      IsFiniteMeasure ν ∧ ∀ Y : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod 2) (Fin 3) → ℝ) → ℝ,
        (∀ x, Y x = (towerFineDensity 3
          (fun μ ↦ fromBlocks ((fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) μ) 0 0
            (-(fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) μ)) (fun _ ↦ 1) 1 b 1 2
          (fun _ ↦ 1) 0 1 3 (-1 / 2) (fun l ↦ (((l.dir : ℕ) : ℝ) : ℂ))
          (x.2 + fun l ↦ 1 / 2 * x.1 l.dir)).re) →
        ν.real (towerGood (Fin 3) 3 b 1 2 (fun _ ↦ 1) 1) =
          ∫ x, (terminalSmall (Fin 3) 2 1).indicator (fun _ ↦ (1 : ℝ)) x.2 * Y x
            ∂((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
              (towerTerminalLaw (Fin 3) 3 1 2)) := by
  obtain ⟨ν, -, hν, hid⟩ := exists_twistAverage_measure_identity (L := 3) (by decide) 1 2
    (σ := fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ isHermitian_one)
    (fun _ ↦ zero_le_one) zero_le_one (M := 3) (by norm_num) (-1 / 2) 0 1 b (fun _ ↦ 1) (1 / 2) 1
    (fun l ↦ ((l.dir : ℕ) : ℝ))
  exact ⟨ν, hν, fun Y hY ↦ (hid Set.univ MeasurableSet.univ Y _ hY fun _ ↦ rfl).2.1⟩

open MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian AbelianGauge in
/-- (K22) at the terminal torus of side `2`, `L = 3`, depth one and `r = 1`: the bound is
positive (`gaussianReal_real_abs_le_pos`). -/
example : 0 < (gaussianReal 0 1).real {z | |z| ≤ 1} ^
      Fintype.card (LatticePlaquette (Fin 3 → ZMod 2) (Fin 3)) ∧
    (gaussianReal 0 1).real {z | |z| ≤ 1} ^
        Fintype.card (LatticePlaquette (Fin 3 → ZMod 2) (Fin 3)) ≤
      (towerTerminalLaw (Fin 3) 3 1 2).real
        (terminalSmall (Fin 3) 2 (towerCurlScale 3 (Fin 3) 1 * 1)) :=
  ⟨pow_pos (gaussianReal_real_abs_le_pos one_pos) _,
    pow_le_measureReal_terminalSmall (L := 3) (by decide) 1 2 1⟩

/-- info: 'AbelianGauge.fineWeight_ofReal_add_ofReal_eq_re'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.fineWeight_ofReal_add_ofReal_eq_re

/-- info: 'AbelianGauge.isFiniteMeasure_and_measureReal_twistWithDensity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.isFiniteMeasure_and_measureReal_twistWithDensity

/-- info: 'AbelianGauge.integrable_indicator_terminalSmall_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrable_indicator_terminalSmall_mul

/-- info: 'AbelianGauge.measurable_and_exists_norm_le_setIntegral_towerBox'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.measurable_and_exists_norm_le_setIntegral_towerBox

/-- info: 'AbelianGauge.towerFineDensity_eq_ofReal_and_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerFineDensity_eq_ofReal_and_le

/-- info: 'AbelianGauge.twistAverage_fineWeight_law'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.twistAverage_fineWeight_law

/-- info: 'AbelianGauge.exists_twistAverage_measure_identity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_twistAverage_measure_identity

/-- info: 'AbelianGauge.exists_twistAverage_measure_step_seven'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_twistAverage_measure_step_seven

/-- info: 'AbelianGauge.pow_le_measureReal_terminalSmall'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.pow_le_measureReal_terminalSmall

/-- info: 'LatticeGauge.Abelian.towerTerminalRoot_mulVec_eq_zero_of_curl_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerTerminalRoot_mulVec_eq_zero_of_curl_eq_zero

/-- info: 'LatticeGauge.Abelian.divergence_towerTerminalRoot_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.divergence_towerTerminalRoot_mulVec

/-- info: 'AbelianGauge.ae_dirMean_eq_zero_and_divergence_eq_zero_towerTerminalLaw'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.ae_dirMean_eq_zero_and_divergence_eq_zero_towerTerminalLaw

/-- info: 'AbelianGauge.twistAverage_measureReal_univ_le_towerGood_div'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.twistAverage_measureReal_univ_le_towerGood_div
