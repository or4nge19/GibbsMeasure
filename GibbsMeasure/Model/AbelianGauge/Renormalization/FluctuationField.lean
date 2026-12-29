/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructedSecondActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ScaledCorrection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SecondLocalization
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuation
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceBasis
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedLink
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.BoxLaw

/-!
# The connected logarithm at NLM1's localized fluctuation activity

[NL1, §6–§7]: `E_k^#(m, 𝓔)` is the connected logarithm `E^#` of Proposition 6.1
(`AbelianGauge.fluctuationLogarithm`) at the local terms `V = F`, the localized fluctuation
activity of eq:rgnl-finite-activity as a continuous function of the photon box variables.

* `ExteriorAlgebra.WeightedEven.liftContinuous`: the continuous even lift of a family of exterior
  elements (the family itself when its coefficients are continuous and its values even,
  `val_liftContinuous`; `0` otherwise). Its sup norm is at most the coefficient norms
  (`norm_liftContinuous_le`), and it is local when the family is (`liftContinuous_mem_fieldLocal`),
  with no continuity hypothesis.
* `LatticeGauge.Abelian.weakenedBasisFluctuation`: the weakened photon fluctuation
  `Z(s, s'; z) = H(s) C C^{1/2}(s') z` of the coordinates `z` in the orthonormal basis
  `E = sliceBasis` of [MB1, §3.2], the root weakened in these coordinates ([MB1,
  eq:photon-weakened-definitions]); at `s' = 1` it is `H(s) C_link C_k^{1/2} E z`
  (`weakenedFluctuation_one`).
* `AbelianGauge.fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_liftContinuous`:
  [NL1, Proposition 6.1] at its hypotheses for the lifts of local families.
* `AbelianGauge.chamberFluctuationLogarithm`: NLM1's `E_k^#` at the chamber objects: the local
  terms are `chamberFiniteActivity` (`F(Y)`, eq:rgnl-finite-activity) at the weakened photon field
  of the box coordinates `z ∈ ∏ [-p₀, p₀]`, the fluctuation laws are `μ_I` (unit covariance) and the
  normalized box laws `boxGaussian p₀`.
* `AbelianGauge.fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm`: reduction
  of the identity eq:rgnl-log-identity and the bound eq:rgnl-log-bound for `E_k^#` to two premises
  on `F`: the bound eq:rgnl-F-bound at every box point
  (`weightedCoeffNorm_reconstructedSecondActivity_le` at the field `weakenedBasisFluctuation z`,
  whose photon hypotheses are MBM1's domain preservation) and the locality of
  [NL1, prop:rgnl-finite-locality] (fluctuation indices and box coordinates over `Y`). The
  locality is proved and used (`chamberFiniteActivity_mem_localSubalgebra` under the cube
  assignment `hblk`, `dependsOn_chamberFiniteActivity_box` under the labels `hlblk`); the bound
  instance is owed (AUDIT-2 M3).
* `AbelianGauge.activityNorm_reblockFamily_chamberFluctuationLogarithm_le`: the norm clause of
  [NL1, Proposition 8.1] for `E_k^* = 𝓛 E_k^#`, reduced to the same premises at every scaled pair.
* Toward the fluctuation-index locality: `Localization.interpolate_mem`, `localize_mem`
  (localizations of families with values in additive subgroups),
  `ExteriorAlgebra.fluctuationShift_map_inr_mem_localSubalgebra`, `pairMap_single_apply_eq_zero`
  and `localize_secondFamily_mem_localSubalgebra`: reduction of "fluctuation indices only in `Y`"
  for the second localization to the leg locality of the old activities and the column supports
  of the fluctuation field `W_k^#(s'', B)` at parameters vanishing off `Y`;
  `AffineSignedPerm.evalMatrix_barWeakenedMeanField_eq_zero` (the barred columns),
  `AffineSignedPerm.exists_blk_of_nested` (nested blocks give the cube assignment) and
  `AbelianGauge.chamberFiniteActivity_mem_localSubalgebra`: the fluctuation indices of `F(Y)` lie
  over `Y` at the chamber objects, for every photon field and incoming activities.
* The box-coordinate locality of [NL1, prop:rgnl-finite-locality]:
  `LatticeGauge.Abelian.dependsOn_weakenedBasisFluctuation` (the photon field reads `z(Υ')` only
  for `St(Υ')` in the cells of the active root parameters), `Localization.interpolate_congr`,
  `localize_congr`, `AbelianGauge.firstActivity_congr`, `finiteActivity_congr`,
  `weakenedFirstFamily_congr`, and
  `AbelianGauge.dependsOn_chamberFiniteActivity_weakenedBasisFluctuation`: `F(Y)` reads the box
  coordinates `z(Υ)` only with `St(Υ)` in `M`-cubes of `Y`; in the form of the assembly
  (`hdep`, labels `lblk Υ` among the `M`-cubes of `St(Υ)`, `exists_lblk`)
  `dependsOn_chamberFiniteActivity_box`.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.3
  (eq:rg-step-photon-fields, eq:rg-step-box-normalization), §5.2 (eq:rgnl-finite-activity), §6
  (Proposition 6.1), §7.
* [MB1] *Maxwell block analysis* (`MBM1.tex`), §3.2, §5.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace ExteriorAlgebra.WeightedEven

section Lift

variable {I M X : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  (b : Module.Basis I ℂ M) (w : I → ℝ) [Fact (∀ i, 0 < w i)] [TopologicalSpace X]

/-- **The continuous even lift** of a family `f` of elements of the exterior algebra: the
continuous map into `WeightedEven b w` with values `f x` if there is one, and `0` otherwise. -/
def liftContinuous (f : X → ExteriorAlgebra ℂ M) : C(X, WeightedEven b w) :=
  open Classical in
  if h : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f x then h.choose else 0

variable {b w}

theorem val_liftContinuous_of_exists {f : X → ExteriorAlgebra ℂ M}
    (h : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f x) (x : X) :
    val b w (liftContinuous b w f x) = f x := by
  simp only [liftContinuous, h, ↓reduceDIte]
  exact h.choose_spec x

/-- **A family with continuous coefficients and even values lifts**: `val (lift f x) = f x`. -/
theorem val_liftContinuous {f : X → ExteriorAlgebra ℂ M}
    (hf : ∀ S, Continuous fun x ↦ b.ExteriorAlgebra.repr (f x) S)
    (he : ∀ x, f x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ M)) (x : X) :
    val b w (liftContinuous b w f x) = f x := by
  let g : X → WeightedEven b w := fun x ↦ ⟨f x, he x⟩
  refine val_liftContinuous_of_exists ⟨⟨g, ?_⟩, fun _ ↦ rfl⟩ x
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have hd : ∀ x, dist (g x) (g x₀) =
      ∑ S : Finset I, ‖b.ExteriorAlgebra.repr (f x) S - b.ExteriorAlgebra.repr (f x₀) S‖ *
        ∏ i ∈ S, w i := fun x ↦ by
    rw [dist_eq_norm, norm_def, map_sub]
    simp only [weightedCoeffNorm, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    rfl
  have hc : Continuous fun x ↦ ∑ S : Finset I,
      ‖b.ExteriorAlgebra.repr (f x) S - b.ExteriorAlgebra.repr (f x₀) S‖ * ∏ i ∈ S, w i :=
    continuous_finsetSum _ fun S _ ↦ ((hf S).sub continuous_const).norm.mul continuous_const
  have h0 := hc.tendsto x₀
  simp only [sub_self, norm_zero, zero_mul, sum_const_zero] at h0
  exact h0.congr fun x ↦ (hd x).symm

/-- **The lift is bounded by the coefficient norms of the family**: on a compact space, if
`‖f x‖_w ≤ C` for every `x` and `0 ≤ C`, then `‖liftContinuous f‖ ≤ C` (no continuity needed:
otherwise the lift is `0`). -/
theorem norm_liftContinuous_le [CompactSpace X] {f : X → ExteriorAlgebra ℂ M} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x, weightedCoeffNorm b w (f x) ≤ C) :
    ‖liftContinuous b w f‖ ≤ C := by
  refine (ContinuousMap.norm_le _ hC).2 fun x ↦ ?_
  by_cases h : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f x
  · rw [norm_def, val_liftContinuous_of_exists h]
    exact hf x
  · have h0 : liftContinuous b w f = 0 := by simp only [liftContinuous, h, ↓reduceDIte]
    rw [h0, ContinuousMap.zero_apply, norm_zero]
    exact hC

/-- **The lift of a local family is local**: if every `f Φ` lies in the local subalgebra of the
modes over `Y` and `f` depends only on the field coordinates over `Y`, then
`liftContinuous f ∈ fieldLocal Y`. -/
theorem liftContinuous_mem_fieldLocal {κ N J B L : Type*} [Fintype κ] [LinearOrder κ]
    [AddCommGroup N] [Module ℂ N] [DecidableEq B] [Fintype J] [LinearOrder J]
    (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
    [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
    {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (blk : κ → B) (lblk : L → B) (Y : Finset B)
    {f : (∀ l, Ω l) → ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)}
    (hloc : ∀ Φ, f Φ ∈ localSubalgebra (N := N) (modesOf blk Y))
    (hdep : DependsOn f (lblk ⁻¹' (Y : Set B))) :
    liftContinuous (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) f ∈ fieldLocal b₂ w wW blk lblk Y := by
  by_cases h : ∃ G : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex
      toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))), ∀ Φ, val _ _ (G Φ) = f Φ
  · refine ⟨fun Φ ↦ ?_, fun Φ Φ' hΦ ↦ val_injective _ _ ?_⟩
    · change val _ _ _ ∈ localSubalgebra (N := N) (modesOf blk Y)
      rw [val_liftContinuous_of_exists h]
      exact hloc Φ
    · rw [val_liftContinuous_of_exists h, val_liftContinuous_of_exists h, hdep hΦ]
  · have h0 : liftContinuous (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) f = 0 := by
      simp only [liftContinuous, h, ↓reduceDIte]
    rw [h0]
    exact Subalgebra.zero_mem _

end Lift

end ExteriorAlgebra.WeightedEven

namespace ProbabilityTheory

/-- **The normalized box law is a probability measure** for `q > 0`. -/
instance isProbabilityMeasure_boxGaussian_of_fact {q : ℝ} [Fact (0 < q)] :
    IsProbabilityMeasure (boxGaussian q) :=
  isProbabilityMeasure_boxGaussian Fact.out

end ProbabilityTheory

namespace LatticeGauge.Abelian

open Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n L N M K M' K' : ℕ} [NeZero n] [NeZero L]
  [NeZero N] [NeZero K] [NeZero K'] {κb : Type*} [Fintype κb]

variable (n L M K M' K') in
/-- **The weakened photon fluctuation of box coordinates** `Z(s, s'; z) = H(s) C C^{1/2}(s') z`
(NLM1 eq:rg-step-photon-fields and eq:rgnl-weakened-photon): the weakened fluctuation field
(`weakenedFluctuation`, with the root in the coordinates of the orthonormal basis
`E = sliceBasis N b` of [MB1, §3.2]) applied to the box coordinates `z`, at the minimiser
parameters `σ' ∘ inl` and the root parameters `σ' ∘ inr`. At `σ' ∘ inr = 1` it is
`H(s) C_link C_k^{1/2} E z` (`weakenedFluctuation_one`). -/
noncomputable def weakenedBasisFluctuation (k : ℕ)
    (b : OrthonormalBasis κb ℝ (blockAxialKernel ι L))
    (z : (ι → ZMod N) × κb ⊕ NoncentralFace ι L N → ℝ) (σ' : (ι → ZMod K) ⊕ (ι → ZMod K') → ℂ) :
    LatticeLink (ι → ZMod (n * (L * N))) ι → ℂ :=
  weakenedFluctuation n L M K M' K' k b (fun c ↦ σ' (.inl c)) (fun c ↦ σ' (.inr c)) *ᵥ
    fun Υ ↦ (z Υ : ℂ)

/-- **The weakened photon fluctuation is holomorphic in the parameters** (the `hZf` input of
`weightedCoeffNorm_reconstructedSecondActivity_le`). -/
theorem differentiable_weakenedBasisFluctuation_apply (k : ℕ)
    (b : OrthonormalBasis κb ℝ (blockAxialKernel ι L))
    (z : (ι → ZMod N) × κb ⊕ NoncentralFace ι L N → ℝ)
    (l : LatticeLink (ι → ZMod (n * (L * N))) ι) :
    Differentiable ℂ fun σ' ↦ weakenedBasisFluctuation n L M K M' K' k b z σ' l :=
  differentiable_weakenedFluctuation_mulVec_apply k b
    (differentiable_pi.2 fun c ↦ differentiable_apply (Sum.inl c))
    (differentiable_pi.2 fun c ↦ differentiable_apply (Sum.inr c)) _ l

/-- **The fluctuation bound on the box** (the `hZ` input of
`weightedCoeffNorm_reconstructedSecondActivity_le`, [NL1, prop:rgnl-contour-domains]): for box
coordinates `|z(Υ)| ≤ p₀ ≤ e^{-ε/4}` and parameters on the polydisc `‖σ'_a‖ ≤ R` of MBM1, the
weakened photon fluctuation has `|Z|_* ≤ ½ e^{-ε/2}` under the charge condition
`2 C R^{n_P + n_R} e^{ε/4} ≤ 1` (`exists_isLocallyRegular_weakenedFluctuation_contour`). -/
theorem exists_isLocallyRegular_weakenedBasisFluctuation (L : ℕ) [NeZero L] (hL : Odd L)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (b : OrthonormalBasis κb ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (n N M K M' K' k : ℕ) [NeZero n] [NeZero N] [NeZero K]
      [NeZero K'], Odd n → M * K = L * N → 9 ≤ n * M → 2 ≤ K → M' * K' = N → 2 ≤ M' →
      ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      rootParamCount ι * Real.log R ≤ γ / 2 * (L * M') →
      ∀ {e ε p₀ : ℝ}, 0 < e → 0 ≤ p₀ → p₀ ≤ e ^ (-ε / 4) →
      2 * (C * R ^ (minimizerParamCount ι + rootParamCount ι)) * e ^ (ε / 4) ≤ 1 →
      ∀ z : (ι → ZMod N) × κb ⊕ NoncentralFace ι L N → ℝ, (∀ c, |z c| ≤ p₀) →
      ∀ σ' : (ι → ZMod K) ⊕ (ι → ZMod K') → ℂ, (∀ i, ‖σ' i‖ ≤ R) →
        IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
          (weakenedBasisFluctuation n L M K M' K' k b z σ') := by
  obtain ⟨C, γ, hC, hγ, h⟩ := AbelianGauge.exists_isLocallyRegular_weakenedFluctuation_contour
    (ι := ι) L hL hθ0 hθ1 b
  exact ⟨C, γ, hC, hγ, fun n N M K M' K' k _ _ _ _ hn hN h9 hK hN' hM' R hR hRγ hRγ' e ε p₀ he
    hp₀ hp hcharge z hz σ' hσ' ↦ h n N M K M' K' k hn hN h9 hK hN' hM' R hR hRγ hRγ' he hp₀ hp
      hcharge _ _ (fun a ↦ hσ' _) (fun a ↦ hσ' _) z hz⟩

/-- **The weakened photon fluctuation reads only the coordinates over the active root cells**
(the step `Υ' ⊂ Y'(X, P)` of the proof of NLM1 eq:rgnl-restricted-photon): on the torus
`(ℤ/n')^ι` of `M'`-cubes, `M' n' = L N`, if every root parameter `c` with `σ' (.inr c) ≠ 0` has
its cells `{y | InParamCube L c y}` in `Y`, then `Z(σ'; z)` depends on `z` only through the
coordinates `z(Υ')` whose sites `St(Υ')` lie in `M'`-cubes of `Y`
(`cubeIndex_mem_of_weakenedFluctuation_ne_zero`). -/
theorem dependsOn_weakenedBasisFluctuation {n' : ℕ} [NeZero n'] (hL : Odd L) (hN : M' * K' = N)
    (hn : M' * n' = L * N) (hM : 0 < M') (k : ℕ)
    (b : OrthonormalBasis κb ℝ (blockAxialKernel ι L)) {σ' : (ι → ZMod K) ⊕ (ι → ZMod K') → ℂ}
    {Y : Finset (ι → ZMod n')} (hY : ∀ c, σ' (.inr c) ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y) :
    DependsOn (fun z ↦ weakenedBasisFluctuation n L M K M' K' k b z σ')
      {Υ' | ∀ x ∈ sliceBasisSites L N Υ', cubeIndex M' n' x ∈ Y} := by
  intro z z' hzz
  funext l
  simp only [weakenedBasisFluctuation, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun Υ' _ ↦ ?_
  by_cases h : weakenedFluctuation n L M K M' K' k b (fun c ↦ σ' (.inl c))
    (fun c ↦ σ' (.inr c)) l Υ' = 0
  · simp [h]
  · rw [hzz Υ' fun x hx ↦ cubeIndex_mem_of_weakenedFluctuation_ne_zero hL hN hn hM hY h hx]

end LatticeGauge.Abelian

namespace AbelianGauge

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven EuclideanSpace

section Lift

variable {Q N J Lb : Type*} [Fintype Q] [LinearOrder Q] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (Q ×ₗ Fin 2) ⊕ J))]
  {Ω : Lb → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : Q → ℂˣ) [Fact (∀ j, 0 < w j)]
  [Fintype Lb] [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [NeZero n]

/-- **[NL1, Proposition 6.1] for local families of exterior elements** (prop:rgnl-cluster-logarithm
at its hypotheses, the local terms being the continuous lifts `V(Y) = liftContinuous (F · Y)`):
let `F(Φ, Y)`, `Y ∈ 𝒴` wall-connected, be even elements in the old and fluctuation generators with
fluctuation indices only over `Y` (`localSubalgebra (modesOf blk Y)`) and depending on the field
only through the coordinates over `Y`, with `‖F(Φ, Y)‖ ≤ H_cl e^{-(κ - 2κ₀ - 2) d_M(Y)}`,
`H_cl = 36 c_X² K₀² e^{1/4-5ε}`, `c_S e^{1/4-5ε} ≤ 1` and `κ ≥ 7κ₀ + 7`. Then the conclusions of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge` hold for the lifts.
When `F(·, Y)` has continuous coefficients and even values its lift is `F(·, Y)`
(`WeightedEven.val_liftContinuous`). -/
theorem fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_liftContinuous
    (hwW : 0 ≤ wW) (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) (blk : Q → Fin 3 → ZMod n)
    (lblk : Lb → Fin 3 → ZMod n) {𝒴 : Finset (Finset (Fin 3 → ZMod n))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (Y : Set (Fin 3 → ZMod n))).Connected)
    {F : (∀ l, Ω l) → Finset (Fin 3 → ZMod n) → ExteriorAlgebra ℂ ((Q ×ₗ Fin 2 → ℂ) × N)}
    (hloc : ∀ Y ∈ 𝒴, ∀ Φ, F Φ Y ∈ localSubalgebra (N := N) (modesOf blk Y))
    (hdep : ∀ Y ∈ 𝒴, DependsOn (fun Φ ↦ F Φ Y) (lblk ⁻¹' (Y : Set (Fin 3 → ZMod n))))
    {κ κ₀ K₀ c_X H_cl e ε : ℝ} (hcX : c_X = 54) (hκ₀ : κ₀ = 54 * Real.log 72)
    (hK₀ : K₀ = Real.exp κ₀ / 36) (hκ : 7 * κ₀ + 7 ≤ κ) (he : 0 ≤ e)
    (hH : H_cl = 36 * c_X ^ 2 * K₀ ^ 2 * e ^ (1 / 4 - 5 * ε))
    (hcS : 10 ^ 5 * c_X ^ 5 * K₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ Y ∈ 𝒴, ∀ Φ, weightedCoeffNorm (((Pi.basisFun ℂ (Q ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) (F Φ Y) ≤
        H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * (torusFreeTreeLength n Y).toReal))
    {Λ : Finset (Finset (Fin 3 → ZMod n))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (Y : Set (Fin 3 → ZMod n))).Connected) :
    let V : 𝒴 → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (Q ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) := fun t ↦ liftContinuous _ _ (F · t)
    fieldGaussianIntegral b₂ w wW ν μ (NormedSpace.exp (∑ t, V t)) =
        NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset,
          fluctuationLogarithm b₂ w wW ν μ Subtype.val V Λ X) ∧
      (∀ X, Summable fun k ↦ ‖localClusterTerm (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph id
        (fun Y ↦ fieldGaussianIntegral b₂ w wW ν μ (mayerActivity (cubeWallGraph (Fin 3) (ZMod n))
          Subtype.val (fun t ↦ NormedSpace.exp (V t) - 1) Y)) Λ X k‖) ∧
      ∀ X : Finset (Fin 3 → ZMod n),
        ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected →
        ‖fluctuationLogarithm b₂ w wW ν μ Subtype.val V Λ X‖ ≤
            14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
              Real.exp (-(κ - 5 * κ₀ - 4) * (torusFreeTreeLength n X).toReal) ∧
          ∀ N : ℕ, ∑' k, ‖localClusterTerm (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph id
            (fun Y ↦ fieldGaussianIntegral b₂ w wW ν μ
              (mayerActivity (cubeWallGraph (Fin 3) (ZMod n)) Subtype.val
                (fun t ↦ NormedSpace.exp (V t) - 1) Y)) Λ X (k + (N + 1))‖ ≤
            (2 : ℝ)⁻¹ ^ N * (14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
              Real.exp (-(κ - 5 * κ₀ - 4) * (torusFreeTreeLength n X).toReal)) := by
  intro V
  have hH0 : 0 ≤ H_cl := by rw [hH]; exact mul_nonneg (by positivity) (Real.rpow_nonneg he _)
  exact fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge b₂ w wW ν μ
    hwW hν blk lblk (fun t ↦ h𝒴 t.1 t.2) Subtype.val_injective
    (fun t ↦ liftContinuous_mem_fieldLocal b₂ w wW blk lblk t.1 (hloc t.1 t.2) (hdep t.1 t.2))
    hcX hκ₀ hK₀ hκ he hH hcS
    (fun t ↦ norm_liftContinuous_le (by positivity) (hFb t.1 t.2)) hΛ

end Lift

end AbelianGauge

namespace Localization

variable {B ι E : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [AddCommGroup E]

omit [Fintype ι] in
/-- **Interpolated terms of a family with values in an additive subgroup** stay in it: if
`G y ∈ S` for every `y` that is zero outside `P₀ ∪ P`, then `T_P G ∈ S`. -/
theorem interpolate_mem (P₀ P : Finset ι) {G : (ι → ℂ) → E} {S : AddSubgroup E}
    (hG : ∀ y : ι → ℂ, (∀ c ∉ P₀ ∪ P, y c = 0) → G y ∈ S) : interpolate P₀ P G ∈ S := by
  unfold interpolate mixedFwdDiff
  refine S.sum_mem fun t ht ↦ S.zsmul_mem (hG _ fun c hc ↦ ?_) _
  have hcP₀ : c ∉ P₀ := fun h ↦ hc (mem_union_left _ h)
  have hct : c ∉ t := fun h ↦ hc (mem_union_right _ (mem_powerset.1 ht h))
  simp [vertex, hcP₀, Finset.sum_apply, Pi.single_apply, hct]

/-- **Localization into a family of subgroups**: if, for every polymer `X ∈ 𝒳` and interpolated
set `P` reaching `Y' X P = Y`, the values `G X y` at parameters vanishing outside `P₀ X ∪ P` lie in
`S`, then `Loc G (Y) ∈ S`. -/
theorem localize_mem (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (G : Finset B → (ι → ℂ) → E) (Y : Finset B)
    {S : AddSubgroup E}
    (hG : ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, Y' X P = Y → ∀ y : ι → ℂ,
      (∀ c ∉ P₀ X ∪ P, y c = 0) → G X y ∈ S) :
    localize 𝒳 P₀ Y' G Y ∈ S :=
  S.sum_mem fun X hX ↦ S.sum_mem fun P hP ↦
    interpolate_mem _ _ (hG X hX P (mem_powerset.1 (mem_filter.1 hP).1) (mem_filter.1 hP).2)

omit [Fintype ι] in
/-- **Interpolated terms only read the family at parameters vanishing outside `P₀ ∪ P`**: if
`G y = G' y` for every such `y`, then `T_P G = T_P G'`. -/
theorem interpolate_congr (P₀ P : Finset ι) {G G' : (ι → ℂ) → E}
    (hG : ∀ y : ι → ℂ, (∀ c ∉ P₀ ∪ P, y c = 0) → G y = G' y) :
    interpolate P₀ P G = interpolate P₀ P G' := by
  unfold interpolate mixedFwdDiff
  refine sum_congr rfl fun t ht ↦ ?_
  rw [hG _ fun c hc ↦ ?_]
  have hcP₀ : c ∉ P₀ := fun h ↦ hc (mem_union_left _ h)
  have hct : c ∉ t := fun h ↦ hc (mem_union_right _ (mem_powerset.1 ht h))
  simp [vertex, hcP₀, Finset.sum_apply, Pi.single_apply, hct]

/-- **The localization only reads the families at the parameters of its terms**: if `G X y =
G' X y` whenever `Y' X P = Y` and `y` vanishes outside `P₀ X ∪ P`, then
`Loc G (Y) = Loc G' (Y)`. -/
theorem localize_congr (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) {G G' : Finset B → (ι → ℂ) → E} (Y : Finset B)
    (hG : ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, Y' X P = Y → ∀ y : ι → ℂ,
      (∀ c ∉ P₀ X ∪ P, y c = 0) → G X y = G' X y) :
    localize 𝒳 P₀ Y' G Y = localize 𝒳 P₀ Y' G' Y :=
  sum_congr rfl fun X hX ↦ sum_congr rfl fun P hP ↦
    interpolate_congr _ _ (hG X hX P (mem_powerset.1 (mem_filter.1 hP).1) (mem_filter.1 hP).2)

end Localization

namespace ExteriorAlgebra

open WeightedEven

variable {κ N : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]

/-- **The fluctuation shift of a local old element is local**: if the old element `x` lies in the
subalgebra generated by the old generators in `S`, and the shift `f` sends every `n ∈ S` into the
span of the fluctuation generators of the modes of `M` (`f n q = 0` off `pairSupp M`), then
`fluctuationShift f (map inr x)` lies in the local subalgebra of `M`. -/
theorem fluctuationShift_map_inr_mem_localSubalgebra {M : Finset κ}
    (f : N →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)) {S : Set N} (hS : ∀ n ∈ S, ∀ q ∉ pairSupp M, f n q = 0)
    {x : ExteriorAlgebra ℂ N} (hx : x ∈ Algebra.adjoin ℂ (ι ℂ '' S)) :
    fluctuationShift f (map (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) N) x) ∈
      localSubalgebra (N := N) M := by
  rw [fluctuationShift_map_inr]
  refine (Algebra.adjoin_le ?_ : Algebra.adjoin ℂ (ι ℂ '' S) ≤
    (localSubalgebra (N := N) M).comap
      (map (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) N + LinearMap.inl ℂ _ N ∘ₗ f))) hx
  rintro _ ⟨n, hn, rfl⟩
  change map _ (ι ℂ n) ∈ localSubalgebra (N := N) M
  rw [map_apply_ι, LinearMap.add_apply, map_add]
  refine Subalgebra.add_mem _ (adjoin_le_localSubalgebra M (Algebra.subset_adjoin
    (Or.inr ⟨n, rfl⟩))) ?_
  have hf : f n = ∑ q ∈ pairSupp M, f n q • Pi.single q 1 := by
    ext q'
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hS n hn q' h
  rw [LinearMap.comp_apply, hf, map_sum, map_sum]
  refine Subalgebra.sum_mem _ fun q hq ↦ ?_
  rw [map_smul, map_smul]
  exact Subalgebra.smul_mem _ (adjoin_le_localSubalgebra M (Algebra.subset_adjoin
    (Or.inl ⟨q, mem_coe.2 hq, rfl⟩))) _

end ExteriorAlgebra

namespace AbelianGauge

open ExteriorAlgebra WeightedEven Localization Matrix

variable {B κ' G : Type*} [DecidableEq B] [Fintype B] [Fintype κ'] [LinearOrder κ'] [Fintype G]
  [DecidableEq G]

omit [Fintype κ'] [LinearOrder κ'] in
/-- **The column supports of a pair map**: if `P k g = Q k g = 0` for the modes `k` off `M`, the
image of a generator at `g` has no component off `pairSupp M`. -/
theorem pairMap_single_apply_eq_zero {M : Finset κ'} {P Q : Matrix κ' G ℂ} {g : G}
    (h : ∀ k ∉ M, P k g = 0 ∧ Q k g = 0) (b : Fin 2) {q : κ' ×ₗ Fin 2} (hq : q ∉ pairSupp M) :
    pairMap P Q (Pi.single (toLex (g, b)) 1) q = 0 := by
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
  have hk : k ∉ M := fun h' ↦ hq (mem_pairSupp.2 h')
  fin_cases b <;> fin_cases c <;>
    simp [pairMap, blockDiagonal_apply, (h k hk).1, (h k hk).2]

/-- **Locality of the fluctuation indices of the second localization** (reduction of
[NL1, prop:rgnl-finite-locality], "fluctuation indices only in `Y`", to the locality of the old
activities and the column supports of the fluctuation field): for the second localization of
`G_{≤3}^W + G₄ + G₅` over the polymers `𝒳` (parameters `P₀ X = X`, reach `X ∪ P`), with the shift
`ψ^# ↦ ψ^# + W(s'') Ψ`, if the first activities `E₃ X` and the local terms `I X`, `X ⊆ Y`, lie
in the subalgebra of the old legs `legs Y`, and at parameters vanishing off `Y` the columns of
`W(s'')`, `W̄(s'')` at those legs vanish on the modes `k` with `blk k ∉ Y`, then `F(Y)` lies in the
local subalgebra of the modes over `Y`. -/
theorem localize_secondFamily_mem_localSubalgebra (𝒳 : Finset (Finset B))
    (W Wb : (B → ℂ) → Matrix κ' G ℂ) (E₃ I : Finset B → ExteriorAlgebra ℂ (G ×ₗ Fin 2 → ℂ))
    (blk : κ' → B) (legs : Finset B → Set G) (Y : Finset B)
    (hE : ∀ X ∈ 𝒳, X ⊆ Y → E₃ X ∈ Algebra.adjoin ℂ
      (ι ℂ '' {v | ∃ g ∈ legs Y, ∃ b, v = Pi.single (toLex (g, b)) 1}))
    (hI : ∀ X ∈ 𝒳, X ⊆ Y → I X ∈ Algebra.adjoin ℂ
      (ι ℂ '' {v | ∃ g ∈ legs Y, ∃ b, v = Pi.single (toLex (g, b)) 1}))
    (hW : ∀ y : B → ℂ, (∀ c ∉ Y, y c = 0) → ∀ g ∈ legs Y, ∀ k, blk k ∉ Y →
      W y k g = 0 ∧ Wb y k g = 0) :
    localize 𝒳 (fun X ↦ X) (fun X P ↦ X ∪ P)
        (secondFamily (fun y ↦ (fluctuationShift (pairMap (W y) (Wb y))).toLinearMap)
          (fun X ↦ map (LinearMap.inr ℂ (κ' ×ₗ Fin 2 → ℂ) _) (E₃ X))
          (fun X ↦ map (LinearMap.inr ℂ (κ' ×ₗ Fin 2 → ℂ) _) (I X))) Y ∈
      localSubalgebra (N := G ×ₗ Fin 2 → ℂ) (modesOf blk Y) := by
  have hS : ∀ y : B → ℂ, (∀ c ∉ Y, y c = 0) →
      ∀ n ∈ {v | ∃ g ∈ legs Y, ∃ b, v = (Pi.single (toLex (g, b)) 1 : G ×ₗ Fin 2 → ℂ)},
      ∀ q ∉ pairSupp (modesOf blk Y), pairMap (W y) (Wb y) n q = 0 := by
    rintro y hy _ ⟨g, hg, b, rfl⟩ q hq
    refine pairMap_single_apply_eq_zero (fun k hk ↦ hW y hy g hg k ?_) b hq
    simpa [modesOf] using hk
  have hinr : ∀ x, map (LinearMap.inr ℂ (κ' ×ₗ Fin 2 → ℂ) (G ×ₗ Fin 2 → ℂ)) x ∈
      localSubalgebra (N := G ×ₗ Fin 2 → ℂ) (modesOf blk Y) := fun x ↦ by
    have h := fluctuationShift_map_inr_mem_localSubalgebra (M := modesOf blk Y) 0
      (S := Set.univ) (fun _ _ _ _ ↦ rfl) (x := x) (by simp [CliffordAlgebra.adjoin_range_ι])
    simpa [fluctuationShift] using h
  refine localize_mem _ _ _ _ Y (S := (localSubalgebra (N := G ×ₗ Fin 2 → ℂ)
    (modesOf blk Y)).toSubmodule.toAddSubgroup) fun X hX P _ hXP y hy ↦ ?_
  have hy' : ∀ c ∉ Y, y c = 0 := fun c hc ↦ hy c (by rwa [hXP])
  have hXY : X ⊆ Y := hXP ▸ subset_union_left
  simp only [secondFamily, AlgHom.toLinearMap_apply]
  exact Subalgebra.add_mem _ (fluctuationShift_map_inr_mem_localSubalgebra _ (hS y hy')
    (hE X hX hXY)) (Subalgebra.sub_mem _ (fluctuationShift_map_inr_mem_localSubalgebra _
      (hS y hy') (hI X hX hXY)) (hinr _))

end AbelianGauge

namespace AffineSignedPerm

open Matrix LatticeGauge

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ}
  (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (V V' : Matrix s s ℂ)

/-- **The barred half of `hW` at NLM1's barred mean field** `H̄(t) = (1 ⊗ V') H(t, -B) (1 ⊗ V)`
(FBM1 l.1399–1403 and l.1652–1656, the column assertion for `H_k(s, -B)`; `1 ⊗ V` is diagonal in
the sites): under the hypothesis of `evalMatrix_weakenedMeanField_mul_weakenedCovariance_eq_zero`,
at parameters vanishing off `Y`, the entries of `evalMatrix H̄(t) δ` at every leg and at a mode
`v` with `blk v ∉ Y` vanish, for every `V`, `V'`. -/
theorem evalMatrix_barWeakenedMeanField_eq_zero (hn : sc * K = N) (hsc : 0 < sc) {Q : Type*}
    (δ : Matrix Q (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (blk : B₁ × s → Fin (n + 1) → ZMod K)
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc K d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) (Y : Finset (Fin (n + 1) → ZMod K)) :
    ∀ t : (Fin (n + 1) → ZMod K) → ℂ, (∀ c ∉ Y, t c = 0) → ∀ g v, blk v ∉ Y →
      evalMatrix (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ V V'
        t) δ v g = 0 := by
  intro t ht g v hv
  have h0 : ∀ x, barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ V V' t
      x v = 0 := fun x ↦ by
    rw [barWeakenedMeanField, Matrix.mul_apply]
    refine sum_eq_zero fun e _ ↦ ?_
    by_cases he : e.1 = v.1
    · refine mul_eq_zero_of_left (Matrix.mul_apply.trans (sum_eq_zero fun x' _ ↦
        mul_eq_zero_of_right _ ?_)) _
      refine weakenedMeanField_apply_eq_zero_of_col γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π _
        a b _ _ t x' e fun d hd _ hk ↦ ?_
      obtain ⟨d', hd'c, hd'⟩ := hblk v d (congrArg π (hd.trans he))
      exact ⟨blk v, hd'c ▸ cubeIndex_mem_cubeNeighbours_of_four_mul_circleDist_le hn hsc hk hd',
        ht _ hv⟩
    · rw [kroneckerMap_apply, Matrix.one_apply_ne he, zero_mul, mul_zero]
  rcases g with x | q
  · exact h0 x
  · rw [evalMatrix_apply_inr]
    exact sum_eq_zero fun x _ ↦ by rw [h0 x, mul_zero]

/-- **Nested `L`-blocks give the cube assignment of `hblk`** (QED3.tex 31a47c5 l.7859–7860,
"every unit block and every `L`-block belongs to a single `M`-cube"): if the cube index is
constant on every `L`-block `π ∘ β₁`, the modes have a cube assignment `blk` such that the cube
`blk v` contains every site `d` of the `L`-block of `v` (`d' = d`); this is the hypothesis `hblk`
of `evalMatrix_weakenedMeanField_mul_weakenedCovariance_eq_zero`. -/
theorem exists_blk_of_nested {ι : Type*} {N K sc : ℕ} {s B₁ Bc : Type*}
    (β₁ : (ι → ZMod N) → B₁) (π : B₁ → Bc)
    (hnest : ∀ d d', π (β₁ d) = π (β₁ d') → cubeIndex sc K d = cubeIndex sc K d') :
    ∃ blk : B₁ × s → ι → ZMod K, ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc K d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc := by
  classical
  refine ⟨fun v ↦ if h : ∃ d, π (β₁ d) = π v.1 then cubeIndex sc K h.choose else 0,
    fun v d hd ↦ ⟨d, ?_, fun μ ↦ by simp [circleDist]⟩⟩
  beta_reduce
  split_ifs with h
  · exact hnest _ _ (hd.trans h.choose_spec.symm)
  · exact absurd ⟨d, hd⟩ h

end AffineSignedPerm

namespace AbelianGauge

open Matrix LatticeGauge ExteriorAlgebra Localization WeightedEven Extraction AffineSignedPerm

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The fluctuation indices of `F(Y)` lie over `Y`** ([NL1, prop:rgnl-finite-locality],
"fluctuation indices only in `Y`", at the chamber objects; the premise `hloc` of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm`): if the cube `blk v` of
every mode `v` meets `K_d` for every site `d` of the `L`-block of `v` (`hblk`; nested blocks give
it, `AffineSignedPerm.exists_blk_of_nested`), then for every photon field `Zf`, incoming
activities `𝓔`, `y` and block set `Y`, `F(Y; 𝒜, 𝒞)` lies in the local subalgebra of the modes over
`Y`. The columns of `W_k^#(s'', B)`, `W̄_k^#(s'', B)` at parameters vanishing off `Y` have no modes
off `Y` at every leg (`evalMatrix_weakenedMeanField_mul_weakenedCovariance_eq_zero`,
`evalMatrix_barWeakenedMeanField_eq_zero`), so no locality of the old activities is used
(`localize_secondFamily_mem_localSubalgebra` with every leg). -/
theorem chamberFiniteActivity_mem_localSubalgebra
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    [LinearOrder ((Fin 3 → ZMod N') × s)] (hn : sc * K = L ^ k * N') (hsc : 0 < sc)
    (blk : (Fin 3 → ZMod N') × s → Fin 3 → ZMod K)
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc K d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf
      ζ Y ∈ localSubalgebra (N := FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)
        (modesOf blk Y) := by
  have htop : ∀ x : ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ),
      x ∈ Algebra.adjoin ℂ (ι ℂ '' {v | ∃ g ∈ (Set.univ : Set (FirstLeg (L ^ k * N') sc s
        (Fin 3 → ZMod N'))), ∃ b, v = Pi.single (toLex (g, b)) 1}) := by
    intro x
    have hx : x ∈ Algebra.adjoin ℂ (Set.range (ι ℂ)) := by
      rw [CliffordAlgebra.adjoin_range_ι]; trivial
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨v, rfl⟩
    rw [← (Pi.basisFun ℂ _).sum_repr v, map_sum]
    refine Subalgebra.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, Pi.basisFun_apply]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    exact ⟨_, ⟨(ofLex j).1, Set.mem_univ _, (ofLex j).2, rfl⟩, rfl⟩
  convert localize_secondFamily_mem_localSubalgebra 𝒳
    (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ c' (ζ.1 +
      ζ.2))
    (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' (ζ.1 +
      ζ.2))
    (fun X ↦ firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
      (fun Y ↦ (ExteriorAlgebra.map (reconstructionSubstitutionMap p γ w ρ V V'
        {x | cubeIndex sc K x ∈ Y} bT μT hT q
          (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)))).toLinearMap)
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E y) X)
    (fun X ↦ localInteraction (fun x : ChamberSite (L ^ k * N') ↦ cubeIndex sc K x.1)
      (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 0)
      (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 1) ν' m' (fun X ↦ E X ζ) X)
    blk (fun _ ↦ Set.univ) Y (fun _ _ _ ↦ htop _) (fun _ _ _ ↦ htop _) ?_ using 3
  · have hsub : ∀ (f : (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
        (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)) x,
        ExteriorAlgebra.map (LinearMap.prodMap
          (LinearMap.id : ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _)) f)
          (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) _) x) =
        ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) _)
          (ExteriorAlgebra.map f x) := fun f x ↦ by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        ExteriorAlgebra.map_comp_map]
      rfl
    rw [chamberFiniteActivity, finiteActivity]
    congr 2
    funext X
    simp only [firstActivity, map_sum, map_localize, AlgHom.toLinearMap_apply, hsub]
  · intro t ht g _ v hv
    rcases g with u | g'
    · simp only [weakenedFluctuationField, barWeakenedFluctuationField, fromCols_apply_inl,
        Matrix.zero_apply, and_self]
    · simp only [weakenedFluctuationField, barWeakenedFluctuationField, fromCols_apply_inr]
      exact ⟨evalMatrix_weakenedMeanField_mul_weakenedCovariance_eq_zero γ w ρ p L ℓ₁ β₁ _ Γ π _
        a b' c' _ _ hn hsc _ blk hblk Y t ht g' v hv, evalMatrix_barWeakenedMeanField_eq_zero γ w
        ρ p L ℓ₁ β₁ _ Γ π _ a b' _ _ V V' hn hsc _ blk hblk Y t ht g' v hv⟩

end AbelianGauge

/-! ### The box coordinates read by the localized fluctuation activity -/

namespace AbelianGauge

open Localization

section Congr

variable {B ι ι₂ T E : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup E] [Module ℂ E]

/-- **The first activity only reads the families at the parameters of its terms.** -/
theorem firstActivity_congr {𝒳 : Finset (Finset B)} {P₀ : Finset B → Finset ι}
    {Y' : Finset B → Finset ι → Finset B} {sub : Finset B → E →ₗ[ℂ] E}
    {G G' : T → Finset B → (ι → ℂ) → E} {Y : Finset B}
    (hG : ∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, Y' X P = Y → ∀ t : ι → ℂ,
      (∀ c ∉ P₀ X ∪ P, t c = 0) → G i X t = G' i X t) :
    firstActivity 𝒳 P₀ Y' sub G Y = firstActivity 𝒳 P₀ Y' sub G' Y :=
  sum_congr rfl fun i _ ↦ congrArg (sub Y) (localize_congr 𝒳 P₀ Y' Y (hG i))

/-- **The localized fluctuation activity only reads the first activity on the polymers of its
terms** (`X` with `Y'₂ X P = Y`). -/
theorem finiteActivity_congr {𝒳 : Finset (Finset B)} {P₀ : Finset B → Finset ι}
    {Y' : Finset B → Finset ι → Finset B} {sub : Finset B → E →ₗ[ℂ] E}
    {G G' : T → Finset B → (ι → ℂ) → E} {𝒴 : Finset (Finset B)} {P₀₂ : Finset B → Finset ι₂}
    {Y'₂ : Finset B → Finset ι₂ → Finset B} {shift : (ι₂ → ℂ) → E →ₗ[ℂ] E} {I : Finset B → E}
    {Y : Finset B}
    (hG : ∀ X ∈ 𝒴, ∀ P ⊆ univ \ P₀₂ X, Y'₂ X P = Y →
      firstActivity 𝒳 P₀ Y' sub G X = firstActivity 𝒳 P₀ Y' sub G' X) :
    finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y =
      finiteActivity 𝒳 P₀ Y' sub G' 𝒴 P₀₂ Y'₂ shift I Y :=
  localize_congr _ _ _ _ fun X hX P hP hXP _ _ ↦ by
    simp only [secondFamily, hG X hX P hP hXP]

end Congr

section FirstFamily

open Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell Extraction

variable {n Nc K K' sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc)))
  (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) → B₁ → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The first families read the photon field only at the photon parameters**: `Gᵢ(σ, X)` sees
`Z` only through `Z(σ ∘ inl)`. -/
theorem weakenedFirstFamily_congr [LinearOrder (FirstLeg (n * Nc) sc s B₁)] (V V' : Matrix s s ℂ)
    {Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    {σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ}
    (h : Zf (fun j ↦ σ (.inl j)) = Zf' (fun j ↦ σ (.inl j))) :
    weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y i X σ =
      weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf' A Cc E y i X σ := by
  fin_cases i <;> simp only [weakenedFirstFamily, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, h]

end FirstFamily

end AbelianGauge

namespace AbelianGauge

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell Extraction
  Localization

variable {L k N K K' sc : ℕ} [NeZero L] [NeZero N] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * N))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * N))) → Fin 3 → ZMod (L * N)) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * N)) → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod (L * N)) → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The localized fluctuation activity reads the box coordinates only over its polymer**
([NL1, prop:rgnl-finite-locality], the clause "`F(Y)` reads `ζ` only through the coordinates
`ζ(Υ)` with `supp Υ ⊂ Y`", NLM1's `ζ` being the coordinates `z` here): with the `π_{LM}` root
cubes of half-side `L M` (`N = M K'`) on the `M`-cubes `(ℤ/K)³` of the localization
(`M K = L N`), `F(Y) = chamberFiniteActivity … (Z(·; z)) … Y` at the weakened photon field
`Z(σ'; z) = H(σ' ∘ inl) C C^{1/2}(σ' ∘ inr) z` depends on `z` only through the `z(Υ)` whose sites
`St(Υ) ⊇` the ends of `supp Υ` lie in `M`-cubes of `Y`. In each term of either localization the
active root parameters have their cells in `Y'(X, P) ⊆ Y`
(`dependsOn_weakenedBasisFluctuation`). -/
theorem dependsOn_chamberFiniteActivity_weakenedBasisFluctuation
    [LinearOrder (FirstLeg (L ^ k * (L * N)) sc s (Fin 3 → ZMod (L * N)))] (c' : ℝ)
    (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N)) sc s (Fin 3 → ZMod (L * N)) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N)) sc s (Fin 3 → ZMod (L * N)) ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {M : ℕ} (hL : Odd L) (hN : M * K' = N)
    (hn : M * K = L * N)
    (hM : 0 < M) {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)) (Y : Finset (Fin 3 → ZMod K)) :
    DependsOn (fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
        (weakenedBasisFluctuation (L ^ k) L M K M K' k b z) ζ Y)
      {Υ | ∀ x ∈ sliceBasisSites L N Υ, cubeIndex M K x ∈ Y} := by
  intro z z' hzz
  unfold chamberFiniteActivity
  refine finiteActivity_congr fun X₂ _ P₂ _ hX₂ ↦ firstActivity_congr
    fun i X₁ _ P₁ _ hX₁ σ hσ ↦ ?_
  have hsub : ∀ ⦃r⦄, σ r ≠ 0 → Polymer.weakeningCells L r ⊆ Y := by
    intro r hr u hu
    rw [← hX₂, ← hX₁]
    refine mem_union_left _ ?_
    by_cases hr₀ : r ∈ ({r | Polymer.weakeningCells L r ⊆ X₁} : Finset _)
    · exact mem_union_left _ ((mem_filter.1 hr₀).2 hu)
    · have hrP : r ∈ P₁ := by
        by_contra hrP
        exact hr (hσ r fun h ↦ (mem_union.1 h).elim hr₀ hrP)
      exact mem_union_right _ (mem_biUnion.2 ⟨r, hrP, hu⟩)
  have hZ : weakenedBasisFluctuation (L ^ k) L M K M K' k b z (fun j ↦ σ (.inl j)) =
      weakenedBasisFluctuation (L ^ k) L M K M K' k b z' (fun j ↦ σ (.inl j)) :=
    dependsOn_weakenedBasisFluctuation hL hN hn hM k b (Y := Y)
      (fun c hc u hu ↦ hsub (r := .inl (.inr c)) hc (mem_filter.2 ⟨mem_univ _, hu⟩)) hzz
  exact congrArg _ (weakenedFirstFamily_congr (h := hZ) ..)

/-- **The locality in the box coordinates in the form of the assembly** (the `hdep` premise of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm`): for a label
`lblk Υ` that is the `M`-cube of a site of `Υ`, `F(Y)` as a function of the box coordinates
`z ∈ ∏ [-p₀, p₀]` depends only on the `z(Υ)` with `lblk Υ ∈ Y`. -/
theorem dependsOn_chamberFiniteActivity_box
    [LinearOrder (FirstLeg (L ^ k * (L * N)) sc s (Fin 3 → ZMod (L * N)))] (c' : ℝ)
    (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N)) sc s (Fin 3 → ZMod (L * N)) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N)) sc s (Fin 3 → ZMod (L * N)) ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {M : ℕ} (hL : Odd L) (hN : M * K' = N)
    (hn : M * K = L * N)
    (hM : 0 < M) {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (p₀ : ℝ) (lblk : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → Fin 3 → ZMod K)
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L N Υ, cubeIndex M K x = lblk Υ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)) (Y : Finset (Fin 3 → ZMod K)) :
    DependsOn (fun z : (∀ _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N,
        Set.Icc (-p₀) p₀) ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
        (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y)
      (lblk ⁻¹' (Y : Set (Fin 3 → ZMod K))) := fun z z' hzz ↦
  dependsOn_chamberFiniteActivity_weakenedBasisFluctuation γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V'
    bT μT hT ν' m' E y 𝒳 hL hN hn hM b ζ Y fun Υ hΥ ↦ by
      obtain ⟨x, hx, hxl⟩ := hlblk Υ
      have := hzz Υ (by rw [Set.mem_preimage, ← hxl]; exact hΥ x hx)
      rw [this]

omit [NeZero K] in
/-- The label of the assembly exists: the `M`-cube of a point of `Υ`. -/
theorem exists_lblk {M : ℕ} {κb : Type*} :
    ∃ lblk : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → Fin 3 → ZMod K,
      ∀ Υ, ∃ x ∈ sliceBasisSites L N Υ, cubeIndex M K x = lblk Υ :=
  ⟨fun Υ ↦ cubeIndex M K (sliceBasisPoints_nonempty (L := L) Υ).choose, fun Υ ↦
    ⟨_, sliceBasisPoints_subset_sliceBasisSites Υ (sliceBasisPoints_nonempty Υ).choose_spec, rfl⟩⟩

end AbelianGauge

/-! ### The assembly of `E_k^#` at the chamber objects -/

namespace AbelianGauge

open Finset Matrix MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven
  EuclideanSpace LatticeGauge LatticeGauge.Abelian CubicalCell AffineSignedPerm Extraction

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
    (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The connected logarithm of the fluctuation integral at the chamber objects** `E_k^#(X; 𝒜, 𝒞)`
([NL1, eq:rgnl-log-activity] and §7, NLM1's `E_k^#(m, 𝓔)`): `fluctuationActivity` at
* the local terms `F(Y)`, `Y ∈ 𝒴`, the localized fluctuation activity `chamberFiniteActivity` at
  the weakened photon field `Z(s'; z) = H(s) C C^{1/2}(s') z` of the box coordinates `z`
  (`weakenedBasisFluctuation`; `H` weakened on the `M`-cubes `π_M`, the root on the cubes
  `π_{LM}` of half-side `L M` with the same `M`, MBM1.tex:1190), as continuous functions of
  `z ∈ Box = ∏ [-p₀, p₀]` (`WeightedEven.liftContinuous`; the lift is `F` itself when `F` has
  continuous coefficients);
* the unit covariance of the fermion fluctuations (`μ_I`) and the normalized box laws
  `boxGaussian p₀` of the coordinates (`μ̂`, [NL1, eq:rg-step-box-normalization]);
* the weights `w_W` of the fluctuation generators and `w` of the old ones.

The incoming data enter through `m'` and `𝓔 = 𝓔^r` (the remainder of the extraction,
`Extraction.remainderFamily`). The coarse torus is `(ℤ/N)³` with `N = M K'`, `K'` the number of
`π_{LM}` cubes per direction: the def is parameterised by `M` and `K'`, so `N = M K'` holds by
construction. -/
def chamberFluctuationLogarithm
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ)
    (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
      Fin 2 → ℂ) :=
  fluctuationActivity (Pi.basisFun ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
      Fin 2)) wl wW (Ω := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
        Set.Icc (-p₀) p₀) (fun _ ↦ 1) (fun _ ↦ ProbabilityTheory.boxGaussian p₀)
    (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
    (fun ζ Y ↦ WeightedEven.liftContinuous _ _ fun z ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
        (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y) Λ X ζ

/-- **The identity and the bound of `E_k^#`** (reduction of [NL1, eq:rgnl-log-identity and
eq:rgnl-log-bound] for NLM1's `E_k^#`, Proposition 6.1 at `V = F`, to the premise `hFb` on the
local terms `F(z, Y)`: the bound eq:rgnl-F-bound at every box point, which is
`weightedCoeffNorm_reconstructedSecondActivity_le` at the photon field `weakenedBasisFluctuation z`;
that instance is owed, AUDIT-2 M3). The locality of [NL1, prop:rgnl-finite-locality] is proved
here: fluctuation indices over `Y` (`chamberFiniteActivity_mem_localSubalgebra`, for a cube
assignment `blk` of the modes with `hblk`, `sc K = L^k L N`) and dependence only on the box
coordinates over `Y` (`dependsOn_chamberFiniteActivity_box`, for labels `lblk` with `hlblk`,
`L` odd, `M K = L N`), `N = M K'`. With
`H_cl = 36 c_X² K₀² e^{1/4-5ε}`, `c_S e^{1/4-5ε} ≤ 1`, `κ ≥ 7κ₀ + 7` and `w_W ≥ 1`:
`∫ dμ_I dμ̂ exp ∑_{Y ∈ 𝒴} V(Y) = exp ∑_X E^#(X)`, `V(Y)` the lift of `F(·, Y)` (equal to it when
`F(·, Y)` has continuous coefficients, `WeightedEven.val_liftContinuous`), and
`‖E_k^#(X; 𝒜, 𝒞)‖ ≤ 14 c_X² K₀² e^{3κ} H_cl e^{-(κ - 5κ₀ - 4) d_M(X)}` on every polymer `X`. The
absolute convergence and the tail are those of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_liftContinuous`. -/
theorem fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ)
    (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] (hwW : 1 ≤ wW)
    (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod K)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Fin 3 → ZMod K)
    {𝒴 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    (hsK : sc * K = L ^ k * (L * (M * K'))) (hsc : 0 < sc)
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc K d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (hL : Odd L) (hMK : M * K = L * (M * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x = lblk Υ)
    {κ κ₀ K₀ c_X H_cl e ε : ℝ} (hcX : c_X = 54) (hκ₀ : κ₀ = 54 * Real.log 72)
    (hK₀ : K₀ = Real.exp κ₀ / 36) (hκ : 7 * κ₀ + 7 ≤ κ) (he : 0 ≤ e)
    (hH : H_cl = 36 * c_X ^ 2 * K₀ ^ 2 * e ^ (1 / 4 - 5 * ε))
    (hcS : 10 ^ 5 * c_X ^ 5 * K₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ Y ∈ 𝒴, ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀), weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ
        Fin 2)).prod (Pi.basisFun ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g)) (chamberFiniteActivity γ w ρ p β₁ m Γ τ π
          ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
          (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y) ≤
        H_cl * Real.exp (-(κ - 2 * κ₀ - 2) * (torusFreeTreeLength K Y).toReal))
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    fieldGaussianIntegral
        (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2)) wl wW
        (fun _ ↦ 1)
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          ProbabilityTheory.boxGaussian p₀)
        (NormedSpace.exp (∑ t : 𝒴, liftContinuous _ _ fun z ↦
          chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E
            y 𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ t)) =
        NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset,
          fluctuationLogarithm
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2)) wl
            wW (fun _ ↦ 1)
            (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
              ProbabilityTheory.boxGaussian p₀) (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
            (fun t ↦ liftContinuous _ _ fun z ↦
              chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν'
                m' E y 𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ t)
            Λ X) ∧
      ∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        weightedCoeffNorm (Pi.basisFun ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
            Fin 2)) wl
            (chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT
              μT hT ν' m' E y 𝒳 b p₀ wW wl 𝒴 Λ X ζ) ≤
          14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ) * H_cl *
            Real.exp (-(κ - 5 * κ₀ - 4) * (torusFreeTreeLength K X).toReal) := by
  have hν : ∀ t : (Fin 3 → ZMod (L * (M * K'))) × s,
      ‖((((1 : (Fin 3 → ZMod (L * (M * K'))) × s → ℂˣ) t)⁻¹ :
      ℂˣ) : ℂ)‖ ≤ wW ^ 2 := fun t ↦ by
    simp only [Pi.one_apply, inv_one, Units.val_one, norm_one]
    nlinarith
  obtain ⟨h1, -, h3⟩ := fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_liftContinuous
    (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
      Fin 2)) wl wW
    (fun _ ↦ 1)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (by linarith) hν blk lblk h𝒴
      (fun Y _ _ ↦ chamberFiniteActivity_mem_localSubalgebra γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ hsK
        hsc blk hblk c' V V' bT μT hT ν' m' E y 𝒳 _ ζ Y)
      (fun Y _ ↦ dependsOn_chamberFiniteActivity_box γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT
        hT ν' m' E y 𝒳 hL rfl hMK (NeZero.pos M) b p₀ lblk hlblk ζ Y) hcX hκ₀ hK₀ hκ he
    hH hcS hFb hΛ
  exact ⟨h1, fun X hX ↦ (h3 X hX).1⟩


section Scaled

open Polymer

variable {L k M Kc K' sc : ℕ} [NeZero L] [NeZero M] [NeZero Kc] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
    (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The norm clause of [NL1, Proposition 8.1] for `E_k^*`** (reduction of the norm bound of
[NL1, Theorem A], `‖E_k^*(m, 𝓔)‖_{k+1} ≤ e^{1/4-6ε}`, to the premises of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm` at every scaled connection
pair; the bound premise is owed, AUDIT-2 M3, the locality is proved as in
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm`): the scaled correction
`E^*(Y; ζ) = ∑_{X̄^L = LY} S_L E_k^#(X; ζ_L)` (`reblockFamily` of `chamberFluctuationLogarithm`)
has `‖E^*‖_{k+1} ≤ e^{1/4-6ε}` when, at every `ζ ∈ dom'`, the local terms `F(z, Y; ζ_L)` are
bounded by `36 c_X² K₀² e^{1/4-5ε} e^{-(κ - 2κ₀ - 2) d_M(Y)}`, the scaling `S_L = map f`
does not inflate the generators (from the weights `w` to `w'`), `κ ≥ 7κ₀ + 7`,
`L(κ - 6κ₀ - 4) - 1 ≥ κ`, `c_S e^{1/4-5ε} ≤ 1` and `c_S L³ e^ε ≤ 1`. -/
theorem activityNorm_reblockFamily_chamberFluctuationLogarithm_le
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ)
    (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod (L * Kc)) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * Kc)) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] (hwW : 1 ≤ wW)
    (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * Kc))
    {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
    (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    {dom' : Set D'}
    (hsK : sc * (L * Kc) = L ^ k * (L * (M * K'))) (hsc : 0 < sc)
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (hL : Odd L) (hMK : M * (L * Kc) = L * (M * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ)
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ ζ ∈ dom', ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2))).reindex
          toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
          𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k b fun c ↦ (z c : ℝ))
            (scale ζ) Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * Kc) Y))
    {Λ : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (X : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {J : Type*} [Fintype J] [LinearOrder J]
    (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (J → ℂ))
    {w' : J → ℝ} (hw' : 0 ≤ w')
    (hf : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
      (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1) :
    activityNorm w' κ (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
      scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁
        c' V V' bT μT hT ν' m' E y 𝒳 b p₀ wW wl 𝒴 Λ X ζ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  have hν : ∀ t : (Fin 3 → ZMod (L * (M * K'))) × s,
      ‖((((1 : (Fin 3 → ZMod (L * (M * K'))) × s → ℂˣ) t)⁻¹ :
      ℂˣ) : ℂ)‖ ≤ wW ^ 2 := fun t ↦ by
    simp only [Pi.one_apply, inv_one, Units.val_one, norm_one]
    nlinarith
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  have hH : ∀ Y, 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - 2 * decay₀ - 2) * size (L * Kc) Y) := fun Y ↦ by
    have := Real.rpow_nonneg he.le (1 / 4 - 5 * ε)
    positivity
  exact activityNorm_reblockFamily_fluctuationActivity_le wl wW (fun _ ↦ 1)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) scale (by linarith) hν blk lblk
    (sup := (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod (L * Kc))))
    (V := fun ζ Y ↦ liftContinuous _ _ fun z ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
        (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k b fun c ↦ (z c : ℝ)) ζ Y)
    (fun t ↦ h𝒴 t.1 t.2) Subtype.val_injective
    (fun ζ _ t ↦ liftContinuous_mem_fieldLocal _ wl wW blk lblk t.1
      (fun _ ↦ chamberFiniteActivity_mem_localSubalgebra γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ hsK hsc
        blk hblk c' V V' bT μT hT ν' m' E y 𝒳 _ (scale ζ) t.1)
      (dependsOn_chamberFiniteActivity_box γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m'
        E y 𝒳 hL rfl hMK (NeZero.pos M) b p₀ lblk hlblk (scale ζ) t.1)) hκ he hcS
    (fun ζ hζ t ↦ norm_liftContinuous_le (hH t.1) (hFb ζ hζ t.1 t.2)) hΛ h𝒳' f hw' hf hLκ hcSL

end Scaled

end AbelianGauge
