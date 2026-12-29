/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ProbeSobolev
public import GibbsMeasure.Model.AbelianGauge.ProbePlacement
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracSchattenFour
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusPosition

/-!
# The fourth response of the continuum probe, on the torus and on `ℝ³`

For a smooth compactly supported two-form `β` (`β μ ν : ProbeSpace → ℝ`), the continuum potential
`a = d^*β`, `a_ν = -∑_{μ ≠ ν} ∂_μ β_{μν}` (`continuumPotential`), is a Schwartz vector field on the
Euclidean model `FourierSpace` of `ProbeSpace` (`probeVectorPotential`), and `iγ·a` is the
operator field `continuumProbeVertex` (`SchwartzMap.vertexField`). For a Clifford family `γ` and
a mass `M > 0`:

* `probeFourthResponse`: `b(f) = -6 tr (S_M iγ·a)⁴` on `L²(ℝ³; F)`, i.e. `24 q₄(iγ·a)`
  (`probeFourthResponse_eq`);
* `probeTorusFourthResponse`: `b_R(f) = -6 tr (S^R iγ·a^R)⁴` on `ℓ²(ℤ³; F)`, `S^R` the Dirac
  symbol on the antiperiodic momenta `(n + ½)/R` and `iγ·a^R` the multiplication by the
  periodization of `iγ·a` in the momentum basis of a box `c + [0, R)³` holding the support. It
  does not depend on the box (`probeTorusFourthResponse_eq_of_vanishing`). In position space it
  is `-6` times the trace of `(S^R iγ·a^R)⁴` over the antiperiodic plane-wave Hilbert basis of the
  antiperiodic `L²` of the torus (`probeTorusFourthResponse_eq_tsum_boxWave`), through the unitary
  box Fourier series (`EuclideanSpace.boxFourierEquiv`, `EuclideanSpace.boxWaveBasis`).

## Main results

[PR1] Theorem B, for a two-form `β` vanishing off the cube `[q, q + D]`:

* **Schatten four and reality** (first clause): `S_M iγ·a ∈ S₄`
  (`isSchatten_four_continuumProbeVertex`) and `S^R iγ·a^R ∈ S₄`
  (`isSchatten_four_continuumProbeTorusVertex`); for a chirality `U` both fourth responses are
  real (`conj_probeFourthResponse`, `conj_probeTorusFourthResponse`); for [PR1]'s
  `γ_ν = diag(σ_ν, -σ_ν)` with no hypothesis (`conj_probeFourthResponse_doubledPauli`,
  `conj_probeTorusFourthResponse_doubledPauli`).
* **The torus error at the full exponential rate** (second line of eq:response-fourth-errors):
  there is `C₂`, unchanged by every real translate of `β` and uniform in the positions of the cube
  and of the box, with `|b_R(f) - b(f)| ≤ C₂ e^{-M(R - D)}` for `R ≥ D + 1`
  (`exists_norm_probeTorusFourthResponse_sub_le`). The translate of `β` has the translated
  vertex (`continuumProbeVertex_translateForm`), whose constant is the same
  (`MeasureTheory.Lp.quarticTorusConst_compSubConst`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), eq:response-continuum-fourth and Theorem B
  (`prop:response-fourth`); source https://github.com/ethanwsussman/Yang--Mills-LLM-experiment.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff SchwartzMap InnerProduct InnerProductSpace

noncomputable section

namespace AbelianGauge

open MeasureTheory.Lp ContinuousLinearMap SchwartzMap EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F} {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}

/-! ### The probe vertex -/

theorem contDiff_hasCompactSupport_continuumPotential
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (ν : Fin 3) :
    ContDiff ℝ ∞ (continuumPotential β ν ∘ probeEquiv) ∧
      HasCompactSupport (continuumPotential β ν ∘ probeEquiv) := by
  have h := contDiff_hasCompactSupport_formPotential
    (fun μ g hg ↦ contDiff_hasCompactSupport_partialDeriv μ g hg) hβ ν
  exact ⟨h.1.comp probeEquiv.contDiff, h.2.comp_homeomorph probeEquiv.toHomeomorph⟩

/-- The continuum potential `a = d^*β` as Schwartz maps on the Euclidean space. -/
def probeVectorPotential (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (ν : Fin 3) : 𝓢(FourierSpace, ℝ) :=
  (contDiff_hasCompactSupport_continuumPotential hβ ν).2.toSchwartzMap
    (contDiff_hasCompactSupport_continuumPotential hβ ν).1

theorem probeVectorPotential_apply
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (ν : Fin 3)
    (x : FourierSpace) : probeVectorPotential hβ ν x = continuumPotential β ν x.ofLp :=
  rfl

/-- The probe vertex `iγ·a`. -/
def continuumProbeVertex (γ : Fin 3 → F →L[ℂ] F)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    𝓢(FourierSpace, F →L[ℂ] F) :=
  vertexField γ (probeVectorPotential hβ)

/-- `a` vanishes off a closed coordinate cube holding the support of `β`. -/
theorem continuumPotential_eq_zero {q : Fin 3 → ℝ} {D : ℝ}
    (hβq : ∀ μ ν y, β μ ν y ≠ 0 → ∀ i, q i ≤ y i ∧ y i ≤ q i + D) (ν : Fin 3) {y : ProbeSpace}
    (hy : ¬ ∀ i, q i ≤ y i ∧ y i ≤ q i + D) : continuumPotential β ν y = 0 := by
  set Q : Set ProbeSpace := Set.univ.pi fun i ↦ Icc (q i) (q i + D)
  have hQ : IsClosed Q := isClosed_set_pi fun i _ ↦ isClosed_Icc
  have hyQ : y ∉ Q := fun h ↦ hy fun i ↦ h i (Set.mem_univ i)
  have hzero : ∀ μ, β μ ν =ᶠ[𝓝 y] fun _ ↦ 0 := fun μ ↦ by
    filter_upwards [hQ.isOpen_compl.mem_nhds hyQ] with z hz
    by_contra h
    exact hz fun i _ ↦ hβq μ ν z h i
  simp only [continuumPotential, partialDeriv, (hzero _).fderiv_eq, fderiv_const_apply,
    zero_apply, Finset.sum_const_zero, neg_zero]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- The probe vertex vanishes off the cube holding the support of `β`. -/
theorem continuumProbeVertex_eq_zero (γ : Fin 3 → F →L[ℂ] F)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) {q : Fin 3 → ℝ} {D : ℝ}
    (hβq : ∀ μ ν y, β μ ν y ≠ 0 → ∀ i, q i ≤ y i ∧ y i ≤ q i + D) {x : FourierSpace}
    (hx : ¬ ∀ i, q i ≤ x i ∧ x i ≤ q i + D) : continuumProbeVertex γ hβ x = 0 := by
  simp only [continuumProbeVertex, vertexField_apply, probeVectorPotential_apply,
    continuumPotential_eq_zero hβq _ hx, Complex.ofReal_zero, mul_zero, zero_smul,
    Finset.sum_const_zero]

/-! ### Translations -/

theorem contDiff_hasCompactSupport_translateForm
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (v : ProbeSpace) :
    ∀ μ ν, ContDiff ℝ ∞ (translateForm v β μ ν) ∧ HasCompactSupport (translateForm v β μ ν) :=
  fun μ ν ↦ ⟨(hβ μ ν).1.comp (contDiff_id.sub contDiff_const),
    (hβ μ ν).2.comp_homeomorph (Homeomorph.subRight v)⟩

theorem continuumPotential_translateForm (v : ProbeSpace) (ν : Fin 3) (y : ProbeSpace) :
    continuumPotential (translateForm v β) ν y = continuumPotential β ν (y - v) := by
  simp only [continuumPotential, partialDeriv, translateForm_eq, fderiv_comp_sub]

omit [FiniteDimensional ℂ F] in
/-- **The vertex of a translated probe is the translated vertex**. -/
theorem continuumProbeVertex_translateForm (γ : Fin 3 → F →L[ℂ] F)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (v : ProbeSpace) :
    continuumProbeVertex γ (contDiff_hasCompactSupport_translateForm hβ v) =
      compSubConstCLM ℂ (probeEquiv.symm v) (continuumProbeVertex γ hβ) := by
  ext1 x
  simp only [continuumProbeVertex, vertexField_apply, probeVectorPotential_apply,
    compSubConstCLM_apply,
    continuumPotential_translateForm]
  rfl

/-! ### The two fourth responses -/

variable (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)

/-- **The continuum fourth response** `b(f) = -6 tr (S_M iγ·a)⁴`. -/
def probeFourthResponse (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) : ℂ :=
  24 * quarticResponse hγ hM (continuumProbeVertex γ hβ)

/-- **The torus fourth response** `b_R(f) = -6 tr (S^R iγ·a^R)⁴`, in the momentum basis of the box
`c + [0, R)³`. -/
def probeTorusFourthResponse {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) : ℂ :=
  24 * quarticTorusResponse hγ hM hR c (continuumProbeVertex γ hβ)

omit [FiniteDimensional ℂ F] in
theorem probeFourthResponse_eq
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    probeFourthResponse hγ hM hβ = -6 *
      ((diracResolvent hγ hM *
        mulL 2 volume (continuumProbeVertex γ hβ).toBoundedContinuousFunction) ^ 4).trace := by
  rw [probeFourthResponse, quarticResponse, ← mul_assoc]
  norm_num

theorem probeTorusFourthResponse_eq {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    probeTorusFourthResponse hγ hM hR c hβ = -6 *
      ((diracTorusResolvent hγ hM R *
        diracTorusVertex hR c (continuumProbeVertex γ hβ).toBoundedContinuousFunction) ^
          4).trace := by
  rw [probeTorusFourthResponse, quarticTorusResponse, ← mul_assoc]
  norm_num

/-- **`b_R(f)` in position space** ([PR1] eq:response-continuum-fourth): `b_R(f)` is `-6` times
the trace of `(S^R iγ·a^R)⁴` over the antiperiodic plane-wave Hilbert basis `w_p` of `L²` of the
box (`EuclideanSpace.boxWaveBasis`, the antiperiodic `L²` of the torus), with
`S^R = ι† S^R ι` the antiperiodic multiplier (`MeasureTheory.Lp.diracTorusCompression_boxWave`)
and `a^R` acting on the box as `a` (`MeasureTheory.Lp.tsum_apply_add_latticeVec_eq`). -/
theorem probeTorusFourthResponse_eq_tsum_boxWave {R : ℝ} (hR : 0 < R)
    (c : Fin 3 → ℝ) (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hc : ∀ x ∉ boxIco c R, continuumProbeVertex γ hβ x = 0) :
    probeTorusFourthResponse hγ hM hR c hβ = -6 *
      ∑' p : (Fin 3 → ℤ) × Fin (Module.finrank ℂ F),
        ⟪boxWave R halfShift c p.1 (stdOrthonormalBasis ℂ F p.2),
          ((diracTorusCompression hγ hM hR c *
            mulL 2 volume (continuumProbeVertex γ hβ).toBoundedContinuousFunction) ^ 4)
            (boxWave R halfShift c p.1 (stdOrthonormalBasis ℂ F p.2))⟫_ℂ := by
  rw [probeTorusFourthResponse_eq,
    (hasSum_inner_boxWave_diracTorusCompression_mul_pow_four hγ hM hR c _ hc).tsum_eq]

/-- `b_R(f)` does not depend on the box holding the support of `iγ·a`. -/
theorem probeTorusFourthResponse_eq_of_vanishing {R : ℝ} (hR : 0 < R) {c c' : Fin 3 → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hc : ∀ x ∉ boxIco c R, continuumProbeVertex γ hβ x = 0)
    (hc' : ∀ x ∉ boxIco c' R, continuumProbeVertex γ hβ x = 0) :
    probeTorusFourthResponse hγ hM hR c hβ = probeTorusFourthResponse hγ hM hR c' hβ := by
  rw [probeTorusFourthResponse, probeTorusFourthResponse,
    quarticTorusResponse_eq_of_vanishing hγ hM hR _ hc hc']

/-! ### Schatten four and reality -/

omit hγ in
theorem isSchatten_four_continuumProbeVertex (hγ : IsCliffordFamily γ)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    (diracResolvent hγ hM * mulL 2 volume
      (continuumProbeVertex γ hβ).toBoundedContinuousFunction).IsSchatten 4 :=
  isSchatten_four_diracResolvent_mul_mulL hγ hM _

omit hγ in
theorem isSchatten_four_continuumProbeTorusVertex (hγ : IsCliffordFamily γ) {R : ℝ} (hR : 0 < R)
    (c : Fin 3 → ℝ) (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hc : ∀ x ∉ boxIco c R, continuumProbeVertex γ hβ x = 0) :
    (diracTorusResolvent hγ hM R *
      diracTorusVertex hR c (continuumProbeVertex γ hβ).toBoundedContinuousFunction).IsSchatten 4 :=
  isSchatten_four_diracTorusResolvent_mul_vertex hγ hM hR c _ hc

open ComplexConjugate in
/-- `b(f)` is real, for a chirality `U`. -/
theorem conj_probeFourthResponse {U : F →L[ℂ] F} (hU2 : U * U = 1)
    (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    conj (probeFourthResponse hγ hM hβ) = probeFourthResponse hγ hM hβ := by
  rw [probeFourthResponse, map_mul, continuumProbeVertex,
    hγ.conj_quarticResponse_vertexField hU2 hUγ _ hM]
  simp [map_ofNat]

open ComplexConjugate in
/-- `b_R(f)` is real, for a chirality `U`. -/
theorem conj_probeTorusFourthResponse {U : F →L[ℂ] F} (hU2 : U * U = 1)
    (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hc : ∀ x ∉ boxIco c R, continuumProbeVertex γ hβ x = 0) :
    conj (probeTorusFourthResponse hγ hM hR c hβ) = probeTorusFourthResponse hγ hM hR c hβ := by
  rw [probeTorusFourthResponse, map_mul, continuumProbeVertex,
    hγ.conj_quarticTorusResponse_vertexField hU2 hUγ _ hM hR c hc]
  simp [map_ofNat]

omit hγ in
open ComplexConjugate in
/-- **`b(f)` is real for [PR1]'s `γ_ν = diag(σ_ν, -σ_ν)`**, with no hypothesis: the chirality is
`γ₅ = [[0, 1], [1, 0]]` (`ContinuousLinearMap.doubledPauliChirality`). -/
theorem conj_probeFourthResponse_doubledPauli
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    conj (probeFourthResponse isCliffordFamily_doubledPauli hM hβ) =
      probeFourthResponse isCliffordFamily_doubledPauli hM hβ :=
  conj_probeFourthResponse _ hM doubledPauliChirality_mul_self
    doubledPauliChirality_mul_doubledPauli hβ

omit hγ in
open ComplexConjugate in
/-- **`b_R(f)` is real for [PR1]'s `γ_ν = diag(σ_ν, -σ_ν)`**, with no hypothesis. -/
theorem conj_probeTorusFourthResponse_doubledPauli {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hc : ∀ x ∉ boxIco c R, continuumProbeVertex doubledPauli hβ x = 0) :
    conj (probeTorusFourthResponse isCliffordFamily_doubledPauli hM hR c hβ) =
      probeTorusFourthResponse isCliffordFamily_doubledPauli hM hR c hβ :=
  conj_probeTorusFourthResponse _ hM doubledPauliChirality_mul_self
    doubledPauliChirality_mul_doubledPauli hR c hβ hc

/-! ### The exponential rate -/

/-- **[PR1] Theorem B, the torus error**: for `β` vanishing off a cube of side `D ≥ 0` there is
`C₂`, unchanged by every real translate `β(· - v)` and uniform in the positions of the cube and of
the box, with `|b_R(f) - b(f)| ≤ C₂ e^{-M(R - D)}` for `R ≥ D + 1`. -/
theorem exists_norm_probeTorusFourthResponse_sub_le
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C, ∀ (v : ProbeSpace) (q c : Fin 3 → ℝ) (R : ℝ) (hR : 0 < R), D + 1 ≤ R →
      (∀ μ ν y, translateForm v β μ ν y ≠ 0 → ∀ i, q i ≤ y i ∧ y i ≤ q i + D) →
      (∀ i, c i + 1 / 8 ≤ q i ∧ q i + D + 1 / 8 ≤ c i + R) →
        ‖probeTorusFourthResponse hγ hM hR c (contDiff_hasCompactSupport_translateForm hβ v) -
            probeFourthResponse hγ hM (contDiff_hasCompactSupport_translateForm hβ v)‖ ≤
          C * rexp (-(M * (R - D))) := by
  obtain ⟨C, hC⟩ := exists_norm_quarticTorusResponse_sub_le hγ hM (continuumProbeVertex γ hβ) hD
  refine ⟨24 * C, fun v q c R hR hDR hβq hc ↦ ?_⟩
  have hA : ∀ x, compSubConstCLM ℂ (probeEquiv.symm v) (continuumProbeVertex γ hβ) x ≠ 0 →
      ∀ μ, q μ ≤ x μ ∧ x μ ≤ q μ + D := by
    intro x hx
    rw [← continuumProbeVertex_translateForm] at hx
    by_contra h
    exact hx (continuumProbeVertex_eq_zero γ _ hβq h)
  have h := hC (probeEquiv.symm v) q c R hR hDR hA hc
  rw [probeTorusFourthResponse, probeFourthResponse, continuumProbeVertex_translateForm γ hβ v,
    ← mul_sub, norm_mul, show ‖(24 : ℂ)‖ = 24 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end AbelianGauge
