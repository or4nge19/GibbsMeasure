/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracSchattenFour
public import GibbsMeasure.Mathlib.Analysis.Fourier.BoxFourierComplete

/-!
# The torus quartic response in position space

The antiperiodic `L²` of the torus `ℝ³ / Rℤ³` is, by restriction to the fundamental box
`B = c + [0, R)³`, the space `L²(B; F)` of the functions of `L²(ℝ³; F)` vanishing off `B`
(`EuclideanSpace.boxL2`, `EuclideanSpace.mem_boxL2_iff`). The antiperiodic plane waves
`w_n ⊗ b_k` are a Hilbert basis of it (`EuclideanSpace.boxWaveBasis`), so the box Fourier series
is a unitary `L²(B; F) ≃ ℓ²(ℤ³; F)` (`EuclideanSpace.boxFourierEquiv`). In position space:

* the antiperiodic resolvent `S^R = ι† S^R ι` (`MeasureTheory.Lp.diracTorusCompression`) is the
  multiplier `s(ξ_n)` on the plane waves (`MeasureTheory.Lp.diracTorusCompression_boxWave`);
* the periodization `a^R = ∑_m A(· + R m)` of a field `A` vanishing off the box agrees with `A` on
  the box (`MeasureTheory.Lp.tsum_apply_add_latticeVec_eq`), so `a^R` acts on `L²(B; F)` as `A`;
* the trace of `(S^R a^R)⁴` on `L²(B; F)`, summed over the plane-wave basis, is the momentum-space
  trace `tr (S^R V^R)⁴` on `ℓ²(ℤ³; F)`
  (`MeasureTheory.Lp.hasSum_inner_boxWave_diracTorusCompression_mul_pow_four`).

This identifies `-6 tr (S^R iγ·a^R)⁴` of [PR1] on the antiperiodic torus with
`24 MeasureTheory.Lp.quarticTorusResponse`.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), eq:response-continuum-fourth.
-/

@[expose] public section

open MeasureTheory Real Module Filter Set
open scoped InnerProductSpace InnerProduct SchwartzMap BoundedContinuousFunction

noncomputable section

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- **The antiperiodic resolvent is the multiplier `s(ξ_n)` on the plane waves**:
`S^R (w_n ⊗ v) = w_n ⊗ s(ξ_n) v`. -/
theorem diracTorusCompression_boxWave (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R : ℝ}
    (hR : 0 < R) (c : Fin 3 → ℝ) (n : Fin 3 → ℤ) (v : F) :
    diracTorusCompression hγ hM hR c (boxWave R halfShift c n v) =
      boxWave R halfShift c n (diracSymbol γ M (shiftedFreq R halfShift n) v) := by
  classical
  have h1 : boxFourier hR halfShift c (boxWave R halfShift c n v) = lp.single 2 n v := by
    ext m
    rw [boxFourier_apply, boxCoeff_boxWave hR, lp.single_apply, Pi.single_apply]
  rw [diracTorusCompression, comp_apply, comp_apply, h1, diracTorusResolvent, lp.diagonal_single,
    adjoint_boxFourier_single]

/-- **The periodization agrees with the field on the box**: for `A` vanishing off the box
`c + [0, R)³` and `x` in the box, `∑_m A(x + R m) = A x`. -/
theorem tsum_apply_add_latticeVec_eq {E : Type*} [NormedAddCommGroup E] {R : ℝ} (hR : 0 < R)
    {c : Fin 3 → ℝ} {A : V3 → E} (hA : ∀ x ∉ boxIco c R, A x = 0) {x : V3}
    (hx : x ∈ boxIco c R) : ∑' m : Fin 3 → ℤ, A (x + latticeVec R m) = A x := by
  rw [tsum_eq_single 0]
  · simp [latticeVec]
  · intro m hm
    refine hA _ fun hxm ↦ hm ?_
    funext μ
    have h1 := hx μ
    have h2 := hxm μ
    simp only [latticeVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Function.comp_apply] at h2
    have hlt : R * (m μ : ℝ) < R := by linarith [h1.1, h2.2]
    have hgt : -R < R * (m μ : ℝ) := by linarith [h1.2, h2.1]
    have hm1 : (m μ : ℝ) < 1 := by nlinarith
    have hm2 : -1 < (m μ : ℝ) := by nlinarith
    have : m μ = 0 := by
      have h3 : m μ < 1 := by exact_mod_cast hm1
      have h4 : -1 < m μ := by exact_mod_cast hm2
      omega
    simp [this]

/-- `ι ((ι† S ι A)⁴) ι† = (S ι A ι†)⁴` when `ι ι† = 1`. -/
theorem boxFourier_comp_pow_four_comp_adjoint (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (A : V3 →ᵇ (F →L[ℂ] F)) :
    boxFourier hR halfShift c ∘L
        ((diracTorusCompression hγ hM hR c * mulL 2 volume A) ^ 4) ∘L
          (boxFourier (F := F) hR halfShift c)† =
      (diracTorusResolvent hγ hM R * diracTorusVertex hR c A) ^ 4 := by
  have hιι : ∀ (Y : lp (fun _ : Fin 3 → ℤ ↦ F) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ ↦ F) 2),
      boxFourier hR halfShift c ∘L ((boxFourier (F := F) hR halfShift c)† ∘L Y) = Y :=
    fun Y ↦ by rw [← comp_assoc, boxFourier_comp_adjoint hR, id_comp]
  simp only [pow_succ, pow_zero, one_mul, mul_def, diracTorusCompression, diracTorusVertex,
    comp_assoc, hιι]

/-- `(S^R V^R)⁴ = (S^R V^R S^R V^R)²` is trace class. -/
theorem isSchatten_one_diracTorusResolvent_mul_vertex_pow_four (hγ : IsCliffordFamily γ)
    {M : ℝ} (hM : 0 < M) {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F))
    (hA : ∀ x ∉ boxIco c R, A x = 0) :
    ((diracTorusResolvent hγ hM R * diracTorusVertex hR c A.toBoundedContinuousFunction) ^
      4).IsSchatten 1 := by
  have key : ∀ (D V : lp (fun _ : Fin 3 → ℤ ↦ F) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ ↦ F) 2),
      (D * V * D).IsSchatten 2 → ((D * V) ^ 4).IsSchatten 1 := fun D V hG ↦ by
    have h4 : (D * V) ^ 4 = (D * V * D * V) * (D * V * D * V) := by noncomm_ring
    rw [h4, mul_def]
    exact (hG.comp_right two_pos V).comp Real.HolderConjugate.two_two (hG.comp_right two_pos V)
  exact key _ _ (isSchatten_two_diracTorusSandwich hγ hM hR c A hA)

/-- **The torus trace in position space**: in the antiperiodic plane-wave basis `w_p` of
`L²` of the box (`EuclideanSpace.boxWaveBasis`), with `S^R = ι† S^R ι` and the multiplication by a
field `A` vanishing off the box, `∑_p ⟪w_p, (S^R A)⁴ w_p⟫ = tr (S^R V^R)⁴`. -/
theorem hasSum_inner_boxWave_diracTorusCompression_mul_pow_four (hγ : IsCliffordFamily γ)
    {M : ℝ} (hM : 0 < M) {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F))
    (hA : ∀ x ∉ boxIco c R, A x = 0) :
    HasSum (fun p : (Fin 3 → ℤ) × Fin (finrank ℂ F) ↦
      ⟪boxWave R halfShift c p.1 (stdOrthonormalBasis ℂ F p.2),
        ((diracTorusCompression hγ hM hR c * mulL 2 volume A.toBoundedContinuousFunction) ^ 4)
          (boxWave R halfShift c p.1 (stdOrthonormalBasis ℂ F p.2))⟫_ℂ)
      ((diracTorusResolvent hγ hM R * diracTorusVertex hR c A.toBoundedContinuousFunction) ^
        4).trace := by
  classical
  have h1 := isSchatten_one_diracTorusResolvent_mul_vertex_pow_four hγ hM hR c A hA
  have hsum := (summable_inner_apply_of_isSchatten_one
    (lp.singleHilbertBasis (I := Fin 3 → ℤ) (stdOrthonormalBasis ℂ F)) h1).hasSum
  rw [trace_eq_traceOfBasis_of_isSchatten_one h1
    (lp.singleHilbertBasis (I := Fin 3 → ℤ) (stdOrthonormalBasis ℂ F)), traceOfBasis]
  have hY := boxFourier_comp_pow_four_comp_adjoint hγ hM hR c A.toBoundedContinuousFunction
  refine hsum.congr_fun fun p ↦ ?_
  have hw := adjoint_boxFourier_single (F := F) hR halfShift c p.1 (stdOrthonormalBasis ℂ F p.2)
  have hp := DFunLike.congr_fun hY (lp.single 2 p.1 (stdOrthonormalBasis ℂ F p.2))
  simp only [comp_apply] at hp
  rw [lp.singleHilbertBasis_apply, ← hw, adjoint_inner_left, hp]

end MeasureTheory.Lp
