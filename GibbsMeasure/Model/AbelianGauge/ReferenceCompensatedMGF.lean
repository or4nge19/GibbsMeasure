/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceCellResponse
public import GibbsMeasure.Mathlib.Probability.Moments.CenteredMixedDerivEquiv

/-!
# The compensated generating function of the reference cells

[VT] `eq:external-Wick-product` ([RR1] Proposition 3.2): the reference product
`E⁽⁰⁾ ∏_c (e⁻ᵏ Hₖ(X_c; v_η) - c)` over the `(2L)³` reference cells is `∏_c (∂_{t_c}ᵏ - c) ψ (0)`
for the compensated generating function `ψ(t) = e^{-v_η ∑_c (t_c/e)²/2} E⁽⁰⁾ e^{∑_c (t_c/e) X_c}`
of the zero-flux probe observables `X_c = ⟨d â_c, F⟩` (`referenceProduct_eq_centeredMixedDeriv`).
QED3.tex 31a47c5 eq:interacting-reference-error (l.17907–17913) takes the product over the set
`𝒞_*` of reference cells, which the response analysis indexes by a finite set of marked cells.
This file names `ψ` and reads the identity through any equivalence of an index type with the
cells.

* `referenceCompensatedMGF`, with its closed formula `referenceCompensatedMGF_apply`.
* `referenceProduct_eq_centeredMixedDeriv_referenceCompensatedMGF`: the reference product is the
  centred mixed derivative of `ψ`.
* `referenceProduct_eq_centeredMixedDeriv_comp_equiv`,
  `referenceRoot_eq_rpow_abs_centeredMixedDeriv_comp_equiv`: the same through an equivalence
  `e : ι ≃ {0, …, 2L-1}³`, along the list `e⁻¹(c)` of the cells, for `x ↦ ψ (x ∘ e⁻¹)`.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*, §2.3.
* [RR1] *Reference response*, Proposition 3.2.
* QED3.tex 31a47c5: l.17907–17913.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace AbelianGauge

/-- **The compensated generating function of the reference cells** ([VT]
`eq:external-Wick-product`, [RR1] Proposition 3.2): on the reference torus `(ℤ/n)³` with `2L`
cells of side `pη/2` per direction, `ψ(t) = e^{-v_η ∑_c (t_c/e)²/2} E⁽⁰⁾ e^{∑_c (t_c/e) X_c}`,
`X_c = ⟨d â_c, F⟩` the probe observables of the cells (`referenceCellSample`), `v_η` the probe
variance (`latticeVariance`) and `E⁽⁰⁾` the zero-flux field-strength law
(`cubicZeroFluxFieldLaw`). -/
def referenceCompensatedMGF (n p L : ℕ) [NeZero n] (w : Fin 4 → ℝ) (ρ μ q η e : ℝ)
    (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (t : (Fin 3 → Fin (2 * L)) → ℝ) :
    ℝ :=
  Real.exp (-latticeVariance η β * (∑ a, (e⁻¹ * t a) ^ 2) / 2) *
    ∫ F, Real.exp (∑ a, e⁻¹ * t a *
      RandomField.pairing (referenceCellSample n p η v β fun i ↦ a i) F)
      ∂cubicZeroFluxFieldLaw n w ρ μ q

/-- The closed formula of `referenceCompensatedMGF`. -/
theorem referenceCompensatedMGF_apply (n p L : ℕ) [NeZero n] (w : Fin 4 → ℝ) (ρ μ q η e : ℝ)
    (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (t : (Fin 3 → Fin (2 * L)) → ℝ) :
    referenceCompensatedMGF n p L w ρ μ q η e v β t =
      Real.exp (-latticeVariance η β * (∑ a, (e⁻¹ * t a) ^ 2) / 2) *
        ∫ F, Real.exp (∑ a, e⁻¹ * t a *
          RandomField.pairing (referenceCellSample n p η v β fun i ↦ a i) F)
          ∂cubicZeroFluxFieldLaw n w ρ μ q :=
  rfl

/-- **The reference product is the centred mixed derivative of `referenceCompensatedMGF`**
([VT] `eq:external-Wick-product`, [RR1] Proposition 3.2): `referenceProduct_eq_centeredMixedDeriv`
at the named function. -/
theorem referenceProduct_eq_centeredMixedDeriv_referenceCompensatedMGF (n p L : ℕ) [NeZero n]
    (hn : 2 ≤ n) {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3))
    {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {q : ℝ} (hq : 0 < q) {η : ℝ} (hη : 0 < η) (e c : ℝ)
    (v : ProbeSpace) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (k : ℕ) :
    referenceProduct n p L w ρ μ q η e c v β k =
      centeredMixedDeriv k c (Finset.univ : Finset (Fin 3 → Fin (2 * L))).toList
        (referenceCompensatedMGF n p L w ρ μ q η e v β) :=
  referenceProduct_eq_centeredMixedDeriv n p L hn hw hw0 hw3 hρ μ hq hη e c v hβ k

/-- **The reference product through a relabelling of the cells**: for an equivalence
`e : ι ≃ {0, …, 2L-1}³` of an index type with the reference cells, the reference product is the
centred mixed derivative of `x ↦ ψ (x ∘ e⁻¹)`, `ψ = referenceCompensatedMGF`, along the list of
the `e⁻¹(c)`, `c` in the order of `Finset.univ.toList` (`centeredMixedDeriv_map_equiv`). -/
theorem referenceProduct_eq_centeredMixedDeriv_comp_equiv (n p L : ℕ) [NeZero n]
    (hn : 2 ≤ n) {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3))
    {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {q : ℝ} (hq : 0 < q) {η : ℝ} (hη : 0 < η) (e c : ℝ)
    (v : ProbeSpace) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (k : ℕ) {ι : Type*} [DecidableEq ι]
    (eι : ι ≃ (Fin 3 → Fin (2 * L))) :
    referenceProduct n p L w ρ μ q η e c v β k =
      centeredMixedDeriv k c ((Finset.univ : Finset (Fin 3 → Fin (2 * L))).toList.map eι.symm)
        fun x ↦ referenceCompensatedMGF n p L w ρ μ q η e v β (x ∘ eι.symm) := by
  have h := centeredMixedDeriv_map_equiv eι k c
    ((Finset.univ : Finset (Fin 3 → Fin (2 * L))).toList.map eι.symm)
    (referenceCompensatedMGF n p L w ρ μ q η e v β)
  rw [List.map_map, Equiv.self_comp_symm, List.map_id] at h
  exact (referenceProduct_eq_centeredMixedDeriv_referenceCompensatedMGF n p L hn hw hw0 hw3 hρ μ
    hq hη e c v hβ k).trans h

/-- **The reference root through a relabelling of the cells** ([VT] `eq:vtm-reference-root`,
QED3.tex 31a47c5 eq:interacting-reference-error l.17907–17913): for an equivalence
`e : ι ≃ {0, …, 2L-1}³`, `Θ_k⁽⁰⁾ = |∏_i (∂_{t_i}ᵏ - c) (x ↦ ψ (x ∘ e⁻¹)) (0)|^{1/|ι|}`, the
product along the list of the `e⁻¹(c)` (`referenceProduct_eq_centeredMixedDeriv_comp_equiv`;
`|ι| = N_* = (2L)³`). -/
theorem referenceRoot_eq_rpow_abs_centeredMixedDeriv_comp_equiv (n p L : ℕ) [NeZero n]
    (hn : 2 ≤ n) {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3))
    {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {q : ℝ} (hq : 0 < q) {η : ℝ} (hη : 0 < η) (e c : ℝ)
    (v : ProbeSpace) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eι : ι ≃ (Fin 3 → Fin (2 * L))) :
    referenceRoot n p L w ρ μ q η e c v β k =
      |centeredMixedDeriv k c ((Finset.univ : Finset (Fin 3 → Fin (2 * L))).toList.map eι.symm)
        fun x ↦ referenceCompensatedMGF n p L w ρ μ q η e v β (x ∘ eι.symm)| ^
          (1 / (Fintype.card ι : ℝ)) := by
  have hcard : (Fintype.card ι : ℝ) = ((2 * L : ℕ) : ℝ) ^ 3 := by
    rw [Fintype.card_congr eι, ← Nat.cast_pow]
    congr 1
    simp
  rw [referenceRoot, hcard, referenceProduct_eq_centeredMixedDeriv_comp_equiv n p L hn hw hw0 hw3
    hρ μ hq hη e c v hβ k eι]

end AbelianGauge
