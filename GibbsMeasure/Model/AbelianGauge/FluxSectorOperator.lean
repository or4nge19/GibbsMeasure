/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.FluxSectorPath
public import GibbsMeasure.Model.AbelianGauge.SliceTrace
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.CompMeasurableEquiv

/-!
# The slice operators on the σ₀-unfolded slice space

The slice operators of `SliceOperator` carried to the σ₀-unfolded slice spaces
`H = ⊕_w L²(C^k(ℝ) ⧸ r Z^k(ℤ); ℂ^I)` of [LP1, §5.1] by the splitting unitaries `sectorL2Equiv`.
The electric kernels vanish off the trivial flux sector, since the gauge translations have no flux
(`gaugeAverage_eq_zero_of_fluxSector_ne_zero`), so the operators act within each flux sector.

## Main definitions

* `AbelianGauge.sectorSliceX`: `X_b = K^{1/2} M_b : H^s → H^l` on the σ₀-unfolded spaces.
* `AbelianGauge.sectorSliceTranslation`: the translation `U = e^{i⟨β, E⟩}` on `H^l`.

## Main results

* `hasL2Kernel_sectorL2Equiv_conj`: a slice operator with kernel `K` has, on the σ₀-unfolded
  spaces, the kernel `K` read through the splitting.
* `hasL2Kernel_sectorSliceX`, `halfKernelMul_sectorEquiv`: the kernel of `X_b` is sector-diagonal,
  `[u' = u] κ(q' - q) e^{-‖d A + r s(u) + b‖²/4} N` ([LP1, eq:slab-magnetic-multiplier]; for
  `s = cellSection` the magnetic curvature is `d A + r u 1_{σ₀}`, `magneticWeight_sectorEquiv`).
* `coeFn_sectorSliceTranslation`: `U` translates by the splitting of `c`, within each sector for
  a real translation.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1: eq:slab-electric-operators, eq:slab-magnetic-multiplier, eq:slab-external-trace.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-! ### The electric kernels vanish off the trivial sector -/

section Kernel

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ}
  {k : ℕ}

/-- **A gauge average of a function of the trivial sector is a function of the trivial sector**:
the gauge translations `[d a, 0]` have no flux. -/
theorem gaugeAverage_eq_zero_of_fluxSector_ne_zero (ζ : CubicalCell (∀ i, ZMod (n i)) ι k → ℤ)
    {f : Configuration (torusSteps n) r (k + 1) → ℂ}
    (hf : ∀ c, fluxSector n r (k + 1) c ≠ 0 → f c = 0)
    {c : Configuration (torusSteps n) r (k + 1)} (hc : fluxSector n r (k + 1) c ≠ 0) :
    gaugeAverage (torusSteps n) r k ζ f c = 0 := by
  have h : ∀ a : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ, gaugeCharacter r ζ a *
      f (c - realShift (torusSteps n) r (k + 1) (coboundary (torusSteps n) k a)) = 0 :=
    fun a ↦ by rw [hf _ (by rwa [map_sub, fluxSector_realShift, sub_zero]), mul_zero]
  simp only [gaugeAverage, h, integral_zero, mul_zero]

/-- **The half electric kernel vanishes off the trivial sector.** -/
theorem halfKernel_eq_zero_of_fluxSector_ne_zero (ζ : CubicalCell (∀ i, ZMod (n i)) ι k → ℤ)
    (w : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℝ)
    {c : Configuration (torusSteps n) r (k + 1)} (hc : fluxSector n r (k + 1) c ≠ 0) :
    halfKernel (torusSteps n) r k ζ w c = 0 :=
  gaugeAverage_eq_zero_of_fluxSector_ne_zero ζ
    (fun _ h ↦ cfibreDensity_eq_zero_of_fluxSector_ne_zero h) hc

/-- **The electric kernel vanishes off the trivial sector.** -/
theorem electricKernel_eq_zero_of_fluxSector_ne_zero
    (ζ : CubicalCell (∀ i, ZMod (n i)) ι k → ℤ) (w : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℝ)
    {c : Configuration (torusSteps n) r (k + 1)} (hc : fluxSector n r (k + 1) c ≠ 0) :
    electricKernel (torusSteps n) r k ζ w c = 0 :=
  gaugeAverage_eq_zero_of_fluxSector_ne_zero ζ
    (fun _ h ↦ cfibreDensity_eq_zero_of_fluxSector_ne_zero h) hc

end Kernel

/-! ### The slice operators in the σ₀-unfolded model -/

section Operator

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ}
  {k : ℕ}
  (s : (Set.powersetCard ι (k + 1 + 1) → ℤ) →+ cocycles ℤ (torusSteps n) (k + 1 + 1))
  (hs : ∀ w, periods 0 ((s w : cocycles ℤ (torusSteps n) (k + 1 + 1)) :
    CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) → ℤ) = w)
  {I J : Type*}

/-- **The magnetic weight in the σ₀-unfolded model** ([LP1, eq:slab-magnetic-multiplier]): on the
slice `[A, s(u)]` it is `e^{-‖d A + r s(u) + b‖²/4} N`; for `s = cellSection` the magnetic
curvature is `d A + r u 1_{σ₀}`. -/
theorem magneticWeight_sectorEquiv (b : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) → ℝ)
    (N : Configuration (torusSteps n) r (k + 1) → Matrix I J ℂ)
    (u : Set.powersetCard ι (k + 1 + 1) → ℤ) (A : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℝ)
    (i : I) (j : J) :
    magneticWeight (torusSteps n) r k b N
        (sectorEquiv s hs (u, (A : ClosedShiftQuotient (torusSteps n) r (k + 1)))) i j =
      (Real.exp (-(∑ σ, (coboundary (torusSteps n) (k + 1) A σ +
        r * ((s u : cocycles ℤ (torusSteps n) (k + 1 + 1)) :
          CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) → ℤ) σ + b σ) ^ 2) / 4) : ℂ) *
        N (sectorEquiv s hs (u, (A : ClosedShiftQuotient (torusSteps n) r (k + 1)))) i j := by
  rw [magneticWeight, fieldStrength_sectorEquiv]
  rfl

/-- **The kernel of `X_b` in the σ₀-unfolded model is sector-diagonal** ([LP1, §5.1]): between the
slices `[q', s(u')]` and `[q, s(u)]` it vanishes unless `u' = u`, and is then the half kernel of the
trivial sector at `q' - q` times the magnetic weight. -/
theorem halfKernelMul_sectorEquiv (ζ : I → CubicalCell (∀ i, ZMod (n i)) ι k → ℤ)
    (w : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℝ)
    (b : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) → ℝ)
    (N : Configuration (torusSteps n) r (k + 1) → Matrix I J ℂ)
    (u' u : Set.powersetCard ι (k + 1 + 1) → ℤ)
    (q' q : ClosedShiftQuotient (torusSteps n) r (k + 1))
    (i : I) (j : J) :
    halfKernelMul (torusSteps n) r k ζ w b N ((sectorEquiv s hs (u', q'), i),
        (sectorEquiv s hs (u, q), j)) =
      if u' = u then halfKernel (torusSteps n) r k (ζ i) w
          (quotientRealShift (torusSteps n) r (k + 1) (q' - q)) *
        magneticWeight (torusSteps n) r k b N (sectorEquiv s hs (u, q)) i j else 0 := by
  rw [halfKernelMul]
  split_ifs with hu
  · subst hu
    rw [sectorEquiv_sub_sectorEquiv]
  · rw [halfKernel_eq_zero_of_fluxSector_ne_zero, zero_mul]
    rw [← map_sub, Prod.mk_sub_mk, fluxSector_sectorEquiv]
    exact sub_ne_zero.2 hu

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype J]
  [MeasurableSpace J] [MeasurableSingletonClass J]

omit [MeasurableSingletonClass I] [MeasurableSingletonClass J] in
/-- **Operators with kernels on the σ₀-unfolded model**: the conjugate of a slice operator with
kernel `K` by the splitting unitaries has the kernel `K` read through the splitting. -/
theorem hasL2Kernel_sectorL2Equiv_conj (hr : 0 < r)
    {T : Lp ℂ 2 (sliceMeasure (torusSteps n) r (k + 1) J) →L[ℂ]
      Lp ℂ 2 (sliceMeasure (torusSteps n) r (k + 1) I)}
    {K : (Configuration (torusSteps n) r (k + 1) × I) ×
      (Configuration (torusSteps n) r (k + 1) × J) → ℂ} (hT : HasL2Kernel T K) :
    HasL2Kernel ((sectorL2Equiv s hs I hr : Lp ℂ 2 (sliceMeasure (torusSteps n) r (k + 1) I) →L[ℂ]
        Lp ℂ 2 (sectorSliceMeasure n r (k + 1) I)) ∘L T ∘L
          ((sectorL2Equiv s hs J hr).symm : Lp ℂ 2 (sectorSliceMeasure n r (k + 1) J) →L[ℂ]
            Lp ℂ 2 (sliceMeasure (torusSteps n) r (k + 1) J)))
      fun p : (((Set.powersetCard ι (k + 1 + 1) → ℤ) ×
          ClosedShiftQuotient (torusSteps n) r (k + 1)) × I) ×
        (((Set.powersetCard ι (k + 1 + 1) → ℤ) ×
          ClosedShiftQuotient (torusSteps n) r (k + 1)) × J) ↦
        K ((sectorEquiv s hs p.1.1, p.1.2), (sectorEquiv s hs p.2.1, p.2.2)) :=
  hT.compMeasurableEquivₗᵢ _ _ _ _

variable (I J) in
/-- **The slice operator `X_b = K^{1/2} M_b : H^s → H^l` on the σ₀-unfolded slice spaces**
([LP1, eq:slab-magnetic-multiplier]): `sliceX` carried by the splitting unitaries
(`hasL2Kernel_sectorSliceX`: the sector-diagonal kernel). -/
def sectorSliceX (hr : 0 < r) (ζ : I → CubicalCell (∀ i, ZMod (n i)) ι k → ℤ)
    (w : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℝ)
    (b : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) → ℝ)
    (N : Configuration (torusSteps n) r (k + 1) → Matrix I J ℂ) :
    Lp ℂ 2 (sectorSliceMeasure n r (k + 1) J) →L[ℂ] Lp ℂ 2 (sectorSliceMeasure n r (k + 1) I) :=
  (sectorL2Equiv s hs J hr).toContinuousLinearEquiv.arrowCongr
    (sectorL2Equiv s hs I hr).toContinuousLinearEquiv (sliceX (torusSteps n) r k ζ w b N)

variable (I) in
/-- **The translation `Φ ↦ Φ(· + c)` on the σ₀-unfolded slice space** `H^l`
([LP1, eq:slab-external-trace]: `U = e^{i⟨β, E⟩}` for `c = [β, 0]`): `sliceTranslation` carried by
the splitting unitary (`coeFn_sectorSliceTranslation`). -/
def sectorSliceTranslation (hr : 0 < r) (c : Configuration (torusSteps n) r (k + 1)) :
    Lp ℂ 2 (sectorSliceMeasure n r (k + 1) I) →L[ℂ] Lp ℂ 2 (sectorSliceMeasure n r (k + 1) I) :=
  (sectorL2Equiv s hs I hr).conjStarAlgEquiv (sliceTranslation I hr c)

/-- **The slice operator `X_b = K^{1/2} M_b` on the σ₀-unfolded model** ([LP1,
eq:slab-magnetic-multiplier]): the conjugate of `sliceX` by the splitting unitaries is the
sector-diagonal kernel operator with kernel
`((u', q', i), (u, q, j)) ↦ [u' = u] κ_{ζ_i}(q' - q) e^{-‖d A + r s(u) + b‖²/4} N_{ij}`. -/
theorem hasL2Kernel_sectorSliceX (hr : 0 < r)
    (ζ : I → CubicalCell (∀ i, ZMod (n i)) ι k → ℤ)
    (w : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℝ)
    (b : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) → ℝ)
    {N : Configuration (torusSteps n) r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C) :
    HasL2Kernel (sectorSliceX s hs I J hr ζ w b N)
      fun p : (((Set.powersetCard ι (k + 1 + 1) → ℤ) ×
          ClosedShiftQuotient (torusSteps n) r (k + 1)) × I) ×
        (((Set.powersetCard ι (k + 1 + 1) → ℤ) ×
          ClosedShiftQuotient (torusSteps n) r (k + 1)) × J) ↦
        if p.1.1.1 = p.2.1.1 then halfKernel (torusSteps n) r k (ζ p.1.2) w
            (quotientRealShift (torusSteps n) r (k + 1) (p.1.1.2 - p.2.1.2)) *
          magneticWeight (torusSteps n) r k b N (sectorEquiv s hs p.2.1) p.1.2 p.2.2 else 0 := by
  have h := hasL2Kernel_sectorL2Equiv_conj s hs hr
    (hasL2Kernel_sliceX (memLp_halfKernelMul hr ζ w b hN hNC))
  refine HasL2Kernel.congr_kernel (funext fun p ↦ ?_) (HasL2Kernel.congr_op ?_ h)
  · exact halfKernelMul_sectorEquiv s hs ζ w b N _ _ _ _ _ _
  · rfl

omit [MeasurableSingletonClass I] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- **The electric translations on the σ₀-unfolded model** ([LP1, eq:slab-external-trace],
`U = e^{i⟨β, E⟩}`): the conjugate of the translation by a configuration `c` is the translation by
its splitting, `Φ(p, i) ↦ Φ(p + s⁻¹(c), i)`; a real translation `c = [β, 0]` translates every flux
sector by `[β]` (`sectorEquiv_zero_left`). -/
theorem coeFn_sectorSliceTranslation (hr : 0 < r)
    (c : Configuration (torusSteps n) r (k + 1)) (φ : Lp ℂ 2 (sectorSliceMeasure n r (k + 1) I)) :
    (sectorSliceTranslation s hs I hr c φ : _ → ℂ) =ᵐ[sectorSliceMeasure n r (k + 1) I]
      fun p ↦ φ (p.1 + (sectorEquiv s hs).symm c, p.2) := by
  have hf : MeasurePreserving ((sectorMeasurableEquiv (r := r) s hs).prodCongr
      (MeasurableEquiv.refl I)) (sectorSliceMeasure n r (k + 1) I)
        (sliceMeasure (torusSteps n) r (k + 1) I) :=
    (measurePreserving_sectorEquiv s hs hr).prod (MeasurePreserving.id _)
  have hψ := Lp.coeFn_compMeasurePreserving φ (hf.symm _)
  have hsh := (measurePreserving_sliceShift (I := I) hr c).comp hf
  filter_upwards [coeFn_sectorL2Equiv s hs I hr ((sliceTranslation I hr c : Lp ℂ 2
      (sliceMeasure (torusSteps n) r (k + 1) I) →L[ℂ] _) ((sectorL2Equiv s hs I hr).symm φ)),
    hf.quasiMeasurePreserving.ae_eq_comp
      (coeFn_sliceTranslation hr c ((sectorL2Equiv s hs I hr).symm φ)),
    hsh.quasiMeasurePreserving.ae_eq_comp hψ] with p h1 h2 h3
  refine h1.trans (h2.trans (h3.trans ?_))
  change φ ((sectorEquiv s hs).symm (sectorEquiv s hs p.1 + c), p.2) = _
  rw [map_add, AddEquiv.symm_apply_apply]

end Operator

end AbelianGauge
