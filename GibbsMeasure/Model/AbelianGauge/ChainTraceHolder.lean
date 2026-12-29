/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTraceHilbertSchmidt
public import GibbsMeasure.Model.AbelianGauge.ChamberChainTrace
public import GibbsMeasure.Specification.ReflectionPositivity.TraceHolder

/-!
# The trace Hölder bound of the chamber functional along a mirror family

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`
(L4256–4287), the Hölder half of its proof (L4310–4322): on a torus cut along a chain of
`2(K + 1)` slabs of a mirror family `m` (`m ⬝ m ∣ 2`: the coordinate AND the diagonal families),
closed by any period (straight or sheared, so the original torus need not be straightened; "the
step that permits odd original sides", L4327–4331), with insertions dominated by a slab Gaussian,

  `|Z[G]|^{2(K+1)} ≤ ∏ⱼ |Tr (𝔖ⱼ⋆ 𝔖ⱼ)^{K+1}|`,

`𝔖ⱼ` the slab operator of the slab `j` (eq:slab-trace L1729–1734 and eq:slab-schatten-holder
L1825–1828 with every exponent `2(K + 1)`). The slabs may have different heights. The second half
of `prop:unequal-slabs`, `Tr (𝔖ⱼ⋆ 𝔖ⱼ)^{K+1} = Z_{𝕋ⱼ}[fold Gⱼ]` (eq:sides-slab-norm, the reflection
rule on the straightened tori), is not proved here (route `lanes/c10/r105/route.md` §vi,
FOLD-TRACE; Divergences C10-DIAG-CONSUMERS).

* `ContinuousLinearMap.norm_tsum_inner_prod_ofFn_rev_pow_le`: the trace Hölder inequality for a
  product of `2(K + 1)` Hilbert–Schmidt operators listed from the top (reindexed by `Fin.rev`).
* `AbelianGauge.norm_integral_photonFermionWeight_pow_le_prod_trace`: the bound, with the
  hypotheses of `integral_photonFermionWeight_eq_tsum_inner`; every slab operator is
  Hilbert–Schmidt (`CubicalCochain.tsum_enorm_transferOp_sigmaSlabKernel_sq_ne_top`).
* `AbelianGauge.norm_integral_photonFermionWeight_pow_le_prod_trace_one`: the witness of its
  analytic hypotheses — the instance at the partition function (constant insertions, symmetric
  collar split).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §4.2 `thm:slab-operators`, §10 `prop:unequal-slabs`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
open scoped InnerProductSpace

namespace AbelianGauge

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) (r : ℝ) {K : ℕ} {s : Fin (2 * K + 2 + 1) → X}
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ) {q : Fin (2 * K + 2 + 1) → O}
  [DecidableEq X] [DecidableEq T] [Fintype T] {S : Type*} [Fintype S] [DecidableEq S]
  (σ : Fin (n + 1) → Matrix S S ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (S ⊕ S))]
  [∀ k, Fintype (keySite h m (S ⊕ S) k)]
  [∀ j, Fintype (chainBlockSite h m (S ⊕ S) (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × (S ⊕ S))]

/-- **The trace Hölder inequality for a product listed from the top**: for `2(K + 1)`
Hilbert–Schmidt operators `Tⱼ`, `|Tr (T_{2K+1} ⋯ T₀)|^{2(K+1)} ≤ ∏ⱼ |Tr (Tⱼ⋆ Tⱼ)^{K+1}|`
(`ContinuousLinearMap.norm_tsum_inner_prod_ofFn_pow_le`, reindexed by `Fin.rev`). -/
theorem _root_.ContinuousLinearMap.norm_tsum_inner_prod_ofFn_rev_pow_le {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis ι ℂ E)
    (K : ℕ) (T : Fin (2 * K + 2) → E →L[ℂ] E) (hT : ∀ j, ∑' i, ‖T j (b i)‖ₑ ^ 2 ≠ ⊤) :
    ‖∑' i, ⟪b i, (List.ofFn fun l ↦ T l.rev).prod (b i)⟫_ℂ‖ ^ (2 * (K + 1)) ≤
      ∏ j, ‖∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (T j) * T j) ^ (K + 1)) (b i)⟫_ℂ‖ := by
  refine (ContinuousLinearMap.norm_tsum_inner_prod_ofFn_pow_le b (K + 1) (fun l ↦ T l.rev)
    fun l ↦ hT l.rev).trans (le_of_eq ?_)
  exact Equiv.prod_comp Fin.revPerm fun j ↦
    ‖∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (T j) * T j) ^ (K + 1)) (b i)⟫_ℂ‖

/-- **The trace Hölder bound of the chamber functional along a mirror family** ([LP1]
`prop:unequal-slabs`, `eq:sides-holder` before the fold identity eq:sides-slab-norm; a reduction
of `eq:sides-holder` to the trace of the slab operators, NOT the source statement): with the
hypotheses of `integral_photonFermionWeight_eq_tsum_inner` for a chain of `2(K + 1)` slabs (any
mirror family `m ⬝ m ∣ 2`, any closing period, any heights, insertions `Y_l` dominated by a slab
Gaussian) and in every countable Hilbert basis `b` of the collar space,
`|Z[G]|^{2(K+1)} ≤ ∏ⱼ |∑ᵢ ⟪bᵢ, (𝔖ⱼ⋆ 𝔖ⱼ)^{K+1} bᵢ⟫|`, `𝔖ⱼ` the slab operator of the slab `j`
(`ContinuousLinearMap.norm_tsum_inner_prod_ofFn_pow_le`). -/
theorem norm_integral_photonFermionWeight_pow_le_prod_trace (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ δ + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (2 * K + 2)) - s 0))
    (hπ : π (s (Fin.last (2 * K + 2)) - s 0) = 0) (hq : q (Fin.last (2 * K + 2)) = q 0)
    (hgap : ∀ j : Fin (2 * K + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 * δ < h (s j.succ) + ofs (q j.succ))
    (hσ : ∀ μ, (σ μ).IsHermitian) (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    {Y : (l : Fin (2 * K + 2)) → ChainSlabVar p ofs hfin δ s q l → ℝ}
    (hYm : ∀ l, Measurable (Y l)) {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ p (Pi.single i 1)) hfin δ r θ
      (s l.succ - s l.castSucc) (ofs (q (finRotate (2 * K + 2) l).castSucc)) D ≤
        CY * slabGauss (fun i ↦ p (Pi.single i 1)) hfin δ r κ (s l.succ - s l.castSucc)
          (ofs (q (finRotate (2 * K + 2) l).castSucc)) D)
    {G : (CubicalCell T (Fin (n + 1)) (1 + 1) → ℝ) → ℝ} (hG : Measurable G)
    (hYG : ∀ x, G (torusField r (fun i ↦ (π.comp p) (Pi.single i 1)) x) =
      ∏ l, Y l (chainSlab p π s (fun j ↦ ofs (q j)) hfin δ l x))
    [MeasurableSpace (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs
      (boxReal r 0) (Measure.count : Measure ℤ)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2)))))) :
    ‖((∫ c, photonFermionWeight (π.comp p) σ w ρ M τ c * G (fieldStrength _ r 1 c) : ℝ) : ℂ)‖ ^
        (2 * (K + 1)) ≤
      ∏ j : Fin (2 * K + 2), ‖∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 (boxReal r 0) Measure.count
          (ofs (q j.castSucc)) (h (s j.succ - s j.castSucc) + ofs (q j.succ)))
        (sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ p (Pi.single i 1)) hfin δ (s j.succ - s j.castSucc)
          (q j.castSucc) (q (finRotate (2 * K + 2) j).castSucc)
          (chainSlabIntegrand h m p π hfin δ r ofs (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ
            hq (chainGap_two ofs hδ hgap) θ (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) j))) *
        transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 (boxReal r 0) Measure.count
          (ofs (q j.castSucc)) (h (s j.succ - s j.castSucc) + ofs (q j.succ)))
        (sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ p (Pi.single i 1)) hfin δ (s j.succ - s j.castSucc)
          (q j.castSucc) (q (finRotate (2 * K + 2) j).castSucc)
          (chainSlabIntegrand h m p π hfin δ r ofs (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ
            hq (chainGap_two ofs hδ hgap) θ (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) j))) ^
          (K + 1)) (b i)⟫_ℂ‖ := by
  have _ : Fintype O := Fintype.ofFinite O
  have hδ0 : 0 ≤ δ := by omega
  have hHS : ∀ j : Fin (2 * K + 2), ∑' i, ‖transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 (boxReal r 0) Measure.count
          (ofs (q j.castSucc)) (h (s j.succ - s j.castSucc) + ofs (q j.succ)))
        (sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ p (Pi.single i 1)) hfin δ (s j.succ - s j.castSucc)
          (q j.castSucc) (q (finRotate (2 * K + 2) j).castSucc)
          (chainSlabIntegrand h m p π hfin δ r ofs (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ
            hq (chainGap_two ofs hδ hgap) θ (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) j))
          (b i)‖ₑ ^ 2 ≠ ⊤ := fun j ↦ by
    obtain ⟨C, hC0, hC⟩ := norm_chainSlabIntegrand_le (m := m) p π hfin δ r ofs
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ hq (chainGap_two ofs hδ hgap) θ κ
      (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) j hCY
      (fun D S ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) θ D) (hY j D) S)
    have hHv := chainHeight_add_eq (h := h) (s := s) ofs hq j
    have hlt : ofs (q j.castSucc) + δ + δ <
        h (s j.succ - s j.castSucc) + ofs (q (finRotate (2 * K + 2) j).castSucc) := by
      have := hgap j
      simp only [chainHeight, map_sub] at hHv ⊢
      omega
    refine tsum_enorm_transferOp_sigmaSlabKernel_sq_ne_top (boxReal r 0) Measure.count _ _ _ ?_
      ?_ b
    · exact fun I I' ↦ (measurable_chainSlabIntegrand_apply (m := m) p π hfin δ r ofs _ w ρ M τ
        hq (chainGap_two ofs hδ hgap) θ (fun l S ↦ measurable_repr_algebraMap
          (f := fun D ↦ (Y l D : ℂ)) (Complex.measurable_ofReal.comp (hYm l)) S) j I I').comp
        (measurable_slabAssemble _ _ _ _)
    · exact lintegral_slabKernel_sq_ne_top hr hκ 0 hδ0 hHv hlt hC0 fun x w x' I' I ↦ hC _ I' I
  have e := integral_photonFermionWeight_eq_tsum_inner p π hfin δ r ofs σ w ρ M τ hr hm hh hδ hδe
    hsurj hker hπ hq hgap hσ θ hYm hκ hCY hY hG hYG b
  have key := ContinuousLinearMap.norm_tsum_inner_prod_ofFn_rev_pow_le b K _ hHS
  exact (le_of_eq (congrArg (fun z : ℂ ↦ ‖z‖ ^ (2 * (K + 1))) e)).trans key

/-- **The hypotheses of `norm_integral_photonFermionWeight_pow_le_prod_trace` on the insertions
hold for the partition function** (the witness): with the constant insertions and the symmetric
collar split (`abs_one_mul_slabWeight_le`), `|Z[1]|^{2(K+1)} ≤ ∏ⱼ |Tr (𝔖ⱼ[1]⋆ 𝔖ⱼ[1])^{K+1}|` for
every chain of `2(K + 1)` slabs along a mirror family. -/
theorem norm_integral_photonFermionWeight_pow_le_prod_trace_one (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hδ : 1 ≤ δ)
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ δ + 1) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (2 * K + 2)) - s 0))
    (hπ : π (s (Fin.last (2 * K + 2)) - s 0) = 0) (hq : q (Fin.last (2 * K + 2)) = q 0)
    (hgap : ∀ j : Fin (2 * K + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 * δ < h (s j.succ) + ofs (q j.succ))
    (hσ : ∀ μ, (σ μ).IsHermitian)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs
      (boxReal r 0) (Measure.count : Measure ℤ)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m (S ⊕ S) (ofs c) ×ₗ Fin 2)))))) :
    ‖((∫ c : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1,
        photonFermionWeight (π.comp p) σ w ρ M τ c : ℝ) : ℂ)‖ ^ (2 * (K + 1)) ≤
      ∏ j : Fin (2 * K + 2), ‖∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 (boxReal r 0) Measure.count
          (ofs (q j.castSucc)) (h (s j.succ - s j.castSucc) + ofs (q j.succ)))
        (sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ p (Pi.single i 1)) hfin δ (s j.succ - s j.castSucc)
          (q j.castSucc) (q (finRotate (2 * K + 2) j).castSucc)
          (chainSlabIntegrand h m p π hfin δ r ofs (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ
            hq (chainGap_two ofs hδ hgap) (fun _ ↦ 1 / 4) (fun _ _ ↦ 1) j))) *
        transferOp
        (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 (boxReal r 0) Measure.count
          (ofs (q j.castSucc)) (h (s j.succ - s j.castSucc) + ofs (q j.succ)))
        (sigmaCollarMeasure (fun i ↦ p (Pi.single i 1)) hfin δ 1 ofs (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ p (Pi.single i 1)) hfin δ (s j.succ - s j.castSucc)
          (q j.castSucc) (q (finRotate (2 * K + 2) j).castSucc)
          (chainSlabIntegrand h m p π hfin δ r ofs (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ
            hq (chainGap_two ofs hδ hgap) (fun _ ↦ 1 / 4) (fun _ _ ↦ 1) j))) ^
          (K + 1)) (b i)⟫_ℂ‖ := by
  have key := norm_integral_photonFermionWeight_pow_le_prod_trace p π hfin δ r ofs σ w ρ M τ hr
    hm hh hδ hδe hsurj hker hπ hq hgap hσ (fun _ ↦ 1 / 4) (Y := fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) (κ := 1 / 4) (CY := 1) (by norm_num) zero_le_one
    (fun _ D ↦ abs_one_mul_slabWeight_le p hfin δ r _ _ D) (G := fun _ ↦ 1) measurable_const
    (fun _ ↦ (Finset.prod_const_one).symm) b
  simpa only [mul_one, Complex.ofReal_one, map_one] using key

end AbelianGauge
