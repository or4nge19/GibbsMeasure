/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberLaw
public import GibbsMeasure.Specification.GaussianDominationCochain

/-!
# Gaussian domination of the photon–chamber-fermion law

The finite-volume law `chamberLaw` of the photon coupled to the chamber fermion has density
`e^{-‖F‖²/2} |det 𝒟̄|² / Z` on the configurations of every flux sector. Its field strength law is a
cochain law of the shape of `RandomField.isGaussianDominated_map_withDensity`, with the weight
`|det 𝒟̄|²` relative to the Gaussian of the field strength. This file proves the analytic inputs
of that statement on `chamberLaw`, and states coordinate Gaussian domination ([M] Theorem 9.2,
[Q] Theorem 3.5) with the slice Hölder inequalities as its only hypothesis.

## Main results

* `lintegral_exp_neg_sum_sq_fieldStrength_add_le`: the shifted Gaussian weight has
  `∫ e^{-‖F + β‖²/2} ≤ r^{#k-cells} C^{#(k+1)-cells}`, uniformly in the shift `β`: at fixed `A`
  the integer flux `z` is summed cell by cell, over all flux sectors.
* `shiftedPartition_photonFermion_lt_top`: `Z(β) < ∞` for every real shift `β`.
* `toReal_shiftedPartition_photonFermion_zero`: `Z(0)` is the partition function
  `∫ e^{-‖F‖²/2} |det 𝒟̄|²` of `chamberLaw`; `chamberLaw_eq_withDensity`.
* `isGaussianDominated_map_fieldStrength_chamberLaw`: on a product torus `∏ᵢ ℤ/mᵢ`, if the slice
  Hölder inequality `Z(β)^{mμ} ≤ ∏ₜ Z(timeSlice μ t β)` holds in the distinct directions of a
  list `l` with `2 + |l| > d`, the field-strength law of `chamberLaw` is Gaussian dominated with
  constant `1/2`.
* `isGaussianDominated_map_fieldStrength_chamberLaw_of_trace_eq`: the same conclusion from the
  coordinate external-field trace identity in the directions of `l` ([M] (7.42), Proposition
  7.29), with arbitrary Hilbert spaces, unitaries and Hilbert–Schmidt slice maps.

## Owed

The slice Hölder inequality is `RandomField.pow_le_prod_timeSlice_of_trace_eq` once the
coordinate external-field trace identity [LP] `eq:slab-external-trace` is proved for
`chamberLaw` on `C(n₁, n₂, n₃)`: `Z(β) = (2π)^{n₁n₂n₃} Tr ∏ⱼ (X_{j+1}⋆ Uⱼ Xⱼ)`,
`Uⱼ = e^{i⟨βⱼ^el, E⟩}`, `Xⱼ = K^{1/2} M_{βⱼ^mag}`, in each coordinate time direction (the second
direction by the `W`-covariance of the law, as in the proof of [LP] Proposition 5.1). The slice
operators of [LP] `eq:slab-electric-operators`–`eq:slab-shifted-hs` are in
`AbelianGauge.SliceTransfer`, on the configurations of the slice with all magnetic flux sectors:
`X_b` is Hilbert–Schmidt for every real magnetic perturbation
(`AbelianGauge.memLp_halfKernel_mul_magnetic`), and the electric kernels form the heat semigroup
(`AbelianGauge.lintegral_fibreDensity_heat_mul`). Still owed for `eq:slab-external-trace`: the
time-slice decomposition of the configuration measure into slice configurations, temporal links and
electric fibres ([LP] §5.1; `AbelianGauge.lintegral_mul_fibreDensity` is its one-slab form); the
slice determinant [LP] `eq:slab-slice-determinant` with the bound
`eq:slab-half-matrix-bound`; and the cyclic kernel integral of the word
(`MeasureTheory.HasL2Kernel.comp`,
`MeasureTheory.tsum_inner_comp_apply_eq_integral_of_hasL2Kernel`).

## References

* [LP] *Reflection positivity for chamber QED on the infinite lattice* (paper host, `LPM1`, the
  current source): Proposition 5.1 `thm:slab-gaussian`, `eq:slab-external-partition`,
  `eq:slab-external-trace`, `eq:slab-electric-operators`–`eq:slab-shifted-hs`.
* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host (the earlier
  source): (9.1) = [LP] `eq:slab-external-partition`, Lemma 9.1 = [LP] `eq:slab-shifted-hs`,
  Theorem 9.2 = [LP] Proposition 5.1, Proposition 7.28 = [LP] `eq:slab-external-trace`,
  Proposition 7.29 = the `W`-covariance of the law in the proof of [LP] Proposition 5.1.
* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, (2.6), (3.40),
  (3.41), Theorem 3.5.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Set Real Matrix AffineSignedPerm
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

section Shift

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

theorem measurable_exp_neg_sum_sq_fieldStrength_add (β : CubicalCell X ι (k + 1) → ℝ) :
    Measurable fun c : Configuration e r k ↦
      ENNReal.ofReal (exp (-(∑ σ, (fieldStrength e r k c σ + β σ) ^ 2) / 2)) :=
  ENNReal.measurable_ofReal.comp (measurable_exp.comp ((Finset.measurable_sum _ fun σ _ ↦
    (((measurable_pi_apply σ).comp measurable_fieldStrength).add_const _).pow_const 2).neg.div_const
      2))

/-- **[Q] (2.6) with a Maxwell shift**: `∫ e^{-‖F + β‖²/2} ≤ r^{#k-cells} C^{#(k+1)-cells}`,
`C = sup_y ∑_{j ∈ ℤ} e^{-(y + r j)²/2}`, for every real shift `β`: at fixed potential `A`, the
integer fluxes `z` of all sectors are summed cell by cell around `dA + β`. -/
theorem lintegral_exp_neg_sum_sq_fieldStrength_add_le (β : CubicalCell X ι (k + 1) → ℝ) :
    ∫⁻ c : Configuration e r k,
        ENNReal.ofReal (exp (-(∑ σ, (fieldStrength e r k c σ + β σ) ^ 2) / 2)) ≤
      ENNReal.ofReal r ^ Fintype.card (CubicalCell X ι k) *
        (⨆ y : ℝ, ∑' j : ℤ, ENNReal.ofReal (exp (-(y + r * j) ^ 2 / 2))) ^
          Fintype.card (CubicalCell X ι (k + 1)) := by
  set C := ⨆ y : ℝ, ∑' j : ℤ, ENNReal.ofReal (exp (-(y + r * j) ^ 2 / 2))
  have hΦ := measurable_exp_neg_sum_sq_fieldStrength_add (e := e) (r := r) β
  rw [lintegral_eq_tsum hΦ]
  calc ∑' z : cocycles ℤ e (k + 1), ∫⁻ (A : CubicalCell X ι k → ℝ) in univ.pi fun _ ↦ Ico 0 r,
        ENNReal.ofReal (exp (-(∑ σ,
          (fieldStrength e r k ((A, z) : Configuration e r k) σ + β σ) ^ 2) / 2))
      = ∫⁻ (A : CubicalCell X ι k → ℝ) in univ.pi fun _ ↦ Ico 0 r, ∑' z : cocycles ℤ e (k + 1),
        ENNReal.ofReal (exp (-(∑ σ,
          (fieldStrength e r k ((A, z) : Configuration e r k) σ + β σ) ^ 2) / 2)) :=
        (lintegral_tsum fun z ↦
          (hΦ.comp (measurable_mk.comp measurable_prodMk_right)).aemeasurable).symm
    _ ≤ ∫⁻ _ in univ.pi fun _ ↦ Ico 0 r, C ^ Fintype.card (CubicalCell X ι (k + 1)) := by
        refine lintegral_mono fun A ↦ ?_
        simp only [fieldStrength_mk, Pi.add_apply]
        have h := tsum_ofReal_exp_neg_sum_add_mul_sq_le (r := r) (coboundary e k A + β)
          (Subtype.val_injective (p := fun z ↦ z ∈ cocycles ℤ e (k + 1)))
        simp only [Pi.add_apply] at h
        refine le_of_eq_of_le (tsum_congr fun z ↦ ?_) h
        congr 4
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        ring
    _ = ENNReal.ofReal r ^ Fintype.card (CubicalCell X ι k) *
          C ^ Fintype.card (CubicalCell X ι (k + 1)) := by
        rw [setLIntegral_const, Real.volume_pi_Ico, mul_comm]
        simp only [sub_zero, Finset.prod_const, Finset.card_univ]

theorem lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top (hr : 0 < r)
    (β : CubicalCell X ι (k + 1) → ℝ) :
    ∫⁻ c : Configuration e r k,
        ENNReal.ofReal (exp (-(∑ σ, (fieldStrength e r k c σ + β σ) ^ 2) / 2)) < ∞ := by
  refine (lintegral_exp_neg_sum_sq_fieldStrength_add_le β).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top ?_))
  refine lt_of_le_of_lt (iSup_le fun y ↦ ?_) (ENNReal.ofReal_lt_top (r := 2 + √(2 * π) / r))
  have h := ENNReal.tsum_ofReal_exp_neg_mul_add_mul_intCast_sq_le one_half_pos hr y
  have h2 : π / (1 / 2) = 2 * π := by ring
  have h3 : ∀ j : ℤ, -(1 / 2) * (y + r * j) ^ 2 = -(y + r * j) ^ 2 / 2 := fun j ↦ by ring
  simpa only [h2, h3] using h

end Shift

section Law

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- The chamber weight `|det 𝒟̄|²` of a configuration, relative to the Gaussian of its field
strength: `photonFermionWeight = e^{-‖F‖²/2} |det 𝒟̄|²`. -/
noncomputable abbrev chamberWeight (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) : ℝ :=
  Complex.normSq (det (chamberDirac p σ w ρ M (τ * linkField c)))

/-- **The partition function with a Maxwell shift is finite** for every real shift: the
determinant is bounded, and the shifted Gaussian is summable over all flux sectors. -/
theorem shiftedPartition_photonFermion_lt_top (hr : 0 < r)
    (β : CubicalCell X (Fin (n + 1)) 2 → ℝ) :
    RandomField.shiftedPartition volume (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)
      (chamberWeight p σ w ρ M τ (r := r)) β < ∞ := by
  obtain ⟨K, hK⟩ := exists_normSq_det_chamberDirac_le p σ w ρ M
  have hK0 : 0 ≤ K := (Complex.normSq_nonneg _).trans (hK 1)
  calc RandomField.shiftedPartition volume (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)
        (chamberWeight p σ w ρ M τ (r := r)) β
      ≤ ∫⁻ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, ENNReal.ofReal
          (exp (-(∑ b, (fieldStrength _ r 1 c b + β b) ^ 2) / 2)) * ENNReal.ofReal K := by
        refine lintegral_mono fun c ↦ ?_
        rw [← ENNReal.ofReal_mul (exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hK _) (exp_pos _).le)
    _ = (∫⁻ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, ENNReal.ofReal
          (exp (-(∑ b, (fieldStrength _ r 1 c b + β b) ^ 2) / 2))) * ENNReal.ofReal K :=
        lintegral_mul_const _ (measurable_exp_neg_sum_sq_fieldStrength_add β)
    _ < ∞ := ENNReal.mul_lt_top (lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top hr β)
        ENNReal.ofReal_lt_top

theorem photonFermionWeight_eq (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    photonFermionWeight p σ w ρ M τ c =
      exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) * chamberWeight p σ w ρ M τ c :=
  rfl

/-- **`Z(0)` is the partition function of `chamberLaw`.** -/
theorem toReal_shiftedPartition_photonFermion_zero :
    (RandomField.shiftedPartition volume (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)
      (chamberWeight p σ w ρ M τ (r := r)) 0).toReal =
        ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, photonFermionWeight p σ w ρ M τ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (photonFermionWeight_nonneg p σ w ρ M τ))
    (measurable_photonFermionWeight p σ w ρ M τ).aestronglyMeasurable]
  simp only [RandomField.shiftedPartition, Pi.zero_apply, add_zero, photonFermionWeight_eq]

/-- **`chamberLaw` is the law `e^{-‖F‖²/2} |det 𝒟̄|² / Z(0)`** of `RandomField`'s Gaussian
domination. -/
theorem chamberLaw_eq_withDensity :
    chamberLaw p σ w ρ M τ r = volume.withDensity fun c ↦ ENNReal.ofReal
      (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) * chamberWeight p σ w ρ M τ c /
        (RandomField.shiftedPartition volume (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)
          (chamberWeight p σ w ρ M τ (r := r)) 0).toReal) := by
  rw [toReal_shiftedPartition_photonFermion_zero p σ w ρ M τ]
  rfl

end Law

section ProductTorus

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [DecidableEq s]
  [Fintype s] (p : (Fin (n + 1) → ℤ) →+ ∀ i, ZMod (m i)) (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → Circle)
  {r : ℝ}

/-- **Coordinate Gaussian domination of the photon–chamber-fermion law** ([M] Theorem 9.2,
[Q] Theorem 3.5, with every flux sector): on the product torus `∏ᵢ ℤ/mᵢ`, for a Clifford family
`σ`, `ρ² ≠ 1` and non-zero weights, if the shifted partition function
`Z(β) = ∫ e^{-‖F + β‖²/2} |det 𝒟̄|²` satisfies the slice Hölder inequality
`Z(β)^{mμ} ≤ ∏ₜ Z(timeSlice μ t β)` in the distinct directions of `l` with `2 + |l| > d` (in three
dimensions, two directions), then the field-strength law of `chamberLaw` is Gaussian dominated with
constant `1/2`: `∫ e^{⟨β, F⟩} ≤ e^{‖β‖²/2}`. -/
theorem isGaussianDominated_map_fieldStrength_chamberLaw (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {l : List (Fin (n + 1))} (hl : l.Nodup) (hk : n + 1 < 2 + l.length)
    (hslice : ∀ μ ∈ l, ∀ β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ,
      (RandomField.shiftedPartition volume (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)
        (chamberWeight p σ w ρ M τ (r := r)) β).toReal ^ m μ ≤
      ∏ t, (RandomField.shiftedPartition volume (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)
        (chamberWeight p σ w ρ M τ (r := r)) (RandomField.timeSlice μ t β)).toReal) :
    RandomField.IsGaussianDominated (1 / 2)
      ((chamberLaw p σ w ρ M τ r).map (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)) := by
  have hpos : RandomField.shiftedPartition volume (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)
      (chamberWeight p σ w ρ M τ (r := r)) 0 ≠ 0 := by
    intro h
    have := toReal_shiftedPartition_photonFermion_zero p σ w ρ M τ (r := r)
    rw [h, ENNReal.toReal_zero] at this
    exact (integral_photonFermionWeight_pos p σ w ρ M τ hr hσσ hw hρ).ne this
  rw [chamberLaw_eq_withDensity p σ w ρ M τ]
  exact RandomField.isGaussianDominated_of_forall_mem_pow_le_prod_timeSlice measurable_fieldStrength
    (measurable_normSq_det_chamberDirac_linkField p σ w ρ M τ)
    (fun β ↦ (shiftedPartition_photonFermion_lt_top p σ w ρ M τ hr β).ne) hpos hl
    (by simpa using hk) fun μ hμ β ↦ by simpa using hslice μ hμ β

/-- **Coordinate Gaussian domination from the external-field trace identity** ([M] Theorem 9.2
from Propositions 7.28, 7.29). Suppose that in each direction `μ` of `l`, with times ordered by
`e μ`, the shifted partition function is a transfer-operator trace
`Z(β) = C_μ tr(∏ⱼ U_μ(electric part at time j) X_μ(β at j) X_μ(β at j)⋆)`, with unitaries `U_μ`
(`U_μ(0) = 1`) and Hilbert–Schmidt maps `X_μ` of the magnetic slices between arbitrary Hilbert
spaces (for [M]: the direct sums over all magnetic fluxes). Then the field-strength law of
`chamberLaw` is Gaussian dominated with constant `1/2`. -/
theorem isGaussianDominated_map_fieldStrength_chamberLaw_of_trace_eq (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {l : List (Fin (n + 1))} (hl : l.Nodup) (hk : n + 1 < 2 + l.length)
    {E F : Fin (n + 1) → Type*} [∀ μ, NormedAddCommGroup (E μ)] [∀ μ, InnerProductSpace ℂ (E μ)]
    [∀ μ, CompleteSpace (E μ)] [∀ μ, NormedAddCommGroup (F μ)] [∀ μ, InnerProductSpace ℂ (F μ)]
    [∀ μ, CompleteSpace (F μ)] {ιE ιF : Fin (n + 1) → Type*}
    (e : ∀ μ, Fin (m μ) ≃ ZMod (m μ)) (b : ∀ μ, HilbertBasis (ιE μ) ℂ (E μ))
    (c : ∀ μ, HilbertBasis (ιF μ) ℂ (F μ))
    (C : Fin (n + 1) → ℝ) (hC : ∀ μ, 0 ≤ C μ)
    (U : ∀ μ, (CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) → unitary (F μ →L[ℂ] F μ))
    (hU : ∀ μ, U μ 0 = 1)
    (X : ∀ μ, (CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) → E μ →L[ℂ] F μ)
    (hX : ∀ μ β, ∑' i, ‖X μ β (b μ i)‖ₑ ^ 2 ≠ ∞)
    (htr : ∀ μ ∈ l, ∀ β, ((RandomField.shiftedPartition volume
      (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1) (chamberWeight p σ w ρ M τ (r := r))
        β).toReal : ℂ) = C μ * ∑' k, ⟪c μ k, (List.ofFn fun j ↦
          (U μ (RandomField.electricSlice μ (e μ j) β) : F μ →L[ℂ] F μ) *
            (X μ (RandomField.timeSlice μ (e μ j) β) ∘L
              ContinuousLinearMap.adjoint
                (X μ (RandomField.timeSlice μ (e μ j) β)))).prod (c μ k)⟫_ℂ) :
    RandomField.IsGaussianDominated (1 / 2)
      ((chamberLaw p σ w ρ M τ r).map (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)) :=
  isGaussianDominated_map_fieldStrength_chamberLaw p σ w ρ M τ hr hσσ hw hρ hl hk
    fun μ hμ β ↦ RandomField.pow_le_prod_timeSlice_of_trace_eq (A := fun i ↦ ZMod (m i))
      (k := 2) μ (e μ)
      (Z := fun β ↦ (RandomField.shiftedPartition volume
        (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1) (chamberWeight p σ w ρ M τ (r := r))
          β).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) (b μ) (c μ) (hC μ) (U μ) (hU μ) (X μ) (hX μ) (htr μ hμ) β

end ProductTorus

end AbelianGauge
