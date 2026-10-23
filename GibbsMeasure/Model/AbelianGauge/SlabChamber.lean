/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.SlabBerezin
public import GibbsMeasure.Model.AbelianGauge.SliceDeterminant
public import GibbsMeasure.Model.AbelianGauge.SlabTrace
public import GibbsMeasure.Model.AbelianGauge.ChamberFunctional
public import GibbsMeasure.Model.AbelianGauge.FluxSector

/-!
# The slab trace of the chamber functional with Grassmann insertions

On the photon lattice `T × Y` with the slab background (`slabBackground`: a spatial field and the
antiperiodic seam at one time), the chamber Berezin integral with insertions in the half-slabs
(`AffineSignedPerm.berezin_exp_chamberDirac_mul_eq_trace`) is, for every configuration, a trace
of slab fermion matrices which depend only on the slices and the temporal phases of the slab
(`berezin_exp_chamberDirac_slabBackground_mul_eq_trace`). With the Maxwell weight split over the
slabs, the integrand of the chamber functional is the trace of the slab integrands
`chamberSlabIntegrand`, and the slab trace formula gives [LP] `eq:slab-trace` with insertions:

`∫ e^{-‖F‖²/2} ∫ e^{-ψ̄ 𝒟 ψ} ∏ⱼ Yⱼ = Tr (𝔖[G₀] ⋯ 𝔖[G_{k+1}])`

(`integral_berezin_exp_chamberDirac_mul_eq_tsum_inner_slabOp`, and on the chamber functional
`chamberFunctional_halfSlab_eq_tsum_inner_slabOp`), for slab integrands with measurable entries
and square-integrable absolute kernels.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-kernel`, `eq:slab-trace`, §5.1.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)]

/-! ### The slice form of the chamber Berezin integral -/

variable (s) in
/-- **The phase of a link-plane crossing mode** at the temporal phases `θ` of its time: the
character of the time link under the mode, with charge `-1` for `ε = 0` and `+1` for `ε = 1`. -/
noncomputable def slabModePhase (θ : CubicalCell Y (Fin n) 0 → AddCircle r)
    (m : SlabIndex s n Y ×ₗ Fin 2) : ℂ :=
  ((AddCircle.toCircle (θ (vertexEquiv (slabLabel (ofLex m).1).1.1)) ^
    (if (ofLex m).2 = 0 then (-1 : ℤ) else 1) : Circle) : ℂ)

/-- **The chamber Berezin integral with half-slab insertions in slice form**: for the slab
background with the seam at `t₀` and a configuration `x`, the trace of
`berezin_exp_chamberDirac_mul_eq_trace` in terms of the spatial slices and the temporal phases of
`x`. -/
theorem berezin_exp_chamberDirac_slabBackground_mul_eq_trace {k : ℕ} (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (x : Configuration (timeSteps τ e') r 1)
    (Yu Yl : Fin (k + 2) → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i, Yu i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i, Yl i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))) :
    berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w ρ M
        (slabBackground bgs t₀ * linkField x))) *
      (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j) (pairBlocks Yu Yl j)).prod) =
      trace (List.ofFn fun i ↦ slabFermionMatrix (IsNilpotent.exp (gaussianForm
          (spatialBlock τ e' γ w ρ M
            (bgs * linkField (configurationSlice τ e' r 1 (e i + τ) x)))ᴴ) * Yu i) *
        fockWeight (fun m ↦ (linkWeight w ρ ev m : ℂ) * ((if i = e.symm t₀ then -1 else 1) *
          slabModePhase s (temporalPhase τ e' r (e i) x) m)) *
          (slabFermionMatrix (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M
              (bgs * linkField (configurationSlice τ e' r 1 (e i) x)))) * Yl i) *
            fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)) *
            (if i = Fin.last (k + 1) then fockParity else 1))).prod := by
  set u := slabBackground bgs t₀ * linkField x
  have hτ (i : Fin (k + 2)) : e ((finRotate (k + 2)).symm i) = e i + τ := by
    have := he ((finRotate (k + 2)).symm i)
    rwa [Equiv.apply_symm_apply, eq_comm] at this
  have hB (t : T) : lowerBlock τ e' γ w ρ M u t =
      spatialBlock τ e' γ w ρ M (bgs * linkField (configurationSlice τ e' r 1 t x)) := by
    rw [lowerBlock_eq_spatialBlock]
    congr 1
    funext b
    obtain ⟨⟨y, j⟩, rfl⟩ := linkEquiv.surjective b
    simp only [u, Pi.mul_apply, spatialCell_linkEquiv, slabBackground_linkEquiv_succ,
      ← linkField_spatialCell]
  have hφ (i : Fin (k + 2)) (m : SlabIndex s n Y ×ₗ Fin 2) :
      linkPhase u (e i) m = (if i = e.symm t₀ then -1 else 1) *
        slabModePhase s (temporalPhase τ e' r (e i) x) m := by
    have hi : (e i = t₀) ↔ (i = e.symm t₀) := e.eq_symm_apply.symm
    simp only [linkPhase, u, slabModePhase, Pi.mul_apply, slabBackground_linkEquiv_zero,
      linkField_linkEquiv_zero, hi]
    split_ifs <;> simp
  rw [berezin_exp_chamberDirac_mul_eq_trace τ e' e w ρ M u he hγ hγγ hγ0 hev Yu Yl hYu hYl]
  refine congrArg trace (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_)))
  simp only [hτ, hB, hφ]

/-! ### The slab integrands of the chamber functional -/

variable (s) in
/-- **The slab integrand of the chamber functional** for slabs of one step (`SlabData e' r 0`:
the lower and upper slices, the temporal phases and the electric field of the step): the Maxwell
weight of the lower slice and of the electric field, times the slab fermion matrices of the upper
and lower half-slabs with their insertions `Yu D`, `Yl D`, the link-plane crossings (weights
`linkWeight`, the phases of the time links, the seam sign `σ`) and the site-plane crossings
(weights `siteWeight`), and a closing factor `P`. -/
noncomputable def chamberSlabIntegrand (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (σ : ℂ)
    (P : Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ)
    (Yu Yl : SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (D : SlabData e' r 0) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  ((Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 2) *
      Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2) : ℝ) : ℂ) •
    (slabFermionMatrix (IsNilpotent.exp (gaussianForm
        (spatialBlock τ e' γ w ρ M (bgs * linkField (D.1 1)))ᴴ) * Yu D) *
      fockWeight (fun m ↦ (linkWeight w ρ ev m : ℂ) * (σ * slabModePhase s (D.2.1 0) m)) *
        (slabFermionMatrix (IsNilpotent.exp (gaussianForm
            (spatialBlock τ e' γ w ρ M (bgs * linkField (D.1 0)))) * Yl D) *
          fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)) * P))

/-- The times of `k + 2` slabs of one step, `(i, 0) ↦ e i`. -/
def oneStepTimes {k : ℕ} (e : Fin (k + 2) ≃ T) : Fin (k + 2) × Fin 1 ≃ T :=
  (Equiv.prodUnique (Fin (k + 2)) (Fin 1)).trans e

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y]
  in
@[simp]
theorem oneStepTimes_apply {k : ℕ} (e : Fin (k + 2) ≃ T) (i : Fin (k + 2)) (l : Fin 1) :
    oneStepTimes e (i, l) = e i :=
  rfl

omit [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y] in
theorem restrictSlab_oneStepTimes {k : ℕ} (e : Fin (k + 2) ≃ T) (i : Fin (k + 2))
    (x : Configuration (timeSteps τ e') r 1) :
    restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r x) =
      (![configurationSlice τ e' r 1 (e i) x, configurationSlice τ e' r 1 (e i + τ) x],
        fun _ ↦ temporalPhase τ e' r (e i) x,
        fun _ ↦ temporalSlice (e i) (fieldStrength (timeSteps τ e') r 1 x)) := by
  refine Prod.ext (funext fun m ↦ ?_) (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
  · fin_cases m
    · rfl
    · simp only [restrictSlab, sliceData, slabTime]
      exact congrArg (fun t ↦ configurationSlice τ e' r 1 t x)
        (Fin.snoc_last (α := fun _ ↦ T) (n := 1) _ _)
  · rfl
  · rfl

/-- **The chamber integrand with slab insertions as a trace of slab integrands**: the Maxwell
weight times the chamber Berezin integral with the insertions `Yu i`, `Yl i` of the slab data is
the trace of the slab integrands `chamberSlabIntegrand` at the data of the slabs. -/
theorem exp_mul_berezin_exp_chamberDirac_mul_eq_trace {k : ℕ} (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (Yu Yl : Fin (k + 2) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i D,
      Yu i D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i D,
      Yl i D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (x : Configuration (timeSteps τ e') r 1) :
    (Real.exp (-(∑ q, fieldStrength (timeSteps τ e') r 1 x q ^ 2) / 2) : ℂ) *
      berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w ρ M
        (slabBackground bgs t₀ * linkField x))) *
        (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j) (pairBlocks
          (fun i ↦ Yu i (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r x)))
          (fun i ↦ Yl i (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r x))) j)).prod) =
      trace (List.ofFn fun i ↦ chamberSlabIntegrand τ e' s γ w ρ M ev bgs
        (if i = e.symm t₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
        (Yu i) (Yl i) (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r x))).prod := by
  rw [berezin_exp_chamberDirac_slabBackground_mul_eq_trace τ e' e he hγ hγγ hγ0 hev w ρ M bgs t₀ x
    _ _ (fun i ↦ hYu i _) fun i ↦ hYl i _]
  simp only [chamberSlabIntegrand, restrictSlab_oneStepTimes, List.prod_ofFn_smul, trace_smul,
    smul_eq_mul]
  congr 1
  have h := exp_neg_sum_sq_fieldStrength_add_eq_prod (τ := τ) (e' := e') (r := r) 0 x
  simp only [Pi.zero_apply, add_zero, spatialSlice, temporalSlice] at h
  rw [h, ← Fintype.prod_equiv e _ _ (fun _ ↦ rfl), ← Fintype.prod_equiv e _ _ (fun _ ↦ rfl),
    ← Finset.prod_mul_distrib]
  push_cast
  rfl

open scoped InnerProductSpace in
/-- **[LP] `eq:slab-trace` with Grassmann insertions** (coordinate case): the photon integral of the
chamber Berezin integral with the half-slab insertions `Yu i`, `Yl i` of the slab data is the
trace of the product of the slab operators of the slab integrands `chamberSlabIntegrand`, in
every countable Hilbert basis of the mirror space, when their entries are measurable and their
absolute slab kernels square integrable (`integral_trace_eq_tsum_inner_slabOp`). -/
theorem integral_berezin_exp_chamberDirac_mul_eq_tsum_inner_slabOp (hr : 0 < r) {k : ℕ}
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (Yu Yl : Fin (k + 2) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i D,
      Yu i D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i D,
      Yl i D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    (hG : ∀ i I I', Measurable fun D ↦ chamberSlabIntegrand τ e' s γ w ρ M ev bgs
      (if i = e.symm t₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
      (Yu i) (Yl i) D I I')
    (h2 : ∀ i, ∫⁻ p, slabAbsKernel (chamberSlabIntegrand τ e' s γ w ρ M ev bgs
      (if i = e.symm t₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
      (Yu i) (Yl i)) p ^ 2 ∂((sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))).prod
        (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2)))) ≠ ⊤)
    {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (MeasureTheory.Lp ℂ 2
      (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))))) :
    ∫ x : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ q, fieldStrength (timeSteps τ e') r 1 x q ^ 2) / 2) : ℂ) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w
          ρ M (slabBackground bgs t₀ * linkField x))) *
          (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j) (pairBlocks
            (fun i ↦ Yu i (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r x)))
            (fun i ↦ Yl i (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r x)))
              j)).prod) =
      ∑' j, ⟪b j, (List.ofFn fun i ↦ slabOp (chamberSlabIntegrand τ e' s γ w ρ M ev bgs
        (if i = e.symm t₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
        (Yu i) (Yl i))).prod (b j)⟫_ℂ := by
  have he₂ : ∀ j, oneStepTimes e (finRotate (k + 2) j, Fin.last 0) + τ =
      oneStepTimes e (j, 0) := fun j ↦ he j
  simp only [exp_mul_berezin_exp_chamberDirac_mul_eq_trace τ e' e he hγ hγγ hγ0 hev w ρ M bgs t₀
    Yu Yl hYu hYl]
  exact integral_trace_eq_tsum_inner_slabOp (τ := τ) (L := 0) hr (fun _ l ↦ l.elim0) he₂ hG h2 b

omit [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y] in
theorem linkField_configurationCongr {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι]
    {e₁ e₂ : ι → X} (h : e₁ = e₂) (c : Configuration e₁ r 1) :
    linkField (configurationCongr r 1 h c) = linkField c := by
  subst h
  rfl

open scoped InnerProductSpace in
/-- **[LP] `eq:slab-trace` with Grassmann insertions on the chamber functional** (coordinate
case): `Z_𝕋[∏ⱼ Yⱼ] = Tr (𝔖[G₀] ⋯ 𝔖[G_{k+1}])` for the chamber functional on `T × Y` with the slab
background, the insertions `Yu i`, `Yl i` of the slab data in the half-slabs, and the slab
integrands `chamberSlabIntegrand` with measurable entries and square-integrable absolute
kernels. -/
theorem chamberFunctional_halfSlab_eq_tsum_inner_slabOp (hr : 0 < r) {k : ℕ}
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (Yu Yl : Fin (k + 2) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i D,
      Yu i D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i D,
      Yl i D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    (hG : ∀ i I I', Measurable fun D ↦ chamberSlabIntegrand τ e' s γ w ρ M ev bgs
      (if i = e.symm t₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
      (Yu i) (Yl i) D I I')
    (h2 : ∀ i, ∫⁻ p, slabAbsKernel (chamberSlabIntegrand τ e' s γ w ρ M ev bgs
      (if i = e.symm t₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
      (Yu i) (Yl i)) p ^ 2 ∂((sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))).prod
        (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2)))) ≠ ⊤)
    {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (MeasureTheory.Lp ℂ 2
      (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))))) :
    chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun c ↦
      (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j) (pairBlocks
        (fun i ↦ Yu i (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c))))
        (fun i ↦ Yl i (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c)))) j)).prod) =
      ∑' j, ⟪b j, (List.ofFn fun i ↦ slabOp (chamberSlabIntegrand τ e' s γ w ρ M ev bgs
        (if i = e.symm t₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
        (Yu i) (Yl i))).prod (b j)⟫_ℂ := by
  rw [chamberFunctional_eq_integral, ← integral_berezin_exp_chamberDirac_mul_eq_tsum_inner_slabOp
    τ e' hr e he hγ hγγ hγ0 hev w ρ M bgs t₀ Yu Yl hYu hYl hG h2 b,
    ← integral_configurationCongr (fun_timeHom_single τ e')]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun c ↦ ?_)
  dsimp only
  rw [fieldStrength_configurationCongr, linkField_configurationCongr]

end AbelianGauge
