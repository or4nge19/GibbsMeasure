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
public import GibbsMeasure.Model.AbelianGauge.SlabKernelBound
public import Mathlib.MeasureTheory.Group.Circle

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
and square-integrable absolute kernels. For fixed insertions both hypotheses hold
(`measurable_chamberSlabIntegrand_const`, `enorm_chamberSlabIntegrand_const_le` with the bound of
the matrix part on the compact tori of link fields and phases, and
`lintegral_slabAbsKernel_sq_ne_top`), and the slab trace is unconditional
(`chamberFunctional_halfSlab_const_eq_tsum_inner_slabOp`).

The phases of the link-plane modes are read in two forms: `linkPhase` of a link field and
`slabModePhase` of a phase field (at path variables). They agree on configurations
(`linkPhase_linkField`); the slab background contributes the seam sign
(`linkPhase_slabBackground_mul`).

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

omit [AddCommGroup Y] [DecidableEq Y] [DecidableEq s] in
theorem norm_slabModePhase (θ : CubicalCell Y (Fin n) 0 → AddCircle r)
    (m : SlabIndex s n Y ×ₗ Fin 2) : ‖slabModePhase s θ m‖ = 1 :=
  Circle.norm_coe _

omit [AddCommGroup Y] [DecidableEq Y] [DecidableEq s] in
theorem continuous_slabModePhase (m : SlabIndex s n Y ×ₗ Fin 2) :
    Continuous fun θ : CubicalCell Y (Fin n) 0 → AddCircle r ↦ slabModePhase s θ m := by
  unfold slabModePhase
  exact continuous_subtype_val.comp ((continuous_zpow (G := Circle) _).comp
    (AddCircle.continuous_toCircle.comp (continuous_apply _)))

omit [AddCommGroup Y] [DecidableEq Y] [DecidableEq s] in
theorem measurable_slabModePhase (m : SlabIndex s n Y ×ₗ Fin 2) :
    Measurable fun θ : CubicalCell Y (Fin n) 0 → AddCircle r ↦ slabModePhase s θ m :=
  (continuous_slabModePhase m).measurable

omit [AddCommGroup Y] [DecidableEq Y] [DecidableEq s] in
/-- **The mode phases are characters of the temporal phases**: `u_m(θ + θ') = u_m(θ) u_m(θ')`. -/
theorem slabModePhase_add (θ θ' : CubicalCell Y (Fin n) 0 → AddCircle r) :
    slabModePhase s (θ + θ') = slabModePhase s θ * slabModePhase s θ' := by
  funext m
  simp only [slabModePhase, Pi.add_apply, Pi.mul_apply, AddCircle.toCircle_add, mul_zpow,
    Circle.coe_mul]

omit [AddCommGroup Y] [DecidableEq s] in
variable (s) in
/-- **The phases of a set of link-plane crossing modes are the phase character of its charge**:
`∏_{m ∈ J} u_m(θ) = ∏_v toCircle(θ_v)^{ζ_J(v)}`, `ζ_J = slabCharge J`. -/
theorem prod_slabModePhase_eq_phaseCharacter (θ : CubicalCell Y (Fin n) 0 → AddCircle r)
    (J : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    ∏ m ∈ J, slabModePhase s θ m = phaseCharacter r (slabCharge s J) θ := by
  classical
  have hzs (a : Circle) (f : SlabIndex s n Y ×ₗ Fin 2 → ℤ) :
      a ^ (∑ m ∈ J, f m) = ∏ m ∈ J, a ^ f m := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert x I hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, _root_.zpow_add, ih]
  have hcp (x : SlabIndex s n Y ×ₗ Fin 2 → Circle) :
      ((∏ m ∈ J, x m : Circle) : ℂ) = ∏ m ∈ J, (x m : ℂ) :=
    map_prod Circle.coeHom x J
  rw [phaseCharacter]
  simp only [slabCharge, hzs, hcp]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_eq_single (vertexEquiv (slabLabel (ofLex m).1).1.1)
    (fun v _ hv ↦ by rw [ite_eq_right (Ne.symm hv), zpow_zero, Circle.coe_one]) (by simp)]
  simp only [ite_true, slabModePhase]

omit [DecidableEq T] [DecidableEq Y] [Fintype T] [DecidableEq s]
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The phases of the link-plane modes in the link field of a configuration** are the mode
phases at its temporal phases: the link-field form `linkPhase` and the phase-field form
`slabModePhase` (at path variables) agree on configurations. -/
theorem linkPhase_linkField (x : Configuration (timeSteps τ e') r 1) (t : T)
    (m : SlabIndex s n Y ×ₗ Fin 2) :
    linkPhase (linkField x) t m = slabModePhase s (temporalPhase τ e' r t x) m := by
  simp only [linkPhase, slabModePhase, linkField_linkEquiv_zero]
  split_ifs <;> simp

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq Y] [Fintype T] [DecidableEq s]
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The slab background multiplies the phases of the link-plane modes by the seam sign**:
`-1` at the seam time `t₀`, `1` at the other times. -/
theorem linkPhase_slabBackground_mul (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (u : CubicalCell (T × Y) (Fin (n + 1)) 1 → Circle) (t : T) (m : SlabIndex s n Y ×ₗ Fin 2) :
    linkPhase (slabBackground bgs t₀ * u) t m = (if t = t₀ then -1 else 1) * linkPhase u t m := by
  simp only [linkPhase, Pi.mul_apply, slabBackground_linkEquiv_zero]
  split_ifs <;> simp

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
    simp only [u, linkPhase_slabBackground_mul, linkPhase_linkField, ← e.eq_symm_apply]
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

/-! ### Fixed insertions: the hypotheses are discharged -/

section Fixed

/-- **The slab fermion matrix of a Gaussian times a fixed element is polynomial in the block**,
hence continuous. -/
theorem continuous_slabFermionMatrix_exp_mul {κ : Type*} [Fintype κ] [LinearOrder κ]
    (Yi : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (I I' : Finset (κ ×ₗ Fin 2)) :
    Continuous fun A : Matrix κ κ ℂ ↦
      slabFermionMatrix (IsNilpotent.exp (gaussianForm A) * Yi) I I' := by
  have h (A : Matrix κ κ ℂ) : slabFermionMatrix (IsNilpotent.exp (gaussianForm A) * Yi) I I' =
      berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm A) *
        (upMonomial I * Yi * CliffordAlgebra.reverse (loMonomial I'))) := by
    have hc := mem_center_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower A)
    have hcomm : Commute (IsNilpotent.exp (gaussianForm A))
        (upMonomial I : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :=
      IsNilpotent.commute_exp_left ((Subalgebra.mem_center_iff.1 hc _).symm)
    rw [slabFermionMatrix_apply, ← mul_assoc, ← hcomm.eq, mul_assoc, mul_assoc, mul_assoc]
  simp only [h]
  exact ExteriorAlgebra.continuous_berezin_exp_gaussianForm_mul _

variable (s) in
/-- **The matrix part of the slab integrand of the chamber functional with fixed insertions**,
as a function of the link fields of the upper and lower slices and the temporal phases. -/
noncomputable def chamberSlabMatrix (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (σ : ℂ)
    (P : Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (z : (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  slabFermionMatrix (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M z.1)ᴴ) * Yu) *
    fockWeight (fun m ↦ (linkWeight w ρ ev m : ℂ) * (σ * slabModePhase s z.2.2 m)) *
      (slabFermionMatrix (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M z.2.1)) *
          Yl) * fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)) * P)

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem continuous_chamberSlabMatrix (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (σ : ℂ)
    (P : Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) :
    Continuous (chamberSlabMatrix (r := r) τ e' s γ w ρ M ev σ P Yu Yl) := by
  have hB : Continuous fun v : CubicalCell Y (Fin n) 1 → Circle ↦ spatialBlock τ e' γ w ρ M v :=
    ((continuous_chamberDirac (timeHom τ e') γ w ρ M).comp
      continuous_extendSpatial).matrix_submatrix _ _
  have hphase : ∀ m, Continuous fun θ : CubicalCell Y (Fin n) 0 → AddCircle r ↦
      slabModePhase s θ m := fun m ↦ by
    unfold slabModePhase
    exact continuous_subtype_val.comp ((continuous_zpow (G := Circle) _).comp
      (AddCircle.continuous_toCircle.comp (continuous_apply _)))
  have h1 : Continuous fun z : (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      slabFermionMatrix (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M z.1)ᴴ) * Yu) :=
    continuous_pi fun I ↦ continuous_pi fun I' ↦ (continuous_slabFermionMatrix_exp_mul Yu I I').comp
      ((hB.comp continuous_fst).matrix_conjTranspose)
  have h2 : Continuous fun z : (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      slabFermionMatrix (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M z.2.1)) * Yl) :=
    continuous_pi fun I ↦ continuous_pi fun I' ↦ (continuous_slabFermionMatrix_exp_mul Yl I I').comp
      (hB.comp continuous_snd.fst)
  have h3 : Continuous fun z : (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      fockWeight (fun m ↦ (linkWeight w ρ ev m : ℂ) * (σ * slabModePhase s z.2.2 m)) :=
    (continuous_pi fun I ↦ continuous_finsetProd _ fun m _ ↦ continuous_const.mul
      (continuous_const.mul ((hphase m).comp continuous_snd.snd))).matrix_diagonal
  exact (h1.matrix_mul h3).matrix_mul ((h2.matrix_mul continuous_const).matrix_mul continuous_const)

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- The matrix part of the slab integrand with fixed insertions is bounded: the link fields and
the temporal phases range over compact tori. -/
theorem exists_norm_chamberSlabMatrix_le (hr : 0 < r) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (σ : ℂ)
    (P : Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) :
    ∃ K, ∀ z I I', ‖chamberSlabMatrix (r := r) τ e' s γ w ρ M ev σ P Yu Yl z I I'‖ ≤ K := by
  have : Fact (0 < r) := ⟨hr⟩
  set G := fun z : (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r) ↦ fun p :
        Finset (SlabIndex s n Y ×ₗ Fin 2) × Finset (SlabIndex s n Y ×ₗ Fin 2) ↦
      chamberSlabMatrix (r := r) τ e' s γ w ρ M ev σ P Yu Yl z p.1 p.2
  have hG : Continuous G := continuous_pi fun p ↦
    ((continuous_apply p.2).comp (continuous_apply p.1)).comp
      (continuous_chamberSlabMatrix τ e' γ w ρ M ev σ P Yu Yl)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact ⟨K, fun z I I' ↦ (norm_le_pi_norm (G z) (I, I')).trans (hK _ (Set.mem_univ _))⟩

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y]
  [Fintype s] [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- Entries of a product of measurable matrix-valued functions are measurable. -/
theorem measurable_matrix_mul_apply {α ι₁ ι₂ ι₃ : Type*} [MeasurableSpace α] [Fintype ι₂]
    {A : α → Matrix ι₁ ι₂ ℂ} {B : α → Matrix ι₂ ι₃ ℂ} (hA : ∀ i j, Measurable fun a ↦ A a i j)
    (hB : ∀ i j, Measurable fun a ↦ B a i j) (i : ι₁) (k : ι₃) :
    Measurable fun a ↦ (A a * B a) i k := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun j _ ↦ (hA i j).mul (hB j k)

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem chamberSlabIntegrand_const_apply (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (σ : ℂ)
    (P : Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) (D : SlabData e' r 0)
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    chamberSlabIntegrand τ e' s γ w ρ M ev bgs σ P (fun _ ↦ Yu) (fun _ ↦ Yl) D I I' =
      ((Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 2) *
        Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2) : ℝ) : ℂ) *
      chamberSlabMatrix τ e' s γ w ρ M ev σ P Yu Yl
        (bgs * linkField (D.1 1), bgs * linkField (D.1 0), D.2.1 0) I I' :=
  rfl

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The slab integrand with fixed insertions has measurable entries.** -/
theorem measurable_chamberSlabIntegrand_const (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (σ : ℂ)
    (P : Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Measurable fun D : SlabData e' r 0 ↦ chamberSlabIntegrand τ e' s γ w ρ M ev bgs σ P
      (fun _ ↦ Yu) (fun _ ↦ Yl) D I I' := by
  have hF0 : Measurable fun D : SlabData e' r 0 ↦ fieldStrength e' r 1 (D.1 0) :=
    measurable_fieldStrength.comp ((measurable_pi_apply 0).comp measurable_fst)
  have hE0 : Measurable fun D : SlabData e' r 0 ↦ D.2.2 0 :=
    (measurable_pi_apply 0).comp measurable_snd.snd
  have h1 : Measurable fun D : SlabData e' r 0 ↦
      -(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 2 :=
    (Finset.measurable_sum (s := Finset.univ)
      (f := fun q (D : SlabData e' r 0) ↦ fieldStrength e' r 1 (D.1 0) q ^ 2)
      fun q _ ↦ ((measurable_pi_apply q).comp hF0).pow_const 2).neg.div_const 2
  have h2 : Measurable fun D : SlabData e' r 0 ↦ -(∑ b, D.2.2 0 b ^ 2) / 2 :=
    (Finset.measurable_sum (s := Finset.univ)
      (f := fun b (D : SlabData e' r 0) ↦ D.2.2 0 b ^ 2)
      fun b _ ↦ ((measurable_pi_apply b).comp hE0).pow_const 2).neg.div_const 2
  have hlink : ∀ m : Fin (0 + 2), Measurable fun D : SlabData e' r 0 ↦ bgs * linkField (D.1 m) :=
    fun m ↦ (measurable_comp_linkField (e := e') (r := r)
      (continuous_const.mul continuous_id)).comp ((measurable_pi_apply m).comp measurable_fst)
  have htriple : Measurable fun D : SlabData e' r 0 ↦
      (bgs * linkField (D.1 1), bgs * linkField (D.1 0), D.2.1 0) :=
    (hlink 1).prodMk ((hlink 0).prodMk ((measurable_pi_apply 0).comp measurable_snd.fst))
  have hΦ : Measurable fun z : (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      chamberSlabMatrix τ e' s γ w ρ M ev σ P Yu Yl z I I' :=
    (((continuous_apply I').comp (continuous_apply I)).comp
      (continuous_chamberSlabMatrix τ e' γ w ρ M ev σ P Yu Yl)).measurable
  simp only [chamberSlabIntegrand_const_apply]
  exact (Complex.measurable_ofReal.comp ((Real.measurable_exp.comp h1).mul
    (Real.measurable_exp.comp h2))).mul (hΦ.comp htriple)

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The slab integrand with fixed insertions is Gaussian dominated**:
`‖G(D)_{I I'}‖ ≤ K e^{-‖F(x)‖²/2} e^{-‖F^el‖²/2}`. -/
theorem enorm_chamberSlabIntegrand_const_le (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (σ : ℂ)
    (P : Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) {K : ℝ}
    (hK : ∀ z I I', ‖chamberSlabMatrix (r := r) τ e' s γ w ρ M ev σ P Yu Yl z I I'‖ ≤ K)
    (D : SlabData e' r 0) (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    ‖chamberSlabIntegrand τ e' s γ w ρ M ev bgs σ P (fun _ ↦ Yu) (fun _ ↦ Yl) D I I'‖ₑ ≤
      ENNReal.ofReal K *
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 2)) *
        ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2)) := by
  rw [chamberSlabIntegrand_const_apply, enorm_mul, enorm_complex_ofReal,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm, ← mul_assoc]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK _ _ _)

open scoped InnerProductSpace in
/-- **[LP] `eq:slab-trace` with fixed Grassmann insertions on the chamber functional**
(coordinate case, unconditional): for even insertions `Yu i`, `Yl i` of the half-slabs,
`Z_𝕋[∏ⱼ Yⱼ] = Tr (𝔖[G₀] ⋯ 𝔖[G_{k+1}])`, the slab operators Hilbert–Schmidt
(`lintegral_slabAbsKernel_sq_ne_top`). -/
theorem chamberFunctional_halfSlab_const_eq_tsum_inner_slabOp (hr : 0 < r) {k : ℕ}
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (Yu Yl : Fin (k + 2) → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i, Yu i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i, Yl i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (MeasureTheory.Lp ℂ 2
      (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))))) :
    chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun _ ↦
      (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j) (pairBlocks Yu Yl j)).prod) =
      ∑' j, ⟪b j, (List.ofFn fun i ↦ slabOp (chamberSlabIntegrand τ e' s γ w ρ M ev bgs
        (if i = e.symm t₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
        (fun _ ↦ Yu i) (fun _ ↦ Yl i))).prod (b j)⟫_ℂ := by
  have h2 : ∀ i, ∫⁻ p, slabAbsKernel (chamberSlabIntegrand τ e' s γ w ρ M ev bgs
      (if i = e.symm t₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
      (fun _ ↦ Yu i) (fun _ ↦ Yl i)) p ^ 2 ∂((sliceMeasure e' r 1
        (Finset (SlabIndex s n Y ×ₗ Fin 2))).prod
        (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2)))) ≠ ⊤ := fun i ↦ by
    obtain ⟨K, hK⟩ := exists_norm_chamberSlabMatrix_le τ e' (r := r) hr γ w ρ M ev
      (if i = e.symm t₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
      (Yu i) (Yl i)
    exact lintegral_slabAbsKernel_sq_ne_top hr ENNReal.ofReal_ne_top fun D I' I ↦
      (enorm_chamberSlabIntegrand_const_le τ e' γ w ρ M ev bgs _ _ _ _ hK D I' I).trans
        (mul_le_mul_left (mul_le_mul_right
          (ofReal_exp_neg_sum_sq_div_two_le (fieldStrength e' r 1 (D.1 0))) _) _)
  exact chamberFunctional_halfSlab_eq_tsum_inner_slabOp τ e' hr e he hγ hγγ hγ0 hev w ρ M bgs t₀
    (fun i _ ↦ Yu i) (fun i _ ↦ Yl i) (fun i _ ↦ hYu i) (fun i _ ↦ hYl i)
    (fun i ↦ measurable_chamberSlabIntegrand_const τ e' γ w ρ M ev bgs _ _ _ _) h2 b

end Fixed

end AbelianGauge
