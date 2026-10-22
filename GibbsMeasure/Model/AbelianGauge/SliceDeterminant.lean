/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.SlabDirac
public import GibbsMeasure.Model.AbelianGauge.SliceTrace
public import GibbsMeasure.Model.AbelianGauge.ChamberLaw

/-!
# The slice determinant of the chamber fermions

On the photon lattice `T × Y` with time step `τ`, the chamber determinant in the link field of a
configuration `c`, times a background which is a time-independent spatial field `bgs` on the
spatial links and the antiperiodic seam `-1` on the time links of one time `t₀`
(`slabBackground`), is a **slice-transfer weight** ([LP] `eq:slab-slice-determinant`,
`det_chamberDirac_eq_sliceTransferWeight`):

`det 𝒟 = tr ∏ᵢ (𝔑̂(s_{tᵢ + τ})⋆ u(θ_{tᵢ}) 𝔑̂(s_{tᵢ}))`,

`s_t` the spatial slices of `c`, `θ_t` its temporal phases, `𝔑̂(s)` the weighted half-slab matrix
of the lower half-slab in the spatial link field `bgs · s` (`slabMatrix`), and `u(θ)` the
diagonal phase characters of the charges of the link-plane crossing modes (`slabCharge`). The
seam cancels the closing parity of the Grassmann cycle.

With the slice trace of `AbelianGauge.SliceTrace` this gives [LP] `eq:slab-external-trace` for the
chamber fermions (`integral_exp_mul_det_chamberDirac_eq_trace'`), and its form with an electric
Bloch twist `tw` and real slice factors `u` (`integral_exp_mul_det_chamberDirac_mul_eq_trace`,
`∫ e^{-‖F + β‖²/2} e^{i ∑ₜ ⟨tw, F^el_t⟩} ∏ₜ u(s_t)² det 𝒟` as the trace with the matrices
`u · slabMatrix`), the input of the zero-flux Bloch trace ([TP] `eq:interacting-zero-flux-Bloch`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1 `eq:slab-slice-determinant`, `eq:slab-half-matrix-bound`,
  `eq:slab-external-trace`.
* [TP] *Terminal measure and pressure* (paper host, `TPM1`), §2:
  `eq:interacting-zero-flux-Bloch`.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm

namespace AbelianGauge

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s] [DecidableEq s]

/-- **The slab background**: the spatial field `bgs` on the spatial links of every slice, and the
seam `-1` on the time links of the time `t₀`. -/
noncomputable def slabBackground (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (b : CubicalCell (T × Y) (Fin (n + 1)) 1) : Circle :=
  Fin.cases (if (linkEquiv.symm b).1.1 = t₀ then -1 else 1)
    (fun j ↦ bgs (linkEquiv ((linkEquiv.symm b).1.2, j))) (linkEquiv.symm b).2

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq Y] [Fintype Y] in
@[simp]
theorem slabBackground_linkEquiv_succ (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (x : T × Y) (j : Fin n) :
    slabBackground bgs t₀ (linkEquiv (x, j.succ)) = bgs (linkEquiv (x.2, j)) := by
  rw [slabBackground, Equiv.symm_apply_apply]
  rfl

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq Y] [Fintype Y] in
@[simp]
theorem slabBackground_linkEquiv_zero (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (x : T × Y) :
    slabBackground bgs t₀ (linkEquiv (x, 0)) = if x.1 = t₀ then -1 else 1 := by
  rw [slabBackground, Equiv.symm_apply_apply]
  rfl

variable (s) in
/-- **The charge of a set of link-plane crossing modes** on the vertices of `Y`: `-1` for a mode
`ψ` (`ε = 0`) and `+1` for a mode `ψ̄` (`ε = 1`) over the vertex. -/
noncomputable def slabCharge (I : Finset (SlabIndex s n Y ×ₗ Fin 2))
    (v : CubicalCell Y (Fin n) 0) : ℤ :=
  ∑ m ∈ I, if vertexEquiv (slabLabel (ofLex m).1).1.1 = v then
    (if (ofLex m).2 = 0 then -1 else 1) else 0

/-- **The weighted half-slab matrix of a spatial slice** `𝔑̂(s)` ([LP] §5.1, `\widehat N(A)`): of
the block of the lower half-slab in the spatial link field `bgs · s`, with the link-plane weights
above and the site-plane weights below. -/
noncomputable def slabMatrix (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (v : Configuration e' r 1) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  ExteriorAlgebra.weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
    (spatialBlock τ e' γ w ρ M (bgs * linkField v))

omit [DecidableEq T] [DecidableEq Y] [Fintype Y] [Fintype s] [DecidableEq s] in
/-- The spatial links of a slice carry the link field of the slice configuration. -/
theorem linkField_spatialCell (c : Configuration (timeSteps τ e') r 1) (t : T)
    (b : CubicalCell Y (Fin n) 1) :
    linkField c (spatialCell t b) = linkField (configurationSlice τ e' r 1 t c) b := by
  simp only [linkField, phase_configurationSlice]
  rfl

omit [DecidableEq T] [DecidableEq Y] [Fintype Y] [Fintype s] [DecidableEq s] in
/-- The time links carry the temporal phases. -/
theorem linkField_linkEquiv_zero (c : Configuration (timeSteps τ e') r 1) (t : T) (y : Y) :
    linkField c (linkEquiv ((t, y), 0)) =
      AddCircle.toCircle (temporalPhase τ e' r t c (vertexEquiv y)) := by
  rw [← temporalCell_vertexEquiv]
  rfl

/-- **The slice determinant** ([LP] `eq:slab-slice-determinant`): for `γ₀ = diag(ev)`,
`ev = ±1`, a Hermitian Clifford family `γ`, nonnegative crossing weights `w₀, w_{n+1}`,
`|ρ| ≤ 1`, and times `e i` decreasing by `τ`, the chamber determinant in the link field of a
configuration `c` with the slab background is the slice-transfer weight of the spatial slices and
temporal phases of `c`, with the weighted half-slab matrices `slabMatrix` and the crossing
charges `slabCharge`. -/
theorem det_chamberDirac_eq_sliceTransferWeight [Fintype T] {k : ℕ} (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (c : Configuration (timeSteps τ e') r 1) :
    det (chamberDirac (timeHom τ e') γ w ρ M (slabBackground bgs t₀ * linkField c)) =
      sliceTransferWeight τ e' r e (slabCharge s) (slabMatrix τ e' γ w ρ M ev bgs)
        (fun t ↦ configurationSlice τ e' r 1 t c) (fun t ↦ temporalPhase τ e' r t c) := by
  set u := slabBackground bgs t₀ * linkField c
  set φ : Fin (k + 2) → SlabIndex s n Y ×ₗ Fin 2 → ℂ := fun i m ↦
    ((AddCircle.toCircle (temporalPhase τ e' r (e i) c
      (vertexEquiv (slabLabel (ofLex m).1).1.1)) ^ (if (ofLex m).2 = 0 then (-1 : ℤ) else 1) :
        Circle) : ℂ)
  have hφ (i : Fin (k + 2)) (m : SlabIndex s n Y ×ₗ Fin 2) :
      linkPhase u (e i) m = (if i = e.symm t₀ then -1 else 1) * φ i m := by
    have hi : (e i = t₀) ↔ (i = e.symm t₀) := e.eq_symm_apply.symm
    simp only [linkPhase, u, φ, Pi.mul_apply, slabBackground_linkEquiv_zero,
      linkField_linkEquiv_zero, hi]
    split_ifs <;> simp
  have hτ (i : Fin (k + 2)) : e ((finRotate (k + 2)).symm i) = e i + τ := by
    have := he ((finRotate (k + 2)).symm i)
    rwa [Equiv.apply_symm_apply, eq_comm] at this
  have hB (t : T) : lowerBlock τ e' γ w ρ M u t =
      spatialBlock τ e' γ w ρ M (bgs * linkField (configurationSlice τ e' r 1 t c)) := by
    rw [lowerBlock_eq_spatialBlock]
    congr 1
    funext b
    obtain ⟨⟨y, j⟩, rfl⟩ := linkEquiv.surjective b
    simp only [u, Pi.mul_apply, spatialCell_linkEquiv, slabBackground_linkEquiv_succ,
      ← linkField_spatialCell]
  have hzs (a : Circle) (I : Finset (SlabIndex s n Y ×ₗ Fin 2))
      (f : SlabIndex s n Y ×ₗ Fin 2 → ℤ) :
      a ^ (∑ m ∈ I, f m) = ∏ m ∈ I, a ^ f m := by
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | insert x I hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, _root_.zpow_add, ih]
  have hcp (I : Finset (SlabIndex s n Y ×ₗ Fin 2)) (x : SlabIndex s n Y ×ₗ Fin 2 → Circle) :
      ((∏ m ∈ I, x m : Circle) : ℂ) = ∏ m ∈ I, (x m : ℂ) :=
    map_prod Circle.coeHom x I
  have hW (i : Fin (k + 2)) : ExteriorAlgebra.fockWeight (φ i) =
      diagonal fun I ↦ phaseCharacter r (slabCharge s I) (temporalPhase τ e' r (e i) c) := by
    rw [ExteriorAlgebra.fockWeight]
    congr 1
    funext I
    rw [phaseCharacter]
    simp only [slabCharge, hzs, hcp]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_eq_single (vertexEquiv (slabLabel (ofLex m).1).1.1)
      (fun v _ hv ↦ by rw [ite_eq_right (Ne.symm hv), zpow_zero, Circle.coe_one]) (by simp)]
    simp only [ite_true, φ]
  rw [det_chamberDirac_eq_trace τ e' γ w ρ M u e he hγ hγγ hγ0 hev hw0 hwl hρ φ (e.symm t₀) hφ,
    sliceTransferWeight]
  refine congrArg trace (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_)))
  rw [hW, hB, hB, hτ]
  rfl

/-! ### Bounds and measurability of the half-slab matrices -/

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype Y] in
theorem continuous_extendSpatial :
    Continuous fun v : CubicalCell Y (Fin n) 1 → Circle ↦ (extendSpatial v : CubicalCell (T × Y)
      (Fin (n + 1)) 1 → Circle) := by
  refine continuous_pi fun b ↦ ?_
  unfold extendSpatial
  induction (linkEquiv.symm b).2 using Fin.cases with
  | zero => exact continuous_const
  | succ j => exact continuous_apply _

theorem continuous_slabMatrix_apply (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Continuous fun v : CubicalCell Y (Fin n) 1 → Circle ↦
      ExteriorAlgebra.weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
        (spatialBlock τ e' γ w ρ M v) I I' := by
  have hB : Continuous fun v : CubicalCell Y (Fin n) 1 → Circle ↦ spatialBlock τ e' γ w ρ M v :=
    ((continuous_chamberDirac (timeHom τ e') γ w ρ M).comp
      continuous_extendSpatial).matrix_submatrix _ _
  simp only [ExteriorAlgebra.weightedHalfSlabMatrix, ExteriorAlgebra.weightedSlabFermionMatrix,
    ExteriorAlgebra.fockWeight, mul_diagonal, diagonal_mul]
  exact (continuous_const.mul ((ExteriorAlgebra.continuous_halfSlabMatrix I I').comp hB)).mul
    continuous_const

theorem exists_norm_slabMatrix_le (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) :
    ∃ C, ∀ (v : Configuration e' r 1) I I', ‖slabMatrix τ e' γ w ρ M ev bgs v I I'‖ ≤ C := by
  set G : (CubicalCell Y (Fin n) 1 → Circle) →
      (Finset (SlabIndex s n Y ×ₗ Fin 2) × Finset (SlabIndex s n Y ×ₗ Fin 2) → ℂ) :=
    fun v p ↦ ExteriorAlgebra.weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
      (spatialBlock τ e' γ w ρ M v) p.1 p.2
  have hG : Continuous G :=
    continuous_pi fun p ↦ continuous_slabMatrix_apply τ e' γ w ρ M ev p.1 p.2
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact ⟨C, fun v I I' ↦ (norm_le_pi_norm (G (bgs * linkField v)) (I, I')).trans
    (hC _ (Set.mem_univ _))⟩

omit [DecidableEq T] [DecidableEq Y] [Fintype Y] [Fintype s] [DecidableEq s] in
/-- A continuous function of the link field is measurable on the configurations. -/
theorem measurable_comp_linkField {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {X ι : Type*} [AddCommGroup X] [Finite X] [LinearOrder ι]
    [Fintype ι] {e : ι → X}
    {G : (CubicalCell X ι 1 → Circle) → Z} (hG : Continuous G) :
    Measurable fun v : Configuration e r 1 ↦ G (linkField v) := by
  have := Fintype.ofFinite X
  refine measurable_from_quotient.2 ?_
  change Measurable fun q : (CubicalCell X ι 1 → ℝ) × cocycles ℤ e (1 + 1) ↦
    G (fun b ↦ Circle.exp (2 * Real.pi / r * q.1 b))
  exact (hG.comp (continuous_pi fun b ↦ Circle.exp.continuous.comp
    (continuous_const.mul (continuous_apply b)))).measurable.comp measurable_fst

theorem measurable_slabMatrix_apply (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Measurable fun v : Configuration e' r 1 ↦ slabMatrix τ e' γ w ρ M ev bgs v I I' := by
  have h : Continuous fun v : CubicalCell Y (Fin n) 1 → Circle ↦
      ExteriorAlgebra.weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
        (spatialBlock τ e' γ w ρ M (bgs * v)) I I' :=
    (continuous_slabMatrix_apply τ e' γ w ρ M ev I I').comp (continuous_const.mul continuous_id)
  have hm := measurable_comp_linkField (e := e') (r := r) h
  exact hm

/-! ### The external-field trace of the chamber fermions -/

open scoped InnerProductSpace in
/-- **[LP] `eq:slab-external-trace` for the chamber fermions, with an electric Bloch twist and
real slice factors**: on the photon lattice `T × Y`, for `γ₀ = diag(ev)`, `ev = ±1`, a Hermitian
Clifford family, nonnegative crossing weights `w₀, w_{n+1}`, `|ρ| ≤ 1`, the slab background, times
`e i` decreasing by `τ`, a real twist `tw` of the electric kernels and a bounded measurable real
function `u` of the slices,

`∫ e^{-‖F + β‖²/2} e^{i ∑ₜ ⟨tw, F^el_t⟩} ∏ₜ u(s_t)² det 𝒟 =
  ((2π)^{|Y¹|/2} r^{|Y⁰|})^N e^{-i ∑ₜ ⟨tw, β^el_t⟩} tr (∏ᵢ U_{e i} X_{e i} X_{e i}⋆)`,

`X_t` the slice operator (`sliceX`, the half kernels of the twist `tw`) of the magnetic slice of
`β` at `t` with the weighted half-slab matrices `u · slabMatrix`, and `U_t` the translation by the
electric slice of `β` at `t` ([TP] `eq:interacting-zero-flux-Bloch` for the twist
`tw = 2π ξ 1_S / r` and `u` the indicator of the zero flux of the slices). -/
theorem integral_exp_mul_det_chamberDirac_mul_eq_trace [Fintype T] (hr : 0 < r) {k : ℕ}
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (tw : CubicalCell Y (Fin n) 1 → ℝ) {u : Configuration e' r 1 → ℝ} (hu : Measurable u)
    {U : ℝ} (huU : ∀ v, |u v| ≤ U)
    {Nu : Configuration e' r 1 → Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2))
      (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ}
    (hNu : ∀ v, Nu v = (u v : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] {κ : Type*}
    (c : HilbertBasis κ ℂ (MeasureTheory.Lp ℂ 2
      (sliceMeasure e' r (0 + 1) (Finset (SlabIndex s n Y ×ₗ Fin 2))))) :
    ∫ x : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, (fieldStrength (timeSteps τ e') r 1 x σ + β σ) ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ t, ∑ b, tw b * temporalSlice t (fieldStrength (timeSteps τ e') r 1 x) b :
          ℝ) * Complex.I) *
        (((∏ t, u (configurationSlice τ e' r 1 t x) ^ 2 : ℝ) : ℂ) *
          det (chamberDirac (timeHom τ e') γ w ρ M (slabBackground bgs t₀ * linkField x))) =
      (((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) *
          r ^ Fintype.card (CubicalCell Y (Fin n) 0)) ^ (k + 2) : ℝ) : ℂ) *
        Complex.exp (-(∑ t, ∑ b, tw b * temporalSlice t β b : ℝ) * Complex.I) *
        ∑' j, ⟪c j, (List.ofFn fun i ↦
          (sliceTranslation (Finset (SlabIndex s n Y ×ₗ Fin 2)) hr
            (realShift e' r (0 + 1) (temporalSlice (e i) β)) :
            MeasureTheory.Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex s n Y ×ₗ Fin 2)))
              →L[ℂ] MeasureTheory.Lp ℂ 2
                (sliceMeasure e' r (0 + 1) (Finset (SlabIndex s n Y ×ₗ Fin 2)))) *
          (sliceX e' r 0 (slabCharge s) tw (spatialSlice (e i) β) Nu ∘L
            ContinuousLinearMap.adjoint
              (sliceX e' r 0 (slabCharge s) tw (spatialSlice (e i) β) Nu))).prod (c j)⟫_ℂ := by
  have hC := exists_norm_slabMatrix_le τ e' γ w ρ M ev bgs (r := r)
  have hm := measurable_slabMatrix_apply τ e' γ w ρ M ev bgs (r := r)
  obtain ⟨C, hC⟩ := hC
  have hNm : ∀ i j, Measurable fun v : Configuration e' r 1 ↦ Nu v i j := fun i j ↦ by
    simp only [hNu, Matrix.smul_apply, smul_eq_mul]
    exact (Complex.measurable_ofReal.comp hu).mul (hm i j)
  have hNC : ∀ v i j, ‖Nu v i j‖ ≤ U * C := fun v i j ↦ by
    rw [hNu, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (huU v) (hC v i j) (norm_nonneg _) ((abs_nonneg _).trans (huU v))
  have h := integral_exp_mul_sliceTransferWeight_eq_trace (τ := τ) (e' := e') (r := r)
    (I := Finset (SlabIndex s n Y ×ₗ Fin 2)) (J := Finset (SlabIndex s n Y ×ₗ Fin 2)) hr e he
    (slabCharge s) tw hNm hNC β c
  refine Eq.trans ?_ h
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hNe : Nu = fun v ↦ (u v : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v := funext hNu
  rw [hNe, sliceTransferWeight_smul, det_chamberDirac_eq_sliceTransferWeight τ e' e he hγ hγγ hγ0
    hev hw0 hwl hρ M bgs t₀, mul_assoc]

open scoped InnerProductSpace in
/-- `integral_exp_mul_det_chamberDirac_mul_eq_trace` for `N ≥ 2` times. -/
theorem integral_exp_mul_det_chamberDirac_mul_eq_trace' [Fintype T] (hr : 0 < r) {N : ℕ}
    (hN : 2 ≤ N) (e : Fin N ≃ T) (he : ∀ i, e (finRotate N i) + τ = e i)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (tw : CubicalCell Y (Fin n) 1 → ℝ) {u : Configuration e' r 1 → ℝ} (hu : Measurable u)
    {U : ℝ} (huU : ∀ v, |u v| ≤ U)
    {Nu : Configuration e' r 1 → Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2))
      (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ}
    (hNu : ∀ v, Nu v = (u v : ℂ) • slabMatrix τ e' γ w ρ M ev bgs v)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] {κ : Type*}
    (c : HilbertBasis κ ℂ (MeasureTheory.Lp ℂ 2
      (sliceMeasure e' r (0 + 1) (Finset (SlabIndex s n Y ×ₗ Fin 2))))) :
    ∫ x : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, (fieldStrength (timeSteps τ e') r 1 x σ + β σ) ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ t, ∑ b, tw b * temporalSlice t (fieldStrength (timeSteps τ e') r 1 x) b :
          ℝ) * Complex.I) *
        (((∏ t, u (configurationSlice τ e' r 1 t x) ^ 2 : ℝ) : ℂ) *
          det (chamberDirac (timeHom τ e') γ w ρ M (slabBackground bgs t₀ * linkField x))) =
      (((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) *
          r ^ Fintype.card (CubicalCell Y (Fin n) 0)) ^ N : ℝ) : ℂ) *
        Complex.exp (-(∑ t, ∑ b, tw b * temporalSlice t β b : ℝ) * Complex.I) *
        ∑' j, ⟪c j, (List.ofFn fun i ↦
          (sliceTranslation (Finset (SlabIndex s n Y ×ₗ Fin 2)) hr
            (realShift e' r (0 + 1) (temporalSlice (e i) β)) :
            MeasureTheory.Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex s n Y ×ₗ Fin 2)))
              →L[ℂ] MeasureTheory.Lp ℂ 2
                (sliceMeasure e' r (0 + 1) (Finset (SlabIndex s n Y ×ₗ Fin 2)))) *
          (sliceX e' r 0 (slabCharge s) tw (spatialSlice (e i) β) Nu ∘L
            ContinuousLinearMap.adjoint
              (sliceX e' r 0 (slabCharge s) tw (spatialSlice (e i) β) Nu))).prod (c j)⟫_ℂ := by
  match N, hN, e, he with
  | k + 2, _, e, he =>
    exact integral_exp_mul_det_chamberDirac_mul_eq_trace τ e' hr e he hγ hγγ hγ0 hev hw0 hwl hρ M
      bgs t₀ tw hu huU hNu β c

open scoped InnerProductSpace in
/-- **[LP] `eq:slab-external-trace` for the chamber fermions**: on the photon lattice `T × Y`, for
`γ₀ = diag(ev)`, `ev = ±1`, a Hermitian Clifford family, nonnegative crossing weights
`w₀, w_{n+1}`, `|ρ| ≤ 1`, the slab background and times `e i` decreasing by `τ`,

`∫ e^{-‖F + β‖²/2} det 𝒟 = ((2π)^{|Y¹|/2} r^{|Y⁰|})^N tr (∏ᵢ U_{e i} X_{e i} X_{e i}⋆)`,

`X_t` the slice operator (`sliceX`, no twist) of the magnetic slice of `β` at `t` with the
weighted half-slab matrices `slabMatrix`, and `U_t` the translation by the electric slice of `β`
at `t`: `integral_exp_mul_det_chamberDirac_mul_eq_trace'` without twist and with `u = 1`. -/
theorem integral_exp_mul_det_chamberDirac_eq_trace' [Fintype T] (hr : 0 < r) {N : ℕ}
    (hN : 2 ≤ N) (e : Fin N ≃ T) (he : ∀ i, e (finRotate N i) + τ = e i)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] {κ : Type*}
    (c : HilbertBasis κ ℂ (MeasureTheory.Lp ℂ 2
      (sliceMeasure e' r (0 + 1) (Finset (SlabIndex s n Y ×ₗ Fin 2))))) :
    ∫ x : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, (fieldStrength (timeSteps τ e') r 1 x σ + β σ) ^ 2) / 2) : ℂ) *
        det (chamberDirac (timeHom τ e') γ w ρ M (slabBackground bgs t₀ * linkField x)) =
      (((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) *
          r ^ Fintype.card (CubicalCell Y (Fin n) 0)) ^ N : ℝ) : ℂ) *
        ∑' j, ⟪c j, (List.ofFn fun i ↦
          (sliceTranslation (Finset (SlabIndex s n Y ×ₗ Fin 2)) hr
            (realShift e' r (0 + 1) (temporalSlice (e i) β)) :
            MeasureTheory.Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex s n Y ×ₗ Fin 2)))
              →L[ℂ] MeasureTheory.Lp ℂ 2
                (sliceMeasure e' r (0 + 1) (Finset (SlabIndex s n Y ×ₗ Fin 2)))) *
          (sliceX e' r 0 (slabCharge s) 0 (spatialSlice (e i) β)
              (slabMatrix τ e' γ w ρ M ev bgs) ∘L
            ContinuousLinearMap.adjoint (sliceX e' r 0 (slabCharge s) 0 (spatialSlice (e i) β)
              (slabMatrix τ e' γ w ρ M ev bgs)))).prod (c j)⟫_ℂ := by
  have h := integral_exp_mul_det_chamberDirac_mul_eq_trace' τ e' hr hN e he hγ hγγ hγ0 hev hw0 hwl
    hρ M bgs t₀ 0 (u := fun _ ↦ 1) measurable_const (U := 1) (fun _ ↦ by simp)
    (Nu := slabMatrix τ e' γ w ρ M ev bgs) (fun v ↦ by rw [Complex.ofReal_one, one_smul]) β c
  have hE : ∀ a : ℂ, a * Complex.exp (-(∑ t, ∑ b, (0 : CubicalCell Y (Fin n) 1 → ℝ) b *
      temporalSlice t β b : ℝ) * Complex.I) = a := fun a ↦ by simp
  refine Eq.trans ?_ (h.trans ?_)
  · refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x ↦ ?_)
    simp
  · exact congrArg (fun z ↦ z * _) (hE _)

end AbelianGauge
