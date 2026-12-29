/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceGaussianHilbertSchmidt
public import GibbsMeasure.Model.AbelianGauge.SliceCrossingBasis
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Ratio
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.SlabCycle
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Regroup

/-!
# The source variance transfer

The half-slab matrix in the crossing basis and normalized projected Gaussian construct the transfer
T = sqrt(K_beta,S) M_0 for every link set and electric character. It is Hilbert–Schmidt
on all configuration sectors. The mixed functional identity `integral_mixedTrace`
in `SliceMixedTrace` is a diagonal-frame ingredient, NOT the source statement:
it assumes diagonal `γ 0` and spectral matrix `V = 1`, while QED3.tex (31a47c5):742–746
fixes doubled Pauli matrices with time entry 1 at `(Sum.inl 0, Sum.inl 1)` and
:1190–1199 chooses crossing eigenvectors. `integral_mixedTrace_pauli` in
`SliceMixedTracePauli` transports to that frame on the enlarged half-slab occupation
space. The source crossing-mode `H^l` trace (:1682–1686,2314–2320,2349–2354) is proved by
`integral_mixedTrace_pauli_boundary` in `SliceMixedTraceBoundary`.
The original-Pauli variance identity on site-crossing `H^s` is
`integral_varianceTrace_pauli_boundary` in `SliceVarianceTracePauli`.
The final coordinate estimate and remaining P5 clauses are separate obligations.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

open scoped Classical in
/-- The constructed transfers T_j = sqrt(K_beta_j,S_j) M_0 are Hilbert–Schmidt, and their
alternating cycle satisfies Schatten Hölder for all bounded letters and every permutation.
Time and spin equality decisions are arbitrary, as in the underlying slab matrix.
For at least two times, their site-plane trace also equals the link-plane trace,
without a Hilbert–Schmidt premise on the bare magnetic multiplier.
The half-slab amplitude is the round-28 crossing basis. This is the analytic input at
QED3.tex (31a47c5):3188–3196. The original-Pauli variance identity on site-crossing
`H^s` is `integral_varianceTrace_pauli_boundary` in `SliceVarianceTracePauli`;
the final coordinate estimate and remaining P5 clauses are separate obligations.
The mixed identity `integral_mixedTrace` in `SliceMixedTrace` is a diagonal-frame
ingredient, NOT the source statement: its diagonal `γ 0` and spectral matrix `V = 1`
require transport from the doubled Pauli matrices (:742–746) and crossing
eigenvectors (:1190–1199). `integral_mixedTrace_pauli` in `SliceMixedTracePauli`
provides that transport on the enlarged half-slab occupation space.
The source crossing-mode `H^l` trace
(:1682–1686,2314–2320,2349–2354) is proved by `integral_mixedTrace_pauli_boundary`
in `SliceMixedTraceBoundary`.

Verbatim source paragraph:
```tex
Set $T_j=K_{\beta_j,S_j}^{1/2}M_0$. These are
Hilbert--Schmidt by the same quotient Gaussian calculation as
\eqref{eq:slab-shifted-hs}. Move the first square root cyclically
to the end of the trace. The product then has alternating factors
$B_jT_ju_jT_{j-1}^*$. Schatten H\"older, with $2n_1$ equal
exponents, bounds its absolute trace by
\[
 \prod_j\|B_j\|\prod_j\|T_j\|_{2n_1}^2.
\]
``` -/
theorem exists_sqrt_slab_variance_transfer_cycle_bound
    {T Y spin : Type*} [AddCommGroup T] [DecidableEq T] [AddCommGroup Y]
    [Fintype Y] [DecidableEq Y]
    [Fintype spin] [DecidableEq spin] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} (hr : 0 < r)
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ) (hev : ∀ σ, ev σ ^ 2 = 1)
    (bgs : CubicalCell Y (Fin n) (0 + 1) → Circle)
    {m : ℕ} (hm : m ≠ 0) (S : Fin m → Finset (CubicalCell Y (Fin n) (0 + 1)))
    (β : Fin m → CubicalCell Y (Fin n) (0 + 1) → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    {κ : Type*} (v : HilbertBasis κ ℂ (Lp ℂ 2
      (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))) :
    let N := slabMatrix τ e' γ w ρ mass ev bgs
    let d := fun m : SlabIndex spin n Y ×ₗ Fin 2 ↦
      Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)
    let N' := fun c : Configuration e' r (0 + 1) ↦ (fockWeight d)ᴴ * N c
    ∃ (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
      (hNC' : ∀ c i j, ‖N' c i j‖ ≤
        (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev bgs).choose),
    let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let B := fun j ↦ Matrix.diagonal fun b ↦ if b ∈ S j then (1 / 4 : ℝ) else 1 / 2
    let ξ := fun j ↦ WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * β j b
    let L := (WithLp.linearEquiv 2 ℝ (CubicalCell Y (Fin n) (0 + 1) → ℝ)).toLinearMap
    let G : Fin m → H →L[ℂ] H := fun j ↦ Lp.twistedOp volume
      (fun z : EuclideanSpace ℝ (CubicalCell Y (Fin n) (0 + 1)) ↦
        Matrix.gaussianKernel (B j) 0 z.ofLp)
      (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr L) (ξ j)
    let P : H →L[ℂ] H := sliceGaugeProjection e' r 0
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (slabCharge spin)
    let K : Fin m → H →L[ℂ] H := fun j ↦
      ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) • (G j ∘L P)
    let M₀ : H →L[ℂ] H := sliceMagneticOp (k := 0) hr 0 hN' hNC'
    let T : Fin m → H →L[ℂ] H := fun j ↦ CFC.sqrt (K j) ∘L M₀
    (∀ j, ∑' i, ‖T j (v i)‖ₑ ^ 2 ≠ ∞) ∧
      (∀ (U : H →L[ℂ] H) (A A' : Fin m → H →L[ℂ] H) (σ : Equiv.Perm (Fin m)),
        ‖∑' i, ⟪v i, (U * (List.ofFn fun j ↦
          A j * T j * (A' j * ContinuousLinearMap.adjoint (T (σ j)))).prod) (v i)⟫_ℂ‖ₑ ^ m ≤
          (ENNReal.ofReal ‖U‖ * ∏ j, (ENNReal.ofReal ‖A j‖ * ENNReal.ofReal ‖A' j‖)) ^ m *
            ∏ j, ∑' i, ‖⟪v i, ((ContinuousLinearMap.adjoint (T j) * T j) ^ m) (v i)⟫_ℂ‖ₑ) ∧
      ∀ (A U : Fin m → H →L[ℂ] H), 2 ≤ m →
        (∑' i, ⟪v i, (List.ofFn fun j ↦ ContinuousLinearMap.adjoint M₀ *
          (CFC.sqrt (K j) * A j * CFC.sqrt (K j)) * M₀ * U j).prod (v i)⟫_ℂ) =
        ∑' i, ⟪v i, (List.ofFn fun j ↦ CFC.sqrt (K j) * A j * CFC.sqrt (K j) *
          M₀ * U j * ContinuousLinearMap.adjoint M₀).prod (v i)⟫_ℂ := by
  classical
  intro N d N'
  have hN := measurable_slabMatrix_apply (r := r) τ e' γ w ρ mass ev bgs
  have hNC := (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev bgs).choose_spec
  have hex := exists_sliceInsertionSandwich_conj_fockWeight (k := 0) hr hN hNC d
    (fun m ↦ crossingPhase_mem_unitary hev _)
  refine hex.elim fun hN' hex ↦ hex.elim fun hNC' _ ↦ ?_
  refine ⟨hN', hNC', ?_⟩
  intro H B ξ L G P K M₀ T
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  have hB (j) : (B j).PosDef := Matrix.posDef_diagonal_iff.2 fun b ↦ by
    split_ifs <;> norm_num
  have hT (j) : ∑' i, ‖T j (v i)‖ₑ ^ 2 ≠ ∞ := by
    with_reducible
      exact tsum_enorm_sqrt_gaussian_sliceMagneticOp_sq_ne_top
        (X := Y) (ι := Fin n) (e := e') (r := r) (k := 0)
        (I := Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (J := Finset (SlabIndex spin n Y ×ₗ Fin 2)) (N := N') hr (hB j) (ξ j)
        (slabCharge spin) 0 hN' hNC' v
  refine ⟨hT, ?_, ?_⟩
  · intro U A A' σ
    exact ContinuousLinearMap.enorm_tsum_inner_mul_prod_ofFn_comp_adjoint_pow_le
      v v hm U A A' T σ
      (fun j ↦ ContinuousLinearMap.tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top
        v (hT j))
  · intro A U hm2
    let P' := fun j ↦ CFC.sqrt (K j) * A j * CFC.sqrt (K j) * M₀ * U j
    have hP' (j) : ∑' i, ‖P' j (v i)‖ₑ ^ 2 ≠ ∞ := by
      have hTU : ∑' i, ‖(T j ∘L U j) (v i)‖ₑ ^ 2 ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (hT j))
          (ContinuousLinearMap.tsum_enorm_apply_comp_sq_le (T j) (U j) v v)
      have hleft := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hTU)
        (ContinuousLinearMap.tsum_enorm_comp_apply_sq_le
          (CFC.sqrt (K j) * A j) (T j ∘L U j) v)
      simpa only [P', T, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
        using hleft
    -- Eliminate the length before substituting the configuration-dependent operators.
    have cyclic {len : ℕ} (V W : Fin len → H →L[ℂ] H)
        (hV : ∀ j, ∑' i, ‖V j (v i)‖ₑ ^ 2 ≠ ∞) (h2 : 2 ≤ len) :
        (∑' i, ⟪v i, (List.ofFn fun j ↦
          W ((finRotate len).symm j) ∘L V j).prod (v i)⟫_ℂ) =
          ∑' i, ⟪v i, (List.ofFn fun j ↦ V j ∘L W j).prod (v i)⟫_ℂ := by
      rcases Nat.exists_eq_add_of_le' h2 with ⟨steps, rfl⟩
      exact ContinuousLinearMap.tsum_inner_list_prod_comp_rotate_of_two
        v v V W (hV 0) (hV (Fin.last (steps + 1)))
    have cut := cyclic P' (fun _ ↦ ContinuousLinearMap.adjoint M₀) hP' hm2
    simpa only [P', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using cut

end AbelianGauge
