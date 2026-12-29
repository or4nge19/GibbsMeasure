/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.SampledResponseLimit
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusResponse
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.TraceDifference

/-!
# The fourth-power trace of the first sampled response converges

In the antiperiodic chamber at spacing `η = R/N`, with `R_η = η (D^ch[0] + m̄η)⁻¹`, the first
sampled vertex `V_{1,η} = η⁻¹ D_1`, `R_0 = κ⁻¹ J S^R_{m̄/κ} J*` and the torus vertex `V_0` of the
label field (`κ = lightCoeff w`):

* `ContinuousLinearMap.trace_pow_four_comp_comm_of_isSchatten_four`: `tr (J X)⁴ = tr (X J)⁴` for
  `X ∈ 𝔖₄` and bounded `J` between two Hilbert spaces;
* `ContinuousLinearMap.enorm_trace_pow_four_sub_le_four_mul_max`: [QED3]
  (eq:response-fourth-trace-difference) for the trace, and
  `ContinuousLinearMap.tendsto_trace_pow_four_of_tendsto_eSchattenNorm_sub`: `X ↦ tr X⁴` is
  continuous on `𝔖₄`;
* `MeasureTheory.Lp.isSchatten_four_diracTorusResolvent`: `S^R ∈ 𝔖₄`;
* `AffineSignedPerm.trace_pow_four_lightCoeff_inv_smul_diagonal_comp_diracTorusVertex`: [QED3],
  proof of `prop:response-fourth`, L16039–16042: `tr (R_0 V_0)⁴ = tr (S^R_{m̄/κ} iγ·a^R)⁴`;
* `AffineSignedPerm.tendsto_trace_pow_four_inv_chamberDirac_mul_probeVertex`: reduction of
  [QED3], L16035–16042 (`tr (G_η D_1)⁴ → tr (S^R iγ·a^R)⁴`) to the uniform approximation of
  L16010–16012. It is applied to the sampled periodic probe inside the proof of
  `AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L16027–16069.
-/

@[expose] public section

open Filter Finset Matrix ContinuousLinearMap MeasureTheory MeasureTheory.Lp SchwartzMap
open CubicalCell (linkEquiv)
open scoped Topology InnerProductSpace ENNReal

namespace ContinuousLinearMap

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- **Cyclicity of a fourth-power trace through two spaces**: for `X ∈ 𝔖₄` and bounded `J`,
`tr_E (J X)⁴ = tr_G (X J)⁴`. -/
theorem trace_pow_four_comp_comm_of_isSchatten_four {X : E →L[ℂ] G} (J : G →L[ℂ] E)
    (hX : X.IsSchatten 4) : ((J ∘L X) ^ 4).trace = ((X ∘L J) ^ 4).trace := by
  have h3 : (4 : ℝ).HolderTriple 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hJX := hX.comp_left four_pos J
  have hP : ((J ∘L X) ∘L ((J ∘L X) ∘L J)).IsSchatten 2 :=
    hJX.comp h3 (hJX.comp_right four_pos J)
  have hQ : (X ∘L (J ∘L X)).IsSchatten 2 := hX.comp h3 hJX
  have hPQ : ((J ∘L X) ∘L ((J ∘L X) ∘L J)) ∘L (X ∘L (J ∘L X)) = (J ∘L X) ^ 4 := by
    ext1 x
    simp only [pow_succ, pow_zero, one_mul, _root_.mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply]
  have hQP : (X ∘L (J ∘L X)) ∘L ((J ∘L X) ∘L ((J ∘L X) ∘L J)) = (X ∘L J) ^ 4 := by
    ext1 x
    simp only [pow_succ, pow_zero, one_mul, _root_.mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply]
  rw [← hPQ, ← hQP]
  exact trace_comp_comm_of_isSchatten_two hP hQ

/-- **A fourth-power trace is unchanged by an isometric embedding**: for `ι' ι = 1` and
`Y ∈ 𝔖₄`, `tr (ι Y ι')⁴ = tr Y⁴`. -/
theorem trace_pow_four_comp_comp_of_comp_eq_id {ι : E →L[ℂ] G} {ι' : G →L[ℂ] E}
    (hι : ι' ∘L ι = ContinuousLinearMap.id ℂ E) {Y : E →L[ℂ] E} (hY : Y.IsSchatten 4) :
    ((ι ∘L Y ∘L ι') ^ 4).trace = (Y ^ 4).trace := by
  have h := trace_pow_four_comp_comm_of_isSchatten_four ι (hY.comp_right four_pos ι')
  rwa [ContinuousLinearMap.comp_assoc, hι, ContinuousLinearMap.comp_id] at h

/-- **Conjugating a fourth-power trace**: if `S ∈ 𝔖₄` and `J' V J = c W`, `c ≠ 0`, then
`tr ((c⁻¹ J S J') V)⁴ = tr (S W)⁴`. -/
theorem trace_pow_four_inv_smul_comp_comp_comp_eq {J : G →L[ℂ] E} {J' : E →L[ℂ] G}
    {S W : G →L[ℂ] G} {V : E →L[ℂ] E} {c : ℂ} (hc : c ≠ 0) (hS : S.IsSchatten 4)
    (h : J' ∘L V ∘L J = c • W) :
    (((c⁻¹ • (J ∘L S ∘L J')) ∘L V) ^ 4).trace = ((S ∘L W) ^ 4).trace := by
  have hX : (S ∘L (c⁻¹ • (J' ∘L V))).IsSchatten 4 := hS.comp_right four_pos _
  have e1 : J ∘L S ∘L (c⁻¹ • (J' ∘L V)) = (c⁻¹ • (J ∘L S ∘L J')) ∘L V := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul]
  have e2 : (S ∘L (c⁻¹ • (J' ∘L V))) ∘L J = S ∘L W := by
    ext1 x
    have hx : J' (V (J x)) = c • W x := congrArg (· x) h
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply]
    rw [hx, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h4 := trace_pow_four_comp_comm_of_isSchatten_four J hX
  rwa [e1, e2] at h4

/-- **The fourth-power trace difference** ([QED3], proof of `prop:response-fourth`,
(eq:response-fourth-trace-difference)): for `X, Z ∈ 𝔖₄`,
`|tr X⁴ - tr Z⁴| ≤ 4 max(‖X‖₄, ‖Z‖₄)³ ‖X - Z‖₄`. -/
theorem enorm_trace_pow_four_sub_le_four_mul_max {X Z : E →L[ℂ] E} (hX : X.IsSchatten 4)
    (hZ : Z.IsSchatten 4) :
    ‖(X ^ 4).trace - (Z ^ 4).trace‖ₑ ≤
      4 * max (X.eSchattenNorm 4) (Z.eSchattenNorm 4) ^ 3 * (X - Z).eSchattenNorm 4 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  have h4 : ∀ T : E →L[ℂ] E, T.IsSchatten 4 → (T ^ 4).IsSchatten 1 := fun T hT ↦ by
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hT hT) hT) hT)
      (eSchattenNorm_one_mul_mul_mul_le T T T T)
  rw [trace_eq_traceOfBasis_of_isSchatten_one (h4 X hX) b,
    trace_eq_traceOfBasis_of_isSchatten_one (h4 Z hZ) b]
  exact enorm_tsum_inner_pow_four_sub_le b hX hZ

/-- **The fourth-power trace is continuous on `𝔖₄`**: if `‖X_i - L‖₄ → 0` and `L ∈ 𝔖₄`, then
`tr X_i⁴ → tr L⁴`. -/
theorem tendsto_trace_pow_four_of_tendsto_eSchattenNorm_sub {ι : Type*} {l : Filter ι}
    {X : ι → E →L[ℂ] E} {L : E →L[ℂ] E} (hL : L.IsSchatten 4)
    (h : Tendsto (fun i ↦ (X i - L).eSchattenNorm 4) l (𝓝 0)) :
    Tendsto (fun i ↦ (X i ^ 4).trace) l (𝓝 (L ^ 4).trace) := by
  have hK : 4 * (L.eSchattenNorm 4 + 1) ^ 3 ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨hL, ENNReal.one_ne_top⟩))
  have hlim := ENNReal.Tendsto.const_mul h (a := 4 * (L.eSchattenNorm 4 + 1) ^ 3)
    (Or.inr hK)
  rw [mul_zero] at hlim
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ zero_le) ?_)
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with i hi
  have hXL : (X i - L).IsSchatten 4 := ne_top_of_le_ne_top ENNReal.one_ne_top hi
  have hX : (X i).IsSchatten 4 := by
    have h' := hXL.add (by norm_num) hL
    rwa [sub_add_cancel] at h'
  have hXK : (X i).eSchattenNorm 4 ≤ L.eSchattenNorm 4 + 1 := by
    calc (X i).eSchattenNorm 4 = ((X i - L) + L).eSchattenNorm 4 := by rw [sub_add_cancel]
      _ ≤ (X i - L).eSchattenNorm 4 + L.eSchattenNorm 4 := eSchattenNorm_add_le (by norm_num) _ _
      _ ≤ 1 + L.eSchattenNorm 4 := by gcongr
      _ = L.eSchattenNorm 4 + 1 := add_comm _ _
  rw [edist_eq_enorm_sub]
  refine (enorm_trace_pow_four_sub_le_four_mul_max hX hL).trans ?_
  gcongr
  exact max_le hXK le_self_add

end ContinuousLinearMap

/-- **The trace of a matrix as an operator** on `EuclideanSpace ℂ m`. -/
theorem Matrix.trace_toEuclideanCLM {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) : (toEuclideanCLM (𝕜 := ℂ) A).trace = A.trace := by
  rw [← ContinuousLinearMap.trace_toLinearMap, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

namespace MeasureTheory.Lp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

/-- **`S^R ∈ 𝔖₄`**: the blocks of the torus Dirac resolvent satisfy `∑_n ‖s(ξ_n)‖⁴ < ∞`. -/
theorem isSchatten_four_diracTorusResolvent (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    {R : ℝ} (hR : 0 < R) : (diracTorusResolvent hγ hM R).IsSchatten 4 := by
  have h := lp.eSchattenNorm_diagonal_rpow_le
    (fun n ↦ diracSymbol γ M (EuclideanSpace.shiftedFreq R halfShift n))
    (fun _ ↦ hγ.norm_diracSymbol_le hM _) (N := 2) two_ne_zero
  have hfin : ∑' n : Fin 3 → ℤ,
      ENNReal.ofReal ‖diracSymbol γ M (EuclideanSpace.shiftedFreq R halfShift n)‖ ^
        (((2 * 2 : ℕ)) : ℝ) ≠ ∞ := by
    simp_rw [ENNReal.rpow_natCast]
    convert tsum_ofReal_norm_diracSymbol_sq_sq_ne_top hγ hM hR using 3 with n
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← pow_mul]
  have hlt := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) h
  rw [show (2 * ((2 : ℕ) : ℝ)) = 4 by norm_num, Ne,
    ENNReal.rpow_eq_top_iff_of_pos (by positivity)] at hlt
  exact hlt

/-- The torus vertex of `iγ·a` is homogeneous in the matrices `γ`. -/
theorem diracTorusVertex_vertexField_smul {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (z : ℂ)
    (G : Fin 3 → F →L[ℂ] F) (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    diracTorusVertex hR c (vertexField (fun ν ↦ z • G ν) a).toBoundedContinuousFunction =
      z • diracTorusVertex hR c (vertexField G a).toBoundedContinuousFunction := by
  rw [← diracTorusVertex_smul]
  congr 1
  refine BoundedContinuousFunction.ext fun x ↦ ?_
  simp only [BoundedContinuousFunction.coe_smul, Pi.smul_apply,
    toBoundedContinuousFunction_apply, vertexField_apply, Finset.smul_sum, smul_comm _ z]

end MeasureTheory.Lp

namespace AffineSignedPerm

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The fourth-power trace of `R_0 V_0` is the four-component trace** ([QED3], proof of
`prop:response-fourth`, L16039–16042, after `J* V_0 J = iκγ·a^R`, L16027–16033): for
`R_0 = κ⁻¹ J S^R_{m̄/κ} J*` (`κ = lightCoeff w`) and the torus vertex `V_0` of the label field,
`tr (R_0 V_0)⁴ = tr (S^R_{m̄/κ} iγ·a^R)⁴`; at the standard weights `κ = 1` (`lightCoeff_standard`).
The source reads this off the upper triangular form of `R_0 V_0` relative to
`ran J ⊕ ran J^⊥`; the proof here is the cyclicity of the trace through `J`
(`ContinuousLinearMap.trace_pow_four_inv_smul_comp_comp_comp_eq`) with `S^R ∈ 𝔖₄`. -/
theorem trace_pow_four_lightCoeff_inv_smul_diagonal_comp_diracTorusVertex
    {γ : Fin (2 + 1) → Matrix s s ℂ} {w : Fin (2 + 2) → ℝ} (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) {R : ℝ} (hR : 0 < R)
    (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    ((((((lightCoeff w)⁻¹ : ℝ) : ℂ) •
          (lp.diagonal (fun _ ↦ clusterInjection (n := 2) (s := s) Unit) (fun _ ↦ le_rfl) ∘L
            diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ)
              (div_pos hmbar (lightCoeff_pos hw0)) R ∘L
            lp.diagonal (fun _ ↦ adjoint (clusterInjection (n := 2) (s := s) Unit))
              (fun _ ↦ le_rfl))) ∘L
          diracTorusVertex hR 0 (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ)
            (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1) -
              directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1))
            a).toBoundedContinuousFunction) ^ 4).trace =
      ((diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ)
          (div_pos hmbar (lightCoeff_pos hw0)) R ∘L
        diracTorusVertex hR 0 (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (γ ν)))
          a).toBoundedContinuousFunction) ^ 4).trace := by
  have hκ : ((lightCoeff w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lightCoeff_pos hw0).ne'
  rw [Complex.ofReal_inv]
  refine trace_pow_four_inv_smul_comp_comp_comp_eq hκ
    (isSchatten_four_diracTorusResolvent _ _ hR) ?_
  rw [diagonal_adjoint_clusterInjection_comp_diracTorusVertex_comp_diagonal γ w ρ hR 0 a,
    diracTorusVertex_vertexField_smul]

/-- **The fourth-power trace of the first sampled response converges**: reduction of [QED3],
proof of `prop:response-fourth`, L16035–16042 (`R_η V_{1,η} → R_0 V_0` in `𝔖₄`, "thus its
fourth-power trace is the desired four-component trace"), to the uniform approximation of
L16010–16012: in the antiperiodic background at `η = R/N`, for vertex masses `M_N` and a link field
with `|A| ≤ C` whose values `A_ν(x)`, `A_ν(x - e_ν)` are uniformly within `ε_N → 0` of
`a_ν((R/N) x)`, `tr (G_η D_1)⁴ → tr (S^R_{m̄/κ} iγ·a^R)⁴` (`G_η = (D^ch[0] + m̄η)⁻¹`,
`G_η D_1 = R_η V_{1,η}`, `κ = lightCoeff w`; at the standard weights `κ = 1`). It is applied to
the sampled periodic probe inside the proof of
`AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`. -/
theorem tendsto_trace_pow_four_inv_chamberDirac_mul_probeVertex
    {p : ∀ N : ℕ+, (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (2 + 1) → Matrix s s ℂ}
    {w : Fin (2 + 2) → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) {R : ℝ} (hR : 0 < R) (M : ℕ+ → ℝ)
    (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    {A : ∀ N : ℕ+, CubicalCell (Fin (2 + 1) → ZMod (N : ℕ)) (Fin (2 + 1)) 1 → ℝ} {C : ℝ}
    (hC : ∀ N b, |A N b| ≤ C) {ε : ℕ+ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hA : ∀ N x ν, |A N (linkEquiv (x, ν)) -
      a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N)
    (hA' : ∀ N x ν, |A N (linkEquiv (x - p N (Pi.single ν 1), ν)) -
      a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N) :
    Tendsto (fun N : ℕ+ ↦ Matrix.trace (((chamberDirac (p N) γ w ρ
        (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ Real.pi / (N : ℕ)))⁻¹ *
          probeVertex (p N) γ w ρ (M N) (constantLink fun _ ↦ Real.pi / (N : ℕ))
            (fun b ↦ R / (N : ℕ) * A N b) 1) ^ 4)) atTop
      (𝓝 ((diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ)
          (div_pos hmbar (lightCoeff_pos hw0)) R ∘L
        diracTorusVertex hR 0 (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (γ ν)))
          a).toBoundedContinuousFunction) ^ 4).trace) := by
  have hX := tendsto_eSchattenNorm_four_fourierEmbedding_mul_probeVertex_sub hp hγ hγγ hw hρ hw0
    hmbar hR M a hC hε hA hA'
  have hL := IsSchatten.of_tendsto_eSchattenNorm_sub (by norm_num) hX
    (Eventually.of_forall fun N : ℕ+ ↦ IsSchatten.comp_left four_pos _
      (IsSchatten.comp_right four_pos (eSchattenNorm_ne_top four_pos _) _))
  have hT := tendsto_trace_pow_four_of_tendsto_eSchattenNorm_sub hL hX
  rw [trace_pow_four_lightCoeff_inv_smul_diagonal_comp_diracTorusVertex ρ hγ hγγ hw0 hmbar hR
    a] at hT
  refine hT.congr fun N ↦ ?_
  have hη : ((R / (N : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_pos hR (Nat.cast_pos.2 N.pos)).ne'
  rw [trace_pow_four_comp_comp_of_comp_eq_id adjoint_fourierEmbedding_comp_fourierEmbedding
    (eSchattenNorm_ne_top four_pos _), ← map_pow, Matrix.trace_toEuclideanCLM, smul_mul_assoc,
    mul_smul_comm, smul_smul, pow_one, mul_inv_cancel₀ hη, one_smul,
    ← Matrix.nonsing_inv_eq_ringInverse]

end AffineSignedPerm
