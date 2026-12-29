/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTower
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoarseResolvent
public import GibbsMeasure.Mathlib.Analysis.Matrix.InvSqrt.Support
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.LinearImage

/-!
# The curvature Gaussian in photon tower coordinates

The standard Gaussian `γ_N` of the exact curvatures `F_N = curl C¹` of the fine torus
`(ℤ/L^k N)^ι` (counting inner product, `exactCurvatureSpace`) is the image of independent standard
Gaussians on all photon tower coordinates ([TP1] Proposition 3.1, `eq:term-tower-Gaussian`):

* the terminal coordinates `ξ` on the links of `(ℤ/N)^ι`, mapped to the terminal field by the
  pseudo-inverse square root `S_* = Δ_k^{+1/2}` of the terminal coarse form
  `Δ_k = lineCoarseForm L N k` (`towerTerminalRoot`, `S_* Δ_k S_* = P_*` with `P_*` the projection
  onto the range of `Δ_k`, `towerTerminalProjection`): the terminal law `m_*` is the image of a
  standard Gaussian under `S_*` (its density form `∝ exp (-‖curl H_k A‖²/2)` on the range of `Δ_k`
  is not stated here);
* the fluctuation coordinates `ζᵢ` on the links of every unit torus (`TowerFluct`).

The coordinates are indexed by `TowerCoord`; `towerCurvature` is the linear map
`(ξ, ζ) ↦ curl A_0^↓ (S_* ξ, ζ)` into the plaquette fields.

* `norm_towerCurvature`: `‖curl A_0^↓(S_* ξ, ζ)‖ = ‖Q (ξ, ζ)‖`, `Q` the orthogonal projection of
  `towerCoordProjection` (the support projection `P_*` on `ξ`, the slice projections on `ζ`): the
  energy identity `sum_sq_curl_towerField` with `S_* Δ_k S_* = P_*`.
* `range_towerCurvature`: the range of the tower curvature is `F_N` (gauge fixing
  `exists_isTowerGauge_sub_gradient`, the tower representation `exists_eq_towerField`, and
  `curl A_0^↓(A, 0) = 0` for `A` in the kernel of `Δ_k`).
* `map_stdGaussian_towerCurvature` (**the curvature Gaussian in tower coordinates**): the image of
  the standard Gaussian of the coordinates is `γ_N`
  (`ProbabilityTheory.map_stdGaussian_eq_of_norm_eq`).

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), Proposition 3.1 `prop:term-photon-tower`.
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Symmetric idempotents -/

theorem dotProduct_mulVec_mulVec_of_idempotent {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hPt : Pᵀ = P) (hP : P * P = P) (a b : n → ℝ) :
    (P *ᵥ a) ⬝ᵥ (P *ᵥ b) = (P *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec]
  congr 1
  calc (P *ᵥ a) ᵥ* P = (P *ᵥ a) ᵥ* Pᵀ := by rw [hPt]
    _ = P *ᵥ (P *ᵥ a) := vecMul_transpose _ _
    _ = P *ᵥ a := by rw [mulVec_mulVec, hP]

/-! ### The terminal root -/

section Terminal

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (ι L N) in
/-- **The terminal root** `S_* = Δ_k^{+1/2}`: the pseudo-inverse square root of the terminal coarse
form. -/
def towerTerminalRoot (k : ℕ) :
    Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ :=
  pseudoInvSqrt (lineCoarseForm L N k)

variable (ι L N) in
/-- **The terminal projection** `P_*`: the orthogonal projection onto the range of `Δ_k`, the
transverse terminal fields. -/
def towerTerminalProjection (k : ℕ) :
    Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ :=
  supportProjection (lineCoarseForm L N k)

/-- `‖curl H_k (S_* ξ)‖² = ‖P_* ξ‖²`. -/
theorem sum_sq_curl_lineLandauMinimizer_towerTerminalRoot (k : ℕ)
    (ξ : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∑ p, curl (Pi.single · 1)
        (lineLandauMinimizer L N k (towerTerminalRoot ι L N k *ᵥ ξ)) p ^ 2 =
      (towerTerminalProjection ι L N k *ᵥ ξ) ⬝ᵥ (towerTerminalProjection ι L N k *ᵥ ξ) := by
  have h := dotProduct_lineCoarseForm_mulVec (L := L) (N := N) k (towerTerminalRoot ι L N k *ᵥ ξ)
    (towerTerminalRoot ι L N k *ᵥ ξ)
  simp only [← sq] at h
  rw [← h, towerTerminalProjection, towerTerminalRoot,
    dotProduct_mulVec_mulVec_of_idempotent (transpose_supportProjection _)
      (supportProjection_mul_self _),
    ← pseudoInvSqrt_mul_mul_self (posSemidef_lineCoarseForm k), ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_comm _ ξ, dotProduct_mulVec ξ, ← mulVec_transpose, transpose_pseudoInvSqrt]

/-- Fields in the kernel of `Δ_k` have closed `k`-step minimisers. -/
theorem curl_lineLandauMinimizer_sub_towerTerminalProjection (k : ℕ)
    (A : LatticeLink (ι → ZMod N) ι → ℝ) :
    curl (Pi.single · 1)
      (lineLandauMinimizer L N k (A - towerTerminalProjection ι L N k *ᵥ A)) = 0 := by
  set B := A - towerTerminalProjection ι L N k *ᵥ A
  have hB : lineCoarseForm L N k *ᵥ B = 0 := by
    rw [mulVec_sub, mulVec_mulVec, towerTerminalProjection,
      mul_supportProjection (posSemidef_lineCoarseForm k).1, sub_self]
  have h := dotProduct_lineCoarseForm_mulVec (L := L) (N := N) k B B
  rw [hB, dotProduct_zero] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ mul_self_nonneg
    (curl (Pi.single · 1) (lineLandauMinimizer L N k B) p)).1 h.symm
  funext p
  exact mul_self_eq_zero.1 (h0 p (Finset.mem_univ p))

end Terminal

/-! ### Tower coordinates -/

section Coordinates

variable {L : ℕ} [NeZero L]

variable (ι L) in
/-- **The fluctuation coordinates** of the tower: the links of every unit torus
`(ℤ/L^{i+1} N)^ι`, `i < k`. -/
abbrev TowerFluctCoord (N k : ℕ) : Type _ :=
  Σ i : Fin k, LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι

variable (ι L) in
/-- **The tower coordinates**: the links of the terminal torus `(ℤ/N)^ι` and of every unit torus
`(ℤ/L^{i+1} N)^ι` of the tower. -/
abbrev TowerCoord (N k : ℕ) : Type _ :=
  LatticeLink (ι → ZMod N) ι ⊕ Σ i : Fin k, LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι

variable (ι L) in
/-- The terminal coordinates. -/
def towerTerminalCoord {N k : ℕ} (x : TowerCoord ι L N k → ℝ) :
    LatticeLink (ι → ZMod N) ι → ℝ :=
  fun l ↦ x (.inl l)

variable (ι L) in
/-- The fluctuation coordinates. -/
def towerFluctCoord {N k : ℕ} (x : TowerCoord ι L N k → ℝ) : TowerFluct ι L N k :=
  fun i l ↦ x (.inr ⟨i, l⟩)

variable (ι L) in
/-- **The fine field of the tower coordinates**: `A_0^↓ (S_* ξ, ζ)`. -/
def towerOfCoord (k N : ℕ) [NeZero N] (x : TowerCoord ι L N k → ℝ) :
    LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ :=
  towerField ι L k N (towerTerminalRoot ι L N k *ᵥ towerTerminalCoord ι L x)
    (towerFluctCoord ι L x)

theorem towerOfCoord_add (k N : ℕ) [NeZero N] (x y : TowerCoord ι L N k → ℝ) :
    towerOfCoord ι L k N (x + y) = towerOfCoord ι L k N x + towerOfCoord ι L k N y := by
  rw [towerOfCoord, towerOfCoord, towerOfCoord, ← towerField_add]
  congr 1
  · rw [← mulVec_add]
    rfl

theorem towerOfCoord_smul (k N : ℕ) [NeZero N] (c : ℝ) (x : TowerCoord ι L N k → ℝ) :
    towerOfCoord ι L k N (c • x) = c • towerOfCoord ι L k N x := by
  rw [towerOfCoord, towerOfCoord, ← towerField_smul]
  congr 1
  · rw [← mulVec_smul]
    rfl

variable (ι L) in
/-- **The orthogonal projection of the tower coordinates**: `P_*` on the terminal coordinates, the
slice projections on the fluctuations. -/
def towerCoordProjection (k N : ℕ) [NeZero N] (x : TowerCoord ι L N k → ℝ) :
    TowerCoord ι L N k → ℝ
  | .inl l => (towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L x) l
  | .inr ⟨i, l⟩ => (sliceProjection ι L (towerSize L N i) *ᵥ towerFluctCoord ι L x i) l

theorem dotProduct_towerCoord (k N : ℕ) [NeZero N] (x y : TowerCoord ι L N k → ℝ) :
    x ⬝ᵥ y = towerTerminalCoord ι L x ⬝ᵥ towerTerminalCoord ι L y +
      ∑ i : Fin k, towerFluctCoord ι L x i ⬝ᵥ towerFluctCoord ι L y i := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, towerTerminalCoord,
    towerFluctCoord]

theorem dotProduct_towerCoordProjection (k N : ℕ) [NeZero N] (hL : Odd L)
    (x y : TowerCoord ι L N k → ℝ) :
    towerCoordProjection ι L k N x ⬝ᵥ towerCoordProjection ι L k N y =
      towerCoordProjection ι L k N x ⬝ᵥ y := by
  rw [dotProduct_towerCoord, dotProduct_towerCoord]
  congr 1
  · exact dotProduct_mulVec_mulVec_of_idempotent (transpose_supportProjection _)
      (supportProjection_mul_self _) _ _
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact dotProduct_mulVec_mulVec_of_idempotent transpose_sliceProjection
      (sliceProjection_mul_self hL) _ _

theorem dotProduct_towerCoordProjection_self (k N : ℕ) [NeZero N]
    (x : TowerCoord ι L N k → ℝ) :
    towerCoordProjection ι L k N x ⬝ᵥ towerCoordProjection ι L k N x =
      (towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L x) ⬝ᵥ
          (towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L x) +
        towerEnergy ι L N k (towerFluctCoord ι L x) := by
  rw [dotProduct_towerCoord]
  rfl

/-- **The energy identity in tower coordinates**:
`‖curl A_0^↓(S_* ξ, ζ)‖² = ‖P_* ξ‖² + ∑ᵢ ‖Pᵢ ζᵢ‖² = ‖Q x‖²`. -/
theorem sum_sq_curl_towerOfCoord (k N : ℕ) [NeZero N] (hL : Odd L)
    (x : TowerCoord ι L N k → ℝ) :
    ∑ p, curl (Pi.single · 1) (towerOfCoord ι L k N x) p ^ 2 =
      towerCoordProjection ι L k N x ⬝ᵥ towerCoordProjection ι L k N x := by
  rw [towerOfCoord, sum_sq_curl_towerField hL, sum_sq_curl_lineLandauMinimizer_towerTerminalRoot,
    dotProduct_towerCoordProjection_self]

/-- **Every exact curvature is a tower curvature**: for every fine field `A₀` there are tower
coordinates `x` with `curl A_0^↓(S_* ξ, ζ) = curl A₀`. -/
theorem exists_curl_towerOfCoord_eq (k N : ℕ) [NeZero N] (hL : Odd L)
    (A₀ : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    ∃ x : TowerCoord ι L N k → ℝ,
      curl (Pi.single · 1) (towerOfCoord ι L k N x) = curl (Pi.single · 1) A₀ := by
  obtain ⟨χ, -, hG⟩ := exists_isTowerGauge_sub_gradient (ι := ι) (L := L) k N A₀
  obtain ⟨ζ, hζ⟩ := exists_eq_towerField hL k N _ hG
  set A := iterLineAverage L N k (A₀ - gradient (Pi.single · 1) χ)
  set S := towerTerminalRoot ι L N k
  set Δ := lineCoarseForm (ι := ι) L N k
  let x : TowerCoord ι L N k → ℝ
    | .inl l => (Δ *ᵥ (S *ᵥ A)) l
    | .inr ⟨i, l⟩ => ζ i l
  refine ⟨x, ?_⟩
  have hξ : S *ᵥ towerTerminalCoord ι L x = towerTerminalProjection ι L N k *ᵥ A := by
    rw [towerTerminalProjection,
      supportProjection_eq_pseudoInvSqrt_mul (posSemidef_lineCoarseForm k), ← mulVec_mulVec,
      ← mulVec_mulVec]
    rfl
  have hsplit : towerField ι L k N A ζ = towerOfCoord ι L k N x +
      towerField ι L k N (A - towerTerminalProjection ι L N k *ᵥ A) 0 := by
    rw [towerOfCoord, hξ, ← towerField_add, add_sub_cancel, add_zero]
    rfl
  have hker : curl (Pi.single · 1)
      (towerField ι L k N (A - towerTerminalProjection ι L N k *ᵥ A) 0) = 0 := by
    have h := sum_sq_curl_towerField (ι := ι) hL k N (A - towerTerminalProjection ι L N k *ᵥ A) 0
    rw [curl_lineLandauMinimizer_sub_towerTerminalProjection] at h
    have hE : towerEnergy ι L N k 0 = 0 := towerEnergy_zero_fluct k
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, hE, add_zero] at h
    funext p
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _).1 h p (Finset.mem_univ p))
  calc curl (Pi.single · 1) (towerOfCoord ι L k N x)
      = curl (Pi.single · 1) (towerField ι L k N A ζ) := by rw [hsplit, map_add, hker, add_zero]
    _ = curl (Pi.single · 1) (A₀ - gradient (Pi.single · 1) χ) := by rw [← hζ]
    _ = curl (Pi.single · 1) A₀ := by rw [map_sub, curl_gradient, sub_zero]

end Coordinates

/-! ### The curvature Gaussian -/

section Gaussian

variable {L : ℕ} [NeZero L]

variable (ι) in
/-- **The exact curvatures** `F_N = curl C¹` of the torus `(ℤ/M)^ι`, in the Euclidean structure of
the plaquette fields. -/
def exactCurvatureSpace (M : ℕ) [NeZero M] :
    Submodule ℝ (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod M) ι)) :=
  (LinearMap.range (curl (X := ι → ZMod M) (ι := ι) (Pi.single · 1))).map
    (WithLp.linearEquiv 2 ℝ (LatticePlaquette (ι → ZMod M) ι → ℝ)).symm.toLinearMap

theorem towerCoordProjection_add (k N : ℕ) [NeZero N] (x y : TowerCoord ι L N k → ℝ) :
    towerCoordProjection ι L k N (x + y) =
      towerCoordProjection ι L k N x + towerCoordProjection ι L k N y := by
  funext c
  rcases c with l | ⟨i, l⟩ <;>
    simp only [towerCoordProjection, Pi.add_apply, mulVec, dotProduct, towerFluctCoord,
      towerTerminalCoord, mul_add, Finset.sum_add_distrib]

theorem towerCoordProjection_smul (k N : ℕ) [NeZero N] (c : ℝ) (x : TowerCoord ι L N k → ℝ) :
    towerCoordProjection ι L k N (c • x) = c • towerCoordProjection ι L k N x := by
  funext a
  rcases a with l | ⟨i, l⟩ <;>
    simp only [towerCoordProjection, Pi.smul_apply, mulVec, dotProduct, towerFluctCoord,
      towerTerminalCoord, smul_eq_mul, Finset.mul_sum, mul_left_comm]

variable (ι L) in
/-- **The tower curvature** `x ↦ curl A_0^↓(S_* ξ, ζ)`, as a linear map of Euclidean spaces. -/
def towerCurvature (k N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (TowerCoord ι L N k) →L[ℝ]
      EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (curl (Pi.single · 1) (towerOfCoord ι L k N x.ofLp))
      map_add' := fun x y ↦ by
        rw [WithLp.ofLp_add, towerOfCoord_add, map_add, WithLp.toLp_add]
      map_smul' := fun c x ↦ by
        rw [WithLp.ofLp_smul, towerOfCoord_smul, map_smul, WithLp.toLp_smul, RingHom.id_apply] }

variable (ι L) in
/-- The orthogonal projection `Q` of the tower coordinates, on the Euclidean space. -/
def towerCoordProjectionCLM (k N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (TowerCoord ι L N k) →L[ℝ] EuclideanSpace ℝ (TowerCoord ι L N k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (towerCoordProjection ι L k N x.ofLp)
      map_add' := fun x y ↦ by
        rw [WithLp.ofLp_add, towerCoordProjection_add, WithLp.toLp_add]
      map_smul' := fun c x ↦ by
        rw [WithLp.ofLp_smul, towerCoordProjection_smul, WithLp.toLp_smul, RingHom.id_apply] }

theorem towerCurvature_apply (k N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    towerCurvature ι L k N x = WithLp.toLp 2 (curl (Pi.single · 1) (towerOfCoord ι L k N x.ofLp)) :=
  rfl

theorem towerCoordProjectionCLM_apply (k N : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    towerCoordProjectionCLM ι L k N x = WithLp.toLp 2 (towerCoordProjection ι L k N x.ofLp) :=
  rfl

/-- `Q` is an orthogonal projection: `⟪Q x, Q y⟫ = ⟪Q x, y⟫`. -/
theorem inner_towerCoordProjectionCLM (k N : ℕ) [NeZero N] (hL : Odd L)
    (x y : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    ⟪towerCoordProjectionCLM ι L k N x, towerCoordProjectionCLM ι L k N y⟫ =
      ⟪towerCoordProjectionCLM ι L k N x, y⟫ := by
  rw [towerCoordProjectionCLM_apply, towerCoordProjectionCLM_apply,
    EuclideanSpace.real_inner_toLp_toLp, dotProduct_towerCoordProjection k N hL,
    ← EuclideanSpace.real_inner_toLp_toLp, WithLp.toLp_ofLp]

/-- **`‖curl A_0^↓(S_* ξ, ζ)‖ = ‖Q x‖`**: the energy identity in tower coordinates. -/
theorem norm_towerCurvature (k N : ℕ) [NeZero N] (hL : Odd L)
    (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    ‖towerCurvature ι L k N x‖ = ‖towerCoordProjectionCLM ι L k N x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, towerCurvature_apply, towerCoordProjectionCLM_apply,
    EuclideanSpace.real_inner_toLp_toLp, EuclideanSpace.real_inner_toLp_toLp,
    ← sum_sq_curl_towerOfCoord k N hL]
  simp only [dotProduct, sq]

/-- **The range of the tower curvature is `F_N`.** -/
theorem range_towerCurvature (k N : ℕ) [NeZero N] (hL : Odd L) :
    LinearMap.range (towerCurvature ι L k N : EuclideanSpace ℝ (TowerCoord ι L N k) →ₗ[ℝ]
      EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι)) =
      exactCurvatureSpace ι (towerSize L N k) := by
  ext F
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, LinearMap.mem_range_self _ (towerOfCoord ι L k N x.ofLp), rfl⟩
  · rintro ⟨_, ⟨A₀, rfl⟩, rfl⟩
    obtain ⟨x, hx⟩ := exists_curl_towerOfCoord_eq (ι := ι) k N hL A₀
    refine ⟨WithLp.toLp 2 x, ?_⟩
    change WithLp.toLp 2 _ = WithLp.toLp 2 _
    rw [WithLp.ofLp_toLp, hx]

/-- **The curvature Gaussian in photon tower coordinates** ([TP1] Proposition 3.1,
`eq:term-tower-Gaussian`): the tower curvature maps the standard Gaussian of the tower coordinates
(independent standard Gaussians on the terminal links and on the links of every unit torus) to the
standard Gaussian `γ_N` of the exact curvatures. -/
theorem map_stdGaussian_towerCurvature (k N : ℕ) [NeZero N] (hL : Odd L) :
    (stdGaussian (EuclideanSpace ℝ (TowerCoord ι L N k))).map (towerCurvature ι L k N) =
      (stdGaussian (exactCurvatureSpace ι (towerSize L N k))).map
        (exactCurvatureSpace ι (towerSize L N k)).subtypeL :=
  map_stdGaussian_eq_of_norm_eq (inner_towerCoordProjectionCLM k N hL) (norm_towerCurvature k N hL)
    (range_towerCurvature k N hL)

end Gaussian

end LatticeGauge.Abelian
