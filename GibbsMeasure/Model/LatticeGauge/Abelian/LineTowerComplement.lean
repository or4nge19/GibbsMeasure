/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerGaussian
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Tail

/-!
# The large-field complement of the photon tower

The tower coordinates of a curvature field `F` are `T* F` (`towerCoordOf`), `T` the tower
curvature (`towerCurvature`); on the exact curvatures `T T* F = F`
(`towerCurvature_towerCoordOf`), so `F` is the tower curvature of its coordinates. Every
coordinate is a pairing `⟨T e_c, F⟩` with `‖T e_c‖ ≤ 1`, and the terminal curvature
`curl A_*(p)` of the terminal field `A_* = S_* ξ` (`towerTerminalField`) is a pairing of norm at
most `c_k = (L^{4k}/L^{dk})^{1/2}`, by the energy identity and the contraction of the plaquette
averages (`pow_mul_sq_curl_towerTerminalField_le`). In [TP1] units, where the terminal field is
rescaled to unit curvature variance, `c_k = 1`.

* `towerTerminal_complement_le` ([TP1] Proposition 3.2, `m_*(χ_* = 0) ≤ ε₄`): under the standard
  Gaussian of the tower coordinates, `P(∃ p, |curl A_*(p)| > t) ≤ 2 #P e^{-t²/(2 c_k²)}`.
* `tower_complement_le_of_lintegral_exp_le` ([TP1] Proposition 3.2, `μ̄(𝔊ᶜ) ≤ ε₃`): for a law `μ`
  of the curvature with Gaussian domination on the exact curvatures,
  `∫ e^{⟨g, F⟩} dμ ≤ e^{‖P_{F_N} g‖²/2}`, the complement of the small-field event
  `𝔊 = {|(T* F)(c)| ≤ qᵢ for the fluctuation coordinates c of level i, |curl A_*(T* F)| ≤ t}`
  has `μ(𝔊ᶜ) ≤ ∑_{i, l} 2 e^{-qᵢ²/2} + 2 #P e^{-t²/(2 c_k²)}` (the union bound with the
  sub-Gaussian tails `ProbabilityTheory.measure_lt_abs_le_of_lintegral_exp_le`).

* `map_stdGaussian_towerCoordOf` ([TP1] `eq:term-tower-Gaussian`, `γ_N ↦ m_* ⊗ ∏ μ_I`): under
  `γ_N` the coordinates `T* F` have the law of the projected standard Gaussian `Q x`; the terminal
  law `m_*` (`towerTerminalLaw`, the law of `A_*(T* F)`) is the law of `S_* ξ`
  (`towerTerminalLaw_eq`), and `m_*(∃ p, |curl A(p)| > c_k s) ≤ 2 #P e^{-s²/2}`
  (`towerTerminalLaw_complement_le`).
* `sum_card_mul_exp_towerThreshold_le` (`eq:term-complement-union`): the [TP1] thresholds
  `qᵢ = (v + (i + 1) log L / 2)^{p₀}` with `v ≥ 1`, `p₀ v^{p₀-1} ≥ 28`, `L ≥ 2`, `d ≤ 6` give
  `∑ᵢ #links · 2 e^{-qᵢ²/2} ≤ 2 d N^d e^{-v^{p₀}/2}`.

The fluctuation coordinates here are those of all links of every unit torus (the basis-free slice
coordinates of the carrier's block step), so the count `∑ᵢ #(links of level i)` replaces the
dimension count `dim V_j` of [TP1] `eq:term-tower-coordinate-count`.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), Proposition 3.1 (`eq:term-tower-row-norms`) and Proposition 3.2
  `prop:term-complement`.
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-! ### The terminal field and its curvature -/

variable (ι L) in
/-- **The terminal field of the tower coordinates** `A_* = S_* ξ`. -/
def towerTerminalField (k N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    LatticeLink (ι → ZMod N) ι → ℝ :=
  towerTerminalRoot ι L N k *ᵥ towerTerminalCoord ι L x.ofLp

theorem towerOfCoord_eq_towerField (k N : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    towerOfCoord ι L k N x.ofLp =
      towerField ι L k N (towerTerminalField ι L k N x) (towerFluctCoord ι L x.ofLp) := rfl

/-- The terminal field only sees the projected terminal coordinates: `A_*(Q x) = A_*(x)`. -/
theorem towerTerminalField_towerCoordProjectionCLM (k N : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    towerTerminalField ι L k N (towerCoordProjectionCLM ι L k N x) =
      towerTerminalField ι L k N x := by
  rw [towerTerminalField, towerTerminalField, towerCoordProjectionCLM_apply, WithLp.ofLp_toLp]
  change towerTerminalRoot ι L N k *ᵥ (towerTerminalProjection ι L N k *ᵥ
    towerTerminalCoord ι L x.ofLp) = _
  rw [mulVec_mulVec, towerTerminalRoot, towerTerminalProjection,
    pseudoInvSqrt_mul_supportProjection]

/-- `‖P_* ξ‖² ≤ ‖Q x‖²`. -/
theorem dotProduct_towerTerminalProjection_le (k N : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    (towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L x.ofLp) ⬝ᵥ
        (towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L x.ofLp) ≤
      ‖towerCoordProjectionCLM ι L k N x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, towerCoordProjectionCLM_apply,
    EuclideanSpace.real_inner_toLp_toLp, dotProduct_towerCoordProjection_self]
  exact le_add_of_nonneg_right (towerEnergy_nonneg k _)

/-- **The terminal curvature is bounded by the coordinates** (`eq:term-tower-row-norms`, in lattice
units): `L^{dk} |curl A_*(p)|² ≤ L^{4k} ‖Q x‖²`, from `curl A = Q_k^{(2)} curl H_k A`, the
contraction of the plaquette averages, and `‖curl H_k S_* ξ‖ = ‖P_* ξ‖`. -/
theorem pow_mul_sq_curl_towerTerminalField_le (k N : ℕ) [NeZero N]
    (x : EuclideanSpace ℝ (TowerCoord ι L N k)) (p : LatticePlaquette (ι → ZMod N) ι) :
    (L : ℝ) ^ (Fintype.card ι * k) * curl (Pi.single · 1) (towerTerminalField ι L k N x) p ^ 2 ≤
      (L : ℝ) ^ (4 * k) * ‖towerCoordProjectionCLM ι L k N x‖ ^ 2 := by
  set A := towerTerminalField ι L k N x
  have hA : curl (Pi.single · 1) A = iterPlaquetteAverage L N k
      (curl (Pi.single · 1) (lineLandauMinimizer L N k A)) := by
    rw [← curl_iterLineAverage, iterLineAverage_lineLandauMinimizer]
  have h1 : curl (Pi.single · 1) A p ^ 2 ≤ ∑ q, curl (Pi.single · 1) A q ^ 2 :=
    Finset.single_le_sum (f := fun q ↦ curl (Pi.single · 1) A q ^ 2) (fun q _ ↦ sq_nonneg _)
      (Finset.mem_univ p)
  have h2 := pow_mul_sum_sq_iterPlaquetteAverage_le (L := L) (N := N) k
    (curl (Pi.single · 1) (lineLandauMinimizer L N k A))
  have h3 : ∑ q, curl (Pi.single · 1) (lineLandauMinimizer L N k A) q ^ 2 =
      (towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L x.ofLp) ⬝ᵥ
        (towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L x.ofLp) :=
    sum_sq_curl_lineLandauMinimizer_towerTerminalRoot k (towerTerminalCoord ι L x.ofLp)
  rw [← hA, h3] at h2
  have hLd : (0 : ℝ) ≤ (L : ℝ) ^ (Fintype.card ι * k) := by positivity
  have hL4 : (0 : ℝ) ≤ (L : ℝ) ^ (4 * k) := by positivity
  calc (L : ℝ) ^ (Fintype.card ι * k) * curl (Pi.single · 1) A p ^ 2
      ≤ (L : ℝ) ^ (Fintype.card ι * k) * ∑ q, curl (Pi.single · 1) A q ^ 2 :=
        mul_le_mul_of_nonneg_left h1 hLd
    _ ≤ (L : ℝ) ^ (4 * k) *
        ((towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L x.ofLp) ⬝ᵥ
          (towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L x.ofLp)) := h2
    _ ≤ (L : ℝ) ^ (4 * k) * ‖towerCoordProjectionCLM ι L k N x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (dotProduct_towerTerminalProjection_le k N x) hL4

variable (ι L) in
/-- The terminal curvature on a plaquette `p`, a functional of the tower coordinates. -/
def towerTerminalCurl (k N : ℕ) [NeZero N] (p : LatticePlaquette (ι → ZMod N) ι) :
    StrongDual ℝ (EuclideanSpace ℝ (TowerCoord ι L N k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ curl (Pi.single · 1) (towerTerminalField ι L k N x) p
      map_add' := fun x y ↦ by
        simp only [towerTerminalField, WithLp.ofLp_add]
        rw [show towerTerminalCoord ι L (x.ofLp + y.ofLp) =
          towerTerminalCoord ι L x.ofLp + towerTerminalCoord ι L y.ofLp from rfl, mulVec_add,
          map_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        simp only [towerTerminalField, WithLp.ofLp_smul, RingHom.id_apply, smul_eq_mul]
        rw [show towerTerminalCoord ι L (c • x.ofLp) = c • towerTerminalCoord ι L x.ofLp from rfl,
          mulVec_smul, map_smul, Pi.smul_apply, smul_eq_mul] }

theorem towerTerminalCurl_apply (k N : ℕ) [NeZero N] (p : LatticePlaquette (ι → ZMod N) ι)
    (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    towerTerminalCurl ι L k N p x = curl (Pi.single · 1) (towerTerminalField ι L k N x) p := rfl

variable (L) in
/-- The terminal curvature scale `c_k = (L^{4k} / L^{dk})^{1/2}` in lattice units. -/
def towerCurlScale (ι : Type*) [Fintype ι] (k : ℕ) : ℝ :=
  √((L : ℝ) ^ (4 * k) / (L : ℝ) ^ (Fintype.card ι * k))

omit [LinearOrder ι] in
theorem towerCurlScale_pos (k : ℕ) : 0 < towerCurlScale L ι k := by
  have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  exact Real.sqrt_pos.2 (by positivity)

/-- `|curl A_*(p)| ≤ c_k ‖Q x‖`. -/
theorem abs_towerTerminalCurl_le (k N : ℕ) [NeZero N] (hL : Odd L)
    (p : LatticePlaquette (ι → ZMod N) ι) (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    |towerTerminalCurl ι L k N p x| ≤ towerCurlScale L ι k * ‖x‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hd : (0 : ℝ) < (L : ℝ) ^ (Fintype.card ι * k) := by positivity
  have h := pow_mul_sq_curl_towerTerminalField_le k N x p
  have hQ := (towerCoordProjectionCLM ι L k N).norm_apply_le_of_inner_apply_apply
    (inner_towerCoordProjectionCLM k N hL) x
  rw [towerTerminalCurl_apply, ← abs_of_nonneg (mul_nonneg (towerCurlScale_pos k).le
    (norm_nonneg x)), ← sq_le_sq, mul_pow, towerCurlScale, Real.sq_sqrt (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm]
  calc (L : ℝ) ^ (Fintype.card ι * k) * curl (Pi.single · 1) (towerTerminalField ι L k N x) p ^ 2
      ≤ (L : ℝ) ^ (4 * k) * ‖towerCoordProjectionCLM ι L k N x‖ ^ 2 := h
    _ ≤ (L : ℝ) ^ (4 * k) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQ 2) (by positivity)

theorem norm_towerTerminalCurl_le (k N : ℕ) [NeZero N] (hL : Odd L)
    (p : LatticePlaquette (ι → ZMod N) ι) :
    ‖towerTerminalCurl ι L k N p‖ ≤ towerCurlScale L ι k :=
  ContinuousLinearMap.opNorm_le_bound _ (towerCurlScale_pos k).le fun x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_towerTerminalCurl_le k N hL p x

/-! ### The terminal complement -/

/-- The tail of a Gaussian functional of norm at most `c`. -/
theorem stdGaussian_real_lt_abs_le_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ℓ : StrongDual ℝ E) {c : ℝ} (hc : 0 < c) (hℓ : ‖ℓ‖ ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | t < |ℓ x|} ≤ 2 * Real.exp (-t ^ 2 / (2 * c ^ 2)) := by
  rcases eq_or_lt_of_le (norm_nonneg ℓ) with h0 | h0
  · have hℓ0 : ℓ = 0 := norm_eq_zero.1 h0.symm
    have : {x : E | t < |ℓ x|} = ∅ := by
      ext x
      simp [hℓ0, not_lt.2 ht]
    rw [this, measureReal_empty]
    positivity
  refine (stdGaussian_real_lt_abs_le ℓ ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
  have hle : 2 * ‖ℓ‖ ^ 2 ≤ 2 * c ^ 2 := by nlinarith [norm_nonneg ℓ]
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hle

/-- **The terminal complement** ([TP1] Proposition 3.2, `m_*(χ_* = 0) ≤ ε₄`, in lattice units):
under the standard Gaussian of the tower coordinates, the terminal field has a plaquette of
curvature above `t` with probability at most `2 #P e^{-t²/(2 c_k²)}`. -/
theorem towerTerminal_complement_le (k N : ℕ) [NeZero N] (hL : Odd L) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (TowerCoord ι L N k))).real
        {x | ∃ p, t < |curl (Pi.single · 1) (towerTerminalField ι L k N x) p|} ≤
      Fintype.card (LatticePlaquette (ι → ZMod N) ι) *
        (2 * Real.exp (-t ^ 2 / (2 * towerCurlScale L ι k ^ 2))) := by
  have hset : {x : EuclideanSpace ℝ (TowerCoord ι L N k) |
      ∃ p, t < |curl (Pi.single · 1) (towerTerminalField ι L k N x) p|} =
      ⋃ p, {x | t < |towerTerminalCurl ι L k N p x|} := by
    ext x
    simp [towerTerminalCurl_apply]
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p _ ↦ stdGaussian_real_lt_abs_le_of_norm_le _
    (towerCurlScale_pos k) (norm_towerTerminalCurl_le k N hL p) ht

/-! ### The coordinates of a curvature field -/

variable (ι L) in
/-- **The tower coordinates of a curvature field** `T* F`. -/
def towerCoordOf (k N : ℕ) [NeZero N]
    (F : EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (torusSize L N k)) ι)) :
    EuclideanSpace ℝ (TowerCoord ι L N k) :=
  ContinuousLinearMap.adjoint (towerCurvature ι L k N) F

/-- **An exact curvature is the tower curvature of its coordinates**: `T T* F = F` on `F_N`. -/
theorem towerCurvature_towerCoordOf (k N : ℕ) [NeZero N] (hL : Odd L)
    {F : EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (torusSize L N k)) ι)}
    (hF : F ∈ exactCurvatureSpace ι (torusSize L N k)) :
    towerCurvature ι L k N (towerCoordOf ι L k N F) = F :=
  ContinuousLinearMap.apply_adjoint_apply_of_mem (T := towerCurvature ι L k N)
    (Q := towerCoordProjectionCLM ι L k N) (inner_towerCoordProjectionCLM k N hL)
    (norm_towerCurvature k N hL) (range_towerCurvature k N hL) hF

/-- **Functionals of the coordinates are pairings with the curvature**: `ℓ (T* F) = ⟪T ℓ^♯, F⟫`
with `‖T ℓ^♯‖ ≤ ‖ℓ‖` (`eq:term-tower-row-norms`). -/
theorem exists_apply_towerCoordOf_eq_inner (k N : ℕ) [NeZero N] (hL : Odd L)
    (ℓ : StrongDual ℝ (EuclideanSpace ℝ (TowerCoord ι L N k))) :
    ∃ g : EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (torusSize L N k)) ι), ‖g‖ ≤ ‖ℓ‖ ∧
      ∀ F, ℓ (towerCoordOf ι L k N F) = ⟪g, F⟫ := by
  let E := EuclideanSpace ℝ (TowerCoord ι L N k)
  set w : E := (InnerProductSpace.toDual ℝ E).symm ℓ with hw
  have hℓ : ∀ x : E, ℓ x = ⟪w, x⟫ := fun x ↦ by
    rw [← InnerProductSpace.toDual_apply_apply, hw, LinearIsometryEquiv.apply_symm_apply]
  have hnw : ‖w‖ = ‖ℓ‖ := by rw [hw, LinearIsometryEquiv.norm_map]
  refine ⟨towerCurvature ι L k N w, ?_, fun F ↦ ?_⟩
  · rw [norm_towerCurvature k N hL, ← hnw]
    exact (towerCoordProjectionCLM ι L k N).norm_apply_le_of_inner_apply_apply
      (inner_towerCoordProjectionCLM k N hL) w
  · rw [hℓ, towerCoordOf, ContinuousLinearMap.adjoint_inner_right]

/-- A coordinate of `T* F` is a pairing with a curvature field of norm at most one. -/
theorem exists_towerCoordOf_apply_eq_inner (k N : ℕ) [NeZero N] (hL : Odd L)
    (c : TowerCoord ι L N k) :
    ∃ g : EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (torusSize L N k)) ι), ‖g‖ ≤ 1 ∧
      ∀ F, (towerCoordOf ι L k N F) c = ⟪g, F⟫ := by
  obtain ⟨g, hg, h⟩ := exists_apply_towerCoordOf_eq_inner k N hL
    (EuclideanSpace.proj (𝕜 := ℝ) c)
  refine ⟨g, hg.trans ?_, fun F ↦ h F⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact PiLp.norm_apply_le x c

/-! ### The large-field complement under Gaussian domination -/

/-- **A pairing is sub-Gaussian under Gaussian domination on `F_N`**. -/
theorem measure_lt_abs_inner_le_of_lintegral_exp_le {M : ℕ} [NeZero M]
    {μ : Measure (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod M) ι))}
    (hGD : ∀ g, ∫⁻ F, ENNReal.ofReal (Real.exp ⟪g, F⟫) ∂μ ≤
      ENNReal.ofReal (Real.exp (‖(exactCurvatureSpace ι M).starProjection g‖ ^ 2 / 2)))
    {g : EuclideanSpace ℝ (LatticePlaquette (ι → ZMod M) ι)} {s : ℝ} (hs : 0 < s) (hg : ‖g‖ ≤ s)
    {a : ℝ} (ha : 0 ≤ a) :
    μ {F | a < |⟪g, F⟫|} ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * s ^ 2))) := by
  refine measure_lt_abs_le_of_lintegral_exp_le (continuous_const.inner continuous_id).measurable
    (pow_pos hs 2) (fun c ↦ ?_) ha
  have h := hGD (c • g)
  simp only [real_inner_smul_left] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hP := (exactCurvatureSpace ι M).norm_starProjection_apply_le (c • g)
  rw [norm_smul, Real.norm_eq_abs] at hP
  have h1 : ‖(exactCurvatureSpace ι M).starProjection (c • g)‖ ^ 2 ≤ (|c| * s) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hP.trans (mul_le_mul_of_nonneg_left hg (abs_nonneg c))) 2
  rw [mul_pow, sq_abs] at h1
  linarith

/-- **The large-field complement** ([TP1] Proposition 3.2, `μ̄(𝔊ᶜ) ≤ ε₃`, in lattice units): for a
law `μ` of the curvature with Gaussian domination on the exact curvatures, the probability that a
fluctuation coordinate of level `i` exceeds `qᵢ` or the terminal curvature exceeds `t` is at most
`∑_{i, l} 2 e^{-qᵢ²/2} + 2 #P e^{-t²/(2 c_k²)}`. -/
theorem tower_complement_le_of_lintegral_exp_le (k N : ℕ) [NeZero N] (hL : Odd L)
    {μ : Measure (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (torusSize L N k)) ι))}
    (hGD : ∀ g, ∫⁻ F, ENNReal.ofReal (Real.exp ⟪g, F⟫) ∂μ ≤
      ENNReal.ofReal (Real.exp
        (‖(exactCurvatureSpace ι (torusSize L N k)).starProjection g‖ ^ 2 / 2)))
    (q : Fin k → ℝ) (hq : ∀ i, 0 ≤ q i) {t : ℝ} (ht : 0 ≤ t) :
    μ {F | (∃ (i : Fin k) (l : LatticeLink (ι → ZMod (torusSize L N (i + 1))) ι),
          q i < |(towerCoordOf ι L k N F) (.inr ⟨i, l⟩)|) ∨
        ∃ p, t < |curl (Pi.single · 1) (towerTerminalField ι L k N (towerCoordOf ι L k N F)) p|} ≤
      ∑ i : Fin k, ∑ _l : LatticeLink (ι → ZMod (torusSize L N (i + 1))) ι,
          ENNReal.ofReal (2 * Real.exp (-q i ^ 2 / 2)) +
        Fintype.card (LatticePlaquette (ι → ZMod N) ι) *
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * towerCurlScale L ι k ^ 2))) := by
  have hset : {F : EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (torusSize L N k)) ι) |
      (∃ (i : Fin k) (l : LatticeLink (ι → ZMod (torusSize L N (i + 1))) ι),
          q i < |(towerCoordOf ι L k N F) (.inr ⟨i, l⟩)|) ∨
        ∃ p, t < |curl (Pi.single · 1) (towerTerminalField ι L k N (towerCoordOf ι L k N F)) p|} =
      (⋃ i : Fin k, ⋃ l : LatticeLink (ι → ZMod (torusSize L N (i + 1))) ι,
        {F | q i < |(towerCoordOf ι L k N F) (.inr ⟨i, l⟩)|}) ∪
      ⋃ p, {F | t < |towerTerminalCurl ι L k N p (towerCoordOf ι L k N F)|} := by
    ext F
    simp [towerTerminalCurl_apply]
  rw [hset]
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    obtain ⟨g, hg, hc⟩ := exists_towerCoordOf_apply_eq_inner k N hL (.inr ⟨i, l⟩)
    simp only [hc]
    have h := measure_lt_abs_inner_le_of_lintegral_exp_le hGD one_pos hg (hq i)
    simpa using h
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    obtain ⟨g, hg, hc⟩ := exists_apply_towerCoordOf_eq_inner k N hL (towerTerminalCurl ι L k N p)
    simp only [hc]
    exact measure_lt_abs_inner_le_of_lintegral_exp_le hGD (towerCurlScale_pos k)
      (hg.trans (norm_towerTerminalCurl_le k N hL p)) ht

/-! ### The coordinate law and the terminal law -/

/-- **`T* T = Q`**: the coordinates of a tower curvature are its projected coordinates. -/
theorem towerCoordOf_towerCurvature (k N : ℕ) [NeZero N] (hL : Odd L)
    (x : EuclideanSpace ℝ (TowerCoord ι L N k)) :
    towerCoordOf ι L k N (towerCurvature ι L k N x) = towerCoordProjectionCLM ι L k N x :=
  ContinuousLinearMap.adjoint_apply_eq_of_norm_eq (inner_towerCoordProjectionCLM k N hL)
    (norm_towerCurvature k N hL) x

theorem continuous_towerCoordOf (k N : ℕ) [NeZero N] : Continuous (towerCoordOf ι L k N) :=
  (ContinuousLinearMap.adjoint (towerCurvature ι L k N)).continuous

theorem continuous_towerTerminalField (k N : ℕ) [NeZero N] :
    Continuous (towerTerminalField ι L k N) :=
  continuous_const.matrix_mulVec (continuous_pi fun l ↦
    PiLp.continuous_apply 2 (fun _ : TowerCoord ι L N k ↦ ℝ) (Sum.inl l))

/-- **The coordinates of the curvature Gaussian** ([TP1] Proposition 3.1,
`eq:term-tower-Gaussian`, the push-forward `γ_N ↦ m_* ⊗ ∏ μ_I`): under `γ_N` the tower
coordinates `T* F` have the law of the projected standard Gaussian `Q x`, independent standard
Gaussians on the ranges of the terminal projection `P_*` and of the slice projections. -/
theorem map_stdGaussian_towerCoordOf (k N : ℕ) [NeZero N] (hL : Odd L) :
    (stdGaussian (exactCurvatureSpace ι (torusSize L N k))).map
        (fun F : exactCurvatureSpace ι (torusSize L N k) ↦ towerCoordOf ι L k N F) =
      (stdGaussian (EuclideanSpace ℝ (TowerCoord ι L N k))).map
        (towerCoordProjectionCLM ι L k N) := by
  have h1 : (fun F : exactCurvatureSpace ι (torusSize L N k) ↦ towerCoordOf ι L k N F) =
      towerCoordOf ι L k N ∘ (exactCurvatureSpace ι (torusSize L N k)).subtypeL := rfl
  rw [h1, ← Measure.map_map (continuous_towerCoordOf k N).measurable
      (exactCurvatureSpace ι _).subtypeL.continuous.measurable,
    ← map_stdGaussian_towerCurvature k N hL,
    Measure.map_map (continuous_towerCoordOf k N).measurable
      (towerCurvature ι L k N).continuous.measurable]
  congr 1
  funext x
  exact towerCoordOf_towerCurvature k N hL x

variable (ι L) in
/-- **The terminal law** `m_*` ([TP1] §3.1): the law of the terminal field `A_*(T* F)` under the
standard Gaussian `γ_N` of the exact curvatures. -/
def towerTerminalLaw (k N : ℕ) [NeZero N] : Measure (LatticeLink (ι → ZMod N) ι → ℝ) :=
  (stdGaussian (exactCurvatureSpace ι (torusSize L N k))).map
    fun F : exactCurvatureSpace ι (torusSize L N k) ↦
      towerTerminalField ι L k N (towerCoordOf ι L k N F)

/-- `m_*` is the law of `A_* = S_* ξ` under the standard Gaussian of the tower coordinates. -/
theorem towerTerminalLaw_eq (k N : ℕ) [NeZero N] (hL : Odd L) :
    towerTerminalLaw ι L k N =
      (stdGaussian (EuclideanSpace ℝ (TowerCoord ι L N k))).map (towerTerminalField ι L k N) := by
  have h1 : (fun F : exactCurvatureSpace ι (torusSize L N k) ↦
      towerTerminalField ι L k N (towerCoordOf ι L k N F)) =
      towerTerminalField ι L k N ∘
        fun F : exactCurvatureSpace ι (torusSize L N k) ↦ towerCoordOf ι L k N F := rfl
  have hm : Measurable fun F : exactCurvatureSpace ι (torusSize L N k) ↦
      towerCoordOf ι L k N F :=
    ((continuous_towerCoordOf k N).comp continuous_subtype_val).measurable
  rw [towerTerminalLaw, h1, ← Measure.map_map (continuous_towerTerminalField k N).measurable hm,
    map_stdGaussian_towerCoordOf k N hL,
    Measure.map_map (continuous_towerTerminalField k N).measurable
      (towerCoordProjectionCLM ι L k N).continuous.measurable]
  congr 1
  funext x
  exact towerTerminalField_towerCoordProjectionCLM k N x

/-- **The terminal complement under `m_*`** ([TP1] Proposition 3.2, `m_*(χ_* = 0) ≤ ε₄`): at the
threshold `c_k s` (the threshold `s` in [TP1] units), `m_*(∃ p, |curl A(p)| > c_k s) ≤
2 #P e^{-s²/2}`. -/
theorem towerTerminalLaw_complement_le (k N : ℕ) [NeZero N] (hL : Odd L) {s : ℝ} (hs : 0 ≤ s) :
    (towerTerminalLaw ι L k N).real
        {A | ∃ p, towerCurlScale L ι k * s < |curl (Pi.single · 1) A p|} ≤
      Fintype.card (LatticePlaquette (ι → ZMod N) ι) * (2 * Real.exp (-s ^ 2 / 2)) := by
  have hc := towerCurlScale_pos (L := L) (ι := ι) k
  have hcurl : Continuous (curl (ι := ι) (X := ι → ZMod N) (Pi.single · 1)) :=
    LinearMap.continuous_of_finiteDimensional _
  have hmeas : MeasurableSet {A : LatticeLink (ι → ZMod N) ι → ℝ |
      ∃ p, towerCurlScale L ι k * s < |curl (Pi.single · 1) A p|} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun p ↦ measurableSet_lt measurable_const
      ((continuous_apply p).comp hcurl).abs.measurable
  rw [towerTerminalLaw_eq k N hL, map_measureReal_apply
    (continuous_towerTerminalField k N).measurable hmeas]
  have h := towerTerminal_complement_le (ι := ι) k N hL (mul_nonneg hc.le hs)
  have he : -(towerCurlScale L ι k * s) ^ 2 / (2 * towerCurlScale L ι k ^ 2) = -s ^ 2 / 2 := by
    field_simp
  rw [he] at h
  exact h

/-! ### The [TP1] thresholds -/

/-- **The [TP1] fluctuation thresholds beat the link count** (`eq:term-complement-union`): with
`qᵢ = (v + (i + 1) log L / 2)^{p₀}`, `v ≥ 1`, `p₀ v^{p₀-1} ≥ 28`, `L ≥ 2` and `d = |ι| ≤ 6`, the
links of the unit tori `(ℤ/L^{i+1} N)^d` give `∑ᵢ #links · 2 e^{-qᵢ²/2} ≤ 2 d N^d e^{-v^{p₀}/2}`.
-/
theorem sum_card_mul_exp_towerThreshold_le (hL2 : 2 ≤ L) (hd : Fintype.card ι ≤ 6) (k N : ℕ)
    [NeZero N] {v : ℝ} (hv : 1 ≤ v) {p₀ : ℕ} (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) :
    ∑ i : Fin k, (Fintype.card (LatticeLink (ι → ZMod (torusSize L N (i + 1))) ι) : ℝ) *
        (2 * Real.exp (-((v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) ^ 2 / 2)) ≤
      2 * Fintype.card ι * N ^ Fintype.card ι * Real.exp (-v ^ p₀ / 2) := by
  set d := Fintype.card ι
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hlogL : Real.log 2 ≤ Real.log L := Real.log_le_log two_pos hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hvp : 1 ≤ v ^ p₀ := one_le_pow₀ hv
  have hterm : ∀ j : ℕ, (L : ℝ) ^ (d * (j + 1)) *
      Real.exp (-((v + ((j : ℝ) + 1) * Real.log L / 2) ^ p₀) ^ 2 / 2) ≤
      Real.exp (-v ^ p₀ / 2) * (1 / 2) ^ (j + 1) := by
    intro j
    set x := ((j : ℝ) + 1) * Real.log L / 2
    have hx : 0 ≤ x := by positivity
    set q := (v + x) ^ p₀
    have hq : v ^ p₀ + 28 * x ≤ q := by
      refine le_trans ?_ (pow_add_mul_le_add_pow (by linarith) (by linarith) p₀)
      nlinarith
    have hq1 : q ≤ q ^ 2 := by nlinarith
    have hLpow : (L : ℝ) ^ (d * (j + 1)) = Real.exp ((d * ((j : ℝ) + 1)) * Real.log L) := by
      rw [show (d : ℝ) * ((j : ℝ) + 1) = ((d * (j + 1) : ℕ) : ℝ) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    have h2pow : ((1 : ℝ) / 2) ^ (j + 1) = Real.exp (-(((j : ℝ) + 1) * Real.log 2)) := by
      rw [Real.exp_neg, show ((j : ℝ) + 1) * Real.log 2 = ((j + 1 : ℕ) : ℝ) * Real.log 2 by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
    rw [hLpow, h2pow, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hd' : (d : ℝ) ≤ 6 := by exact_mod_cast hd
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have h1 : (d : ℝ) * ((j : ℝ) + 1) * Real.log L ≤ 6 * ((j : ℝ) + 1) * Real.log L := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ L by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd' hj) this
    have h2 : ((j : ℝ) + 1) * Real.log 2 ≤ ((j : ℝ) + 1) * Real.log L :=
      mul_le_mul_of_nonneg_left hlogL hj
    simp only [x] at hq
    nlinarith
  have hcard : ∀ i : Fin k,
      (Fintype.card (LatticeLink (ι → ZMod (torusSize L N (i + 1))) ι) : ℝ) =
        d * N ^ d * (L : ℝ) ^ (d * ((i : ℕ) + 1)) := by
    intro i
    rw [Fintype.card_congr LatticeLink.equivProd, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, torusSize_eq]
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm (i + 1 : ℕ) d]
    ring
  calc ∑ i : Fin k, (Fintype.card (LatticeLink (ι → ZMod (torusSize L N (i + 1))) ι) : ℝ) *
        (2 * Real.exp (-((v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) ^ 2 / 2))
      ≤ ∑ i : Fin k, 2 * d * N ^ d * (Real.exp (-v ^ p₀ / 2) * (1 / 2) ^ ((i : ℕ) + 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hcard i]
        have := hterm i
        have hc : (0 : ℝ) ≤ 2 * d * N ^ d := by positivity
        calc (d : ℝ) * N ^ d * (L : ℝ) ^ (d * ((i : ℕ) + 1)) *
              (2 * Real.exp (-((v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) ^ 2 / 2))
            = 2 * d * N ^ d * ((L : ℝ) ^ (d * ((i : ℕ) + 1)) *
              Real.exp (-((v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) ^ 2 / 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this hc
    _ = 2 * d * N ^ d * Real.exp (-v ^ p₀ / 2) *
        ((1 / 2) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ ≤ 2 * d * N ^ d * Real.exp (-v ^ p₀ / 2) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := sum_geometric_two_le k
        linarith
    _ = _ := mul_one _

end LatticeGauge.Abelian
