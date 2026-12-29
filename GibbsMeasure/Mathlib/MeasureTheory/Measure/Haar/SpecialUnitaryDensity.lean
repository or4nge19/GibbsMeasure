/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.ExpJacobian
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.MatrixConjUnitary
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The density of Haar measure on `SU(n)` in exponential coordinates

For `SU(n)` with Lie algebra `i · tracelessSelfAdjoint n` (`U = exp (i X)`), in the exponential
chart of `Matrix.specialUnitaryGroup.eventually_exists_expChart`:

* `Matrix.specialUnitaryGroup.eventually_exists_expChart_withDensity`: every left and right
  invariant finite measure on `SU(n)` positive on open sets (the Haar probability) is
  `dμ (exp (i X)) = c |det j (X)| dX` on the ball of radius `r`, `0 < c < ∞`, for all small `r`,
  with `j (X) = Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X` the
  left-trivialised derivative of the exponential, `∫₀¹ e^{-t ad X} dt` (rs18 (12.1)).
* `Matrix.specialUnitaryGroup.exp_neg_card_sq_sub_one_mul_sq_div_twelve_le_det_expCoordDeriv`:
  **rs18 (12.2)** for `SU(n)`: if `2 ‖X‖ ≤ 1` (operator norm),
  `exp (-m (2 ‖X‖)² / 12) ≤ det j (X) ≤ 1`, `m = n² - 1 = dim 𝔰𝔲(n)`
  (`Matrix.finrank_tracelessSelfAdjoint`, from `Matrix.finrank_selfAdjoint`: the Hermitian
  matrices have real dimension `n²`, since `X ↦ i X` identifies them with the skew-Hermitian ones
  and `Mₙ(ℂ)` is their direct sum; the trace is a surjective real functional on them). The
  `Ad`-invariant inner product is the Hilbert–Schmidt one, `⟪X, Y⟫ = ℜ Tr (Xᴴ Y)`
  (`Matrix.toHilbertSchmidt`), in which
  `ad X` is skew (`Matrix.re_inner_toHilbertSchmidt_commutator`) with norm at most `2 ‖X‖`
  (`Matrix.norm_toHilbertSchmidt_mul_le`, `Matrix.norm_toHilbertSchmidt_mul_le'`).
* **The trace form on `𝔰𝔲(n)`**: `ℜ Tr X² = ‖X‖²_HS`
  (`Matrix.re_trace_mul_self_eq_norm_toHilbertSchmidt_sq`) dominates `c ‖X‖²` for some `c > 0`
  (`Matrix.exists_pos_mul_norm_sq_le_re_trace_mul_self`); the Gaussian `e^{-tr X² / 2}` of the
  normalised trace `tr = n⁻¹ Tr` and [CA]'s Lebesgue measure `dX` are in
  `GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.TracelessVolume`. The normaliser of Haar
  measure in exponential coordinates scales as `σ_n(μ, c ν) = c⁻¹ σ_n(μ, ν)`
  (`Matrix.specialUnitaryGroup.haarExpDensity_smul`, `log_toReal_haarExpDensity_smul`).
* The Lie algebra hypothesis of `Unitary.expCoordDeriv_eq_integral_exp_neg_smul`:
  `[i X, Y] = i (X Y - Y X)` is traceless self-adjoint for self-adjoint `X`, `Y`
  (`Matrix.I_smul_mul_sub_mul_I_smul_mem_tracelessSelfAdjoint`,
  `Matrix.specialUnitaryGroup.exists_tracelessToSelfAdjoint_eq_commutator`).
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory Complex
open scoped Real ENNReal Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

variable {n : Type*} [Fintype n]

section HilbertSchmidt

omit [Fintype n] in
theorem toHilbertSchmidt_sub (X Y : Matrix n n ℂ) :
    toHilbertSchmidt (X - Y) = toHilbertSchmidt X - toHilbertSchmidt Y := by
  ext p
  simp [toHilbertSchmidt]

/-- The Hilbert–Schmidt norm is invariant under the conjugate transpose. -/
theorem norm_toHilbertSchmidt_conjTranspose (X : Matrix n n ℂ) :
    ‖toHilbertSchmidt Xᴴ‖ = ‖toHilbertSchmidt X‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp [toHilbertSchmidt]

variable [DecidableEq n]

/-- **The Hilbert–Schmidt norm of a product** is at most the operator norm of the left factor
times the Hilbert–Schmidt norm of the right one. -/
theorem norm_toHilbertSchmidt_mul_le (X V : Matrix n n ℂ) :
    ‖toHilbertSchmidt (X * V)‖ ≤ ‖X‖ * ‖toHilbertSchmidt V‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h := sum_norm_mulVec_sq_le X (fun i ↦ V i k)
  simpa [toHilbertSchmidt, Matrix.mul_apply, mulVec, dotProduct] using h

/-- **The Hilbert–Schmidt norm of a product** is at most the Hilbert–Schmidt norm of the left
factor times the operator norm of the right one. -/
theorem norm_toHilbertSchmidt_mul_le' (V X : Matrix n n ℂ) :
    ‖toHilbertSchmidt (V * X)‖ ≤ ‖toHilbertSchmidt V‖ * ‖X‖ := by
  rw [← norm_toHilbertSchmidt_conjTranspose, conjTranspose_mul, mul_comm,
    ← l2_opNorm_conjTranspose X, ← norm_toHilbertSchmidt_conjTranspose V]
  exact norm_toHilbertSchmidt_mul_le _ _

end HilbertSchmidt

variable [DecidableEq n]

omit [DecidableEq n] in
/-- **`𝔰𝔲(n)` is closed under the bracket**: `[i X, Y] = i (X Y - Y X)` is traceless and
self-adjoint for self-adjoint `X`, `Y`. -/
theorem I_smul_mul_sub_mul_I_smul_mem_tracelessSelfAdjoint {X Y : Matrix n n ℂ}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    (I • X) * Y - Y * (I • X) ∈ tracelessSelfAdjoint n := by
  refine ⟨?_, by rw [trace_sub, trace_mul_comm, sub_self]⟩
  rw [IsSelfAdjoint, star_sub, star_mul, star_mul, star_smul, hX.star_eq, hY.star_eq,
    Complex.star_def, conj_I, neg_smul, mul_neg, neg_mul]
  abel

omit [DecidableEq n] in
/-- **`ad X` is skew for the Hilbert–Schmidt inner product**: for self-adjoint `X`, `V`, `W`,
`ℜ ⟪[i X, V], W⟫ = -ℜ ⟪V, [i X, W]⟫`. -/
theorem re_inner_toHilbertSchmidt_commutator {X V W : Matrix n n ℂ} (hX : IsSelfAdjoint X)
    (hV : IsSelfAdjoint V) :
    (inner ℂ (toHilbertSchmidt ((I • X) * V - V * (I • X))) (toHilbertSchmidt W)).re =
      -(inner ℂ (toHilbertSchmidt V) (toHilbertSchmidt ((I • X) * W - W * (I • X)))).re := by
  rw [inner_toHilbertSchmidt, inner_toHilbertSchmidt, ← Complex.neg_re]
  congr 1
  have hXc : Xᴴ = X := hX
  have hVc : Vᴴ = V := hV
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_smul, hXc, hVc,
    Complex.star_def, conj_I]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, neg_smul,
    Matrix.mul_neg, Matrix.neg_mul, trace_sub, trace_neg, trace_smul, smul_eq_mul,
    Matrix.mul_assoc]
  have hc : (X * (V * W)).trace = (V * (W * X)).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc]
  rw [hc]
  ring

section Dimension

omit [DecidableEq n] in
/-- **The real dimension of the self-adjoint `n × n` complex matrices** is `n²`: `X ↦ i X`
identifies them with the skew-adjoint ones, and `Mₙ(ℂ)`, of real dimension `2 n²`, is the direct
sum of the two. -/
theorem finrank_selfAdjoint :
    Module.finrank ℝ (selfAdjoint (Matrix n n ℂ)) = Fintype.card n ^ 2 := by
  have hinj : Function.Injective (skewAdjoint.negISMul (A := Matrix n n ℂ)) := fun a b h ↦ by
    have := congrArg (fun s : selfAdjoint (Matrix n n ℂ) ↦ I • (s : Matrix n n ℂ)) h
    simp only [skewAdjoint.I_smul_neg_I] at this
    exact Subtype.ext this
  have hsurj : Function.Surjective (skewAdjoint.negISMul (A := Matrix n n ℂ)) := fun s ↦
    ⟨⟨I • (s : Matrix n n ℂ), Complex.I_smul_mem_skewAdjoint_iff_isSelfAdjoint.2 s.2⟩,
      Subtype.ext <| by simp [smul_smul]⟩
  let e := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  have : Module.Finite ℝ (selfAdjoint (Matrix n n ℂ)) :=
    FiniteDimensional.finiteDimensional_submodule (selfAdjoint.submodule ℝ (Matrix n n ℂ))
  have : Module.Finite ℝ (skewAdjoint (Matrix n n ℂ)) := Module.Finite.equiv e.symm
  have h := (StarModule.decomposeProdAdjoint ℝ (Matrix n n ℂ)).finrank_eq
  rw [Module.finrank_prod, e.finrank_eq, Module.finrank_matrix,
    Complex.finrank_real_complex] at h
  rw [sq]
  generalize Fintype.card n * Fintype.card n = c at h
  omega

omit [DecidableEq n] in
/-- **The dimension of `𝔰𝔲(n)`**: the traceless self-adjoint `n × n` matrices have real
dimension `n² - 1`, the kernel of the surjective functional `X ↦ ℜ tr X` on the self-adjoint
matrices. -/
theorem finrank_tracelessSelfAdjoint :
    Module.finrank ℝ (tracelessSelfAdjoint n) = Fintype.card n ^ 2 - 1 := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · have : Subsingleton (tracelessSelfAdjoint n) :=
      ⟨fun X Y ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero]
    norm_num
  let τ : selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ := Complex.reLm.comp
    ((traceLinearMap n ℝ ℂ).comp (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype)
  have hτ (X : selfAdjoint (Matrix n n ℂ)) : τ X = (X : Matrix n n ℂ).trace.re := rfl
  have hsurj : Function.Surjective τ := fun t ↦
    ⟨⟨(t / Fintype.card n) • (1 : Matrix n n ℂ), (IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)⟩,
      by rw [hτ]; simp [trace_one]⟩
  have hrange : LinearMap.range (tracelessToSelfAdjoint n).toLinearMap = LinearMap.ker τ := by
    ext X
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨Y, rfl⟩
      rw [hτ, LinearIsometry.coe_toLinearMap, coe_tracelessToSelfAdjoint, Y.2.2, Complex.zero_re]
    · intro h
      have htr : (X : Matrix n n ℂ).trace = 0 := by
        rw [← IsHermitian.ofReal_re_trace X.2, ← hτ, h, Complex.ofReal_zero]
      exact ⟨tracelessPart n X, tracelessToSelfAdjoint_tracelessPart_of_trace_eq_zero htr⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker τ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, finrank_selfAdjoint,
    ← hrange, LinearMap.finrank_range_of_inj (tracelessToSelfAdjoint n).injective] at h1
  omega

end Dimension

section Gaussian

omit [DecidableEq n] in
/-- **`Tr X²` is the Hilbert–Schmidt square** of a traceless Hermitian matrix:
`ℜ Tr (X X) = ‖X‖²_HS = ∑ |X_ij|²` (`toHilbertSchmidt`). -/
theorem re_trace_mul_self_eq_norm_toHilbertSchmidt_sq (X : tracelessSelfAdjoint n) :
    ((X : Matrix n n ℂ) * X).trace.re = ‖toHilbertSchmidt (X : Matrix n n ℂ)‖ ^ 2 := by
  have hX : (X : Matrix n n ℂ)ᴴ = X := X.2.1
  rw [@norm_sq_eq_re_inner ℂ, inner_toHilbertSchmidt, hX]
  rfl

/-- **`Tr X²` dominates the square of the norm** on the traceless Hermitian matrices: there is
`c > 0` with `c ‖X‖² ≤ ℜ Tr (X X)`, since `X ↦ (X_ij)` is injective and the space is
finite-dimensional. -/
theorem exists_pos_mul_norm_sq_le_re_trace_mul_self :
    ∃ c > 0, ∀ X : tracelessSelfAdjoint n, c * ‖X‖ ^ 2 ≤ ((X : Matrix n n ℂ) * X).trace.re := by
  let T : tracelessSelfAdjoint n →ₗ[ℝ] EuclideanSpace ℂ (n × n) :=
    { toFun := fun X ↦ toHilbertSchmidt (X : Matrix n n ℂ)
      map_add' := fun X Y ↦ toHilbertSchmidt_add (X : Matrix n n ℂ) Y
      map_smul' := fun r X ↦ by
        ext p
        simp [toHilbertSchmidt] }
  have hker : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun X hX ↦ Subtype.ext ?_
    have h := congrArg ofHilbertSchmidt hX
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, ofHilbertSchmidt_toHilbertSchmidt] at h
    rw [h]
    ext i j
    rfl
  obtain ⟨K, hK, hT⟩ := T.exists_antilipschitzWith hker
  refine ⟨((K : ℝ) ^ 2)⁻¹, by positivity, fun X ↦ ?_⟩
  have h := hT.le_mul_dist X 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h
  rw [re_trace_mul_self_eq_norm_toHilbertSchmidt_sq, inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end Gaussian

namespace specialUnitaryGroup

/-- **The Lie algebra hypothesis for `SU(n)`**: `[i X, Y]` is in `tracelessSelfAdjoint n`. -/
theorem exists_tracelessToSelfAdjoint_eq_commutator (x y : tracelessSelfAdjoint n) :
    ∃ z : tracelessSelfAdjoint n, (tracelessToSelfAdjoint n z : Matrix n n ℂ) =
      Unitary.expCoordGen (tracelessToSelfAdjoint n) x * (tracelessToSelfAdjoint n y : _) -
        (tracelessToSelfAdjoint n y : Matrix n n ℂ) *
          Unitary.expCoordGen (tracelessToSelfAdjoint n) x :=
  ⟨⟨_, I_smul_mul_sub_mul_I_smul_mem_tracelessSelfAdjoint x.2.1 y.2.1⟩, rfl⟩

variable [Nonempty n]

/-- **The Haar Jacobian bound on `SU(n)`** (rs18 (12.2)): if `2 ‖X‖ ≤ 1` (operator norm), the
density `j (X) = det (expCoordDeriv X)` of Haar measure in exponential coordinates satisfies
`exp (-m (2 ‖X‖)² / 12) ≤ j (X) ≤ 1`, `m = n² - 1 = dim 𝔰𝔲(n)`. -/
theorem exp_neg_card_sq_sub_one_mul_sq_div_twelve_le_det_expCoordDeriv
    {x : tracelessSelfAdjoint n} (hx : 2 * ‖x‖ ≤ 1) :
    Real.exp (-((Fintype.card n ^ 2 - 1 : ℕ) * (2 * ‖x‖) ^ 2) / 12) ≤
        (Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) x).det ∧
      (Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) x).det ≤ 1 := by
  rw [← finrank_tracelessSelfAdjoint]
  let ψ : tracelessSelfAdjoint n →ₗ[ℝ] EuclideanSpace ℂ (n × n) :=
    { toFun X := toHilbertSchmidt (X : Matrix n n ℂ)
      map_add' X Y := toHilbertSchmidt_add _ _
      map_smul' c X := by
        rw [Submodule.coe_smul, ← Complex.coe_smul, toHilbertSchmidt_smul, RingHom.id_apply,
          Complex.coe_smul] }
  have hψ : Function.Injective ψ := fun X Y h ↦ Subtype.ext <| by
    simpa [ψ] using congrArg ofHilbertSchmidt h
  have had (v : tracelessSelfAdjoint n) : ψ (Unitary.expCoordAd (tracelessToSelfAdjoint n)
      (tracelessPart n) x v) = toHilbertSchmidt ((I • (x : Matrix n n ℂ)) * (v : Matrix n n ℂ) -
        (v : Matrix n n ℂ) * (I • (x : Matrix n n ℂ))) := by
    change toHilbertSchmidt ((tracelessToSelfAdjoint n (Unitary.expCoordAd
      (tracelessToSelfAdjoint n) (tracelessPart n) x v) : selfAdjoint (Matrix n n ℂ)) :
        Matrix n n ℂ) = _
    exact congrArg toHilbertSchmidt (Unitary.coe_expCoordAd_apply (tracelessToSelfAdjoint n)
      (tracelessPart n) tracelessPart_tracelessToSelfAdjoint
      exists_tracelessToSelfAdjoint_eq_commutator x v)
  refine Unitary.exp_neg_finrank_mul_sq_div_twelve_le_det_expCoordDeriv
    (tracelessToSelfAdjoint n) (tracelessPart n)
    tracelessPart_tracelessToSelfAdjoint exists_tracelessToSelfAdjoint_eq_commutator hψ
    (fun v w ↦ ?_) (by positivity) (fun v ↦ ?_) hx
  · have hre (a b : EuclideanSpace ℂ (n × n)) : ⟪a, b⟫_ℝ = (inner ℂ a b).re := by
      simp [PiLp.inner_apply, Complex.re_sum, real_inner_eq_re_inner]
    rw [hre, hre, had, had]
    exact re_inner_toHilbertSchmidt_commutator x.2.1 v.2.1
  · rw [had, toHilbertSchmidt_sub]
    have h1 := norm_toHilbertSchmidt_mul_le (I • (x : Matrix n n ℂ)) (v : Matrix n n ℂ)
    have h2 := norm_toHilbertSchmidt_mul_le' (v : Matrix n n ℂ) (I • (x : Matrix n n ℂ))
    rw [norm_smul, norm_I, one_mul] at h1 h2
    have hv : ‖toHilbertSchmidt (v : Matrix n n ℂ)‖ = ‖ψ v‖ := rfl
    have hxn : ‖(x : Matrix n n ℂ)‖ = ‖x‖ := rfl
    calc _ ≤ ‖toHilbertSchmidt ((I • (x : Matrix n n ℂ)) * (v : Matrix n n ℂ))‖ +
          ‖toHilbertSchmidt ((v : Matrix n n ℂ) * (I • (x : Matrix n n ℂ)))‖ := norm_sub_le _ _
      _ ≤ _ := by rw [← hv, ← hxn]; linarith

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  [MeasurableSpace (tracelessSelfAdjoint n)] [BorelSpace (tracelessSelfAdjoint n)]

/-- **Haar measure on `SU(n)` in exponential coordinates**: for all small `r`, in the exponential
chart `U ↦ arg U`, `X ↦ exp (i X)` between the special unitary matrices within `2` of `1` with
argument of norm `< r` and the ball of radius `r`, every left and right invariant finite measure
`μ` on `SU(n)` positive on open sets (the Haar probability) is `c |det j (X)| dX`, `0 < c < ∞`,
with
`j (X) = Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X`
(`= ∫₀¹ e^{-t ad X} dt`, bounded by
`exp_neg_card_sq_sub_one_mul_sq_div_twelve_le_det_expCoordDeriv`). -/
theorem eventually_exists_expChart_withDensity (μ : Measure (specialUnitaryGroup n ℂ))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure (tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ e : OpenPartialHomeomorph (specialUnitaryGroup n ℂ)
        (tracelessSelfAdjoint n),
      e.source = {U : specialUnitaryGroup n ℂ | ‖(U : Matrix n n ℂ) - 1‖ < 2 ∧
        ‖Unitary.argSelfAdjoint (toUnitary U)‖ < r} ∧
      e.target = ball 0 r ∧
      (∀ U ∈ e.source, (e U : Matrix n n ℂ) = Unitary.argSelfAdjoint (toUnitary U)) ∧
      (∀ X, ((e.symm X : specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        NormedSpace.exp (I • (X : Matrix n n ℂ))) ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
        (μ.restrict e.source).map e = c • (ν.restrict (ball 0 r)).withDensity
        fun X ↦ ENNReal.ofReal
          |(Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X).det| := by
  obtain ⟨r₀, hr₀, harg⟩ := exists_tracelessToSelfAdjoint_tracelessPart_argSelfAdjoint (n := n)
  filter_upwards [Unitary.eventually_map_restrict_subgroupExpChart_eq_smul_withDensity
    (A := Matrix n n ℂ) (G := specialUnitaryGroup n ℂ) (tracelessToSelfAdjoint n)
    (tracelessPart n) toUnitary isEmbedding_toUnitary tracelessPart_tracelessToSelfAdjoint
    expUnitary_mem_range_toUnitary μ ν,
    Ioc_mem_nhdsGT (lt_min Real.pi_pos hr₀)] with r h hr
  obtain ⟨-, hr⟩ := Set.mem_Ioc.1 hr
  have hrπ : r ≤ π := hr.trans (min_le_left _ _)
  have hr₀' : r ≤ r₀ := hr.trans (min_le_right _ _)
  have hr' := fun (g : specialUnitaryGroup n ℂ) (hg : ‖(g : Matrix n n ℂ) - 1‖ < r) ↦
    harg g (hg.trans_le hr₀')
  refine ⟨Unitary.subgroupExpChart (A := Matrix n n ℂ) (G := specialUnitaryGroup n ℂ) toUnitary
    (tracelessToSelfAdjoint n) (tracelessPart n) isEmbedding_toUnitary
    tracelessPart_tracelessToSelfAdjoint expUnitary_mem_range_toUnitary hrπ hr', rfl, rfl,
    fun U hU ↦ ?_, fun X ↦ ?_, h hrπ hr'⟩
  · exact congrArg Subtype.val
      (Unitary.apply_subgroupExpChart_of_mem_source (A := Matrix n n ℂ)
        (G := specialUnitaryGroup n ℂ) toUnitary (tracelessToSelfAdjoint n) (tracelessPart n)
        isEmbedding_toUnitary tracelessPart_tracelessToSelfAdjoint expUnitary_mem_range_toUnitary
        hrπ hr' hU)
  · have := congrArg (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ))
      (Unitary.expLift_spec (A := Matrix n n ℂ) (G := specialUnitaryGroup n ℂ) toUnitary
        (tracelessToSelfAdjoint n) expUnitary_mem_range_toUnitary X)
    rw [selfAdjoint.expUnitary_coe] at this
    exact this

/-- **Haar measure of an exponential ball** in a chart of
`eventually_exists_expChart_withDensity` with constant `c ≠ 0`: for `0 < ρ ≤ r`,
`μ (exp (i B_ρ)) = c ∫_{B_ρ} |det j| dν`, and this integral is positive and finite. -/
theorem measure_image_expTracelessPart_ball_eq {μ : Measure (specialUnitaryGroup n ℂ)}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {ν : Measure (tracelessSelfAdjoint n)} {r ρ : ℝ}
    {e : OpenPartialHomeomorph (specialUnitaryGroup n ℂ) (tracelessSelfAdjoint n)}
    (htgt : e.target = ball 0 r)
    (hsymm : ∀ X, ((e.symm X : specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      NormedSpace.exp (I • (X : Matrix n n ℂ)))
    {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hmap : (μ.restrict e.source).map e = c • (ν.restrict (ball 0 r)).withDensity fun X ↦
      ENNReal.ofReal |(Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X).det|)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    μ ((fun X ↦ expTracelessPart (tracelessToSelfAdjoint n X)) '' ball 0 ρ) =
        c * ∫⁻ X in ball 0 ρ, ENNReal.ofReal
          |(Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X).det| ∂ν ∧
      (∫⁻ X in ball 0 ρ, ENNReal.ofReal
          |(Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X).det| ∂ν) ≠ 0 ∧
      (∫⁻ X in ball 0 ρ, ENNReal.ofReal
          |(Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X).det| ∂ν) ≠ ∞ := by
  have hsub : ball (0 : tracelessSelfAdjoint n) ρ ⊆ e.target := htgt ▸ ball_subset_ball hρr
  have himg : (fun X ↦ expTracelessPart (tracelessToSelfAdjoint n X)) '' ball 0 ρ =
      e.symm '' ball 0 ρ := by
    refine image_congr fun X _ ↦ Subtype.ext ?_
    rw [hsymm, coe_expTracelessPart, tracelessPart_tracelessToSelfAdjoint]
  have hμ : μ (e.symm '' ball 0 ρ) = c * ∫⁻ X in ball 0 ρ, ENNReal.ofReal
      |(Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X).det| ∂ν := by
    rw [e.symm_image_eq_source_inter_preimage hsub,
      ← OpenPartialHomeomorph.map_restrict_source_apply μ e measurableSet_ball, hmap,
      Measure.smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 (ball_subset_ball hρr)]
  have hpos : μ (e.symm '' ball 0 ρ) ≠ 0 :=
    (e.symm.isOpen_image_of_subset_source isOpen_ball hsub).measure_ne_zero μ
      ⟨_, mem_image_of_mem _ (mem_ball_self hρ)⟩
  have hfin : μ (e.symm '' ball 0 ρ) ≠ ∞ := measure_ne_top μ _
  rw [himg]
  exact ⟨hμ, fun h ↦ hpos (by rw [hμ, h, mul_zero]),
    fun h ↦ hfin (by rw [hμ, h, ENNReal.mul_top hc0])⟩

/-- **The Haar density normaliser `σ_n` of `SU(n)` in exponential coordinates** (the `σ_n` of
rs20 (R8.22)): for a measure `μ` on `SU(n)` and a measure `ν` on the coordinates `X`
(`U = exp (i X)`), the limit as `r → 0⁺` of `μ (exp (i B_r)) / ∫_{B_r} |det j (X)| dν(X)`. For a
Haar probability `μ` and an additive Haar measure `ν` the ratio is constant for small `r`,
`0 < σ_n < ∞`, and `dμ (exp (i X)) = σ_n |det j (X)| dν(X)` near `0`
(`eventually_expChart_withDensity_haarExpDensity`). It depends on the normalisation of `ν`:
`σ_n(μ, c ν) = c⁻¹ σ_n(μ, ν)` (`haarExpDensity_smul`). -/
noncomputable def haarExpDensity (μ : Measure (specialUnitaryGroup n ℂ))
    (ν : Measure (tracelessSelfAdjoint n)) : ℝ≥0∞ :=
  limUnder (𝓝[>] (0 : ℝ)) fun r ↦
    μ ((fun X ↦ expTracelessPart (tracelessToSelfAdjoint n X)) '' ball 0 r) /
      ∫⁻ X in ball 0 r, ENNReal.ofReal
        |(Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X).det| ∂ν

/-- **Haar measure on `SU(n)` in exponential coordinates, with the normaliser `σ_n`**
(`haarExpDensity`): `0 < σ_n < ∞`, and for all small `r`, in the exponential chart of
`eventually_exists_expChart_withDensity`, `dμ (exp (i X)) = σ_n |det j (X)| dν(X)` on the ball of
radius `r`. -/
theorem eventually_expChart_withDensity_haarExpDensity (μ : Measure (specialUnitaryGroup n ℂ))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure (tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] :
    haarExpDensity μ ν ≠ 0 ∧ haarExpDensity μ ν ≠ ∞ ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ e : OpenPartialHomeomorph (specialUnitaryGroup n ℂ)
        (tracelessSelfAdjoint n),
      e.source = {U : specialUnitaryGroup n ℂ | ‖(U : Matrix n n ℂ) - 1‖ < 2 ∧
        ‖Unitary.argSelfAdjoint (toUnitary U)‖ < r} ∧
      e.target = ball 0 r ∧
      (∀ U ∈ e.source, (e U : Matrix n n ℂ) = Unitary.argSelfAdjoint (toUnitary U)) ∧
      (∀ X, ((e.symm X : specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        NormedSpace.exp (I • (X : Matrix n n ℂ))) ∧
      (μ.restrict e.source).map e = haarExpDensity μ ν • (ν.restrict (ball 0 r)).withDensity
        fun X ↦ ENNReal.ofReal
          |(Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X).det| := by
  obtain ⟨r₁, ⟨e₁, -, htgt₁, -, hsymm₁, c₁, hc0₁, hctop₁, hmap₁⟩, hr₁⟩ :=
    ((eventually_exists_expChart_withDensity μ ν).and self_mem_nhdsWithin).exists
  have hlim : haarExpDensity μ ν = c₁ := by
    refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [Ioc_mem_nhdsGT hr₁] with ρ hρ
    obtain ⟨h1, h2, h3⟩ :=
      measure_image_expTracelessPart_ball_eq htgt₁ hsymm₁ hc0₁ hmap₁ hρ.1 hρ.2
    rw [h1, ENNReal.mul_div_cancel_right h2 h3]
  refine ⟨hlim ▸ hc0₁, hlim ▸ hctop₁, ?_⟩
  filter_upwards [eventually_exists_expChart_withDensity μ ν, Ioc_mem_nhdsGT hr₁] with r
    ⟨e, hsrc, htgt, he, hsymm, c, hc0, _, hmap⟩ hr
  refine ⟨e, hsrc, htgt, he, hsymm, ?_⟩
  obtain ⟨h1, h2, h3⟩ := measure_image_expTracelessPart_ball_eq htgt hsymm hc0 hmap hr.1 le_rfl
  obtain ⟨h1', -, -⟩ :=
    measure_image_expTracelessPart_ball_eq htgt₁ hsymm₁ hc0₁ hmap₁ hr.1 hr.2
  rw [hmap, hlim, (ENNReal.mul_left_inj h2 h3).1 (h1.symm.trans h1')]

/-- **The normaliser `σ_n` scales inversely with the coordinate measure**:
`σ_n(μ, c ν) = c⁻¹ σ_n(μ, ν)` for every `c`. -/
theorem haarExpDensity_smul (μ : Measure (specialUnitaryGroup n ℂ))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure (tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] (c : ℝ≥0∞) :
    haarExpDensity μ (c • ν) = c⁻¹ * haarExpDensity μ ν := by
  obtain ⟨hσ0, -, h⟩ := eventually_expChart_withDensity_haarExpDensity μ ν
  refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [h, self_mem_nhdsWithin] with r ⟨e, _, htgt, _, hsymm, hmap⟩ hr
  obtain ⟨h1, h2, h3⟩ := measure_image_expTracelessPart_ball_eq htgt hsymm hσ0 hmap
    (Set.mem_Ioi.1 hr) le_rfl
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, h1,
    ENNReal.mul_div_mul_right _ _ h2 h3, div_eq_mul_inv, mul_comm]

/-- **The logarithm of `σ_n` under a change of the coordinate measure**: for `0 < c < ∞`,
`log σ_n(μ, c ν) = log σ_n(μ, ν) - log c`. -/
theorem log_toReal_haarExpDensity_smul (μ : Measure (specialUnitaryGroup n ℂ))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure (tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ∞) :
    Real.log (haarExpDensity μ (c • ν)).toReal =
      Real.log (haarExpDensity μ ν).toReal - Real.log c.toReal := by
  obtain ⟨hσ0, hσt, -⟩ := eventually_expChart_withDensity_haarExpDensity μ ν
  rw [haarExpDensity_smul μ ν c, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Real.log_mul (inv_ne_zero (ENNReal.toReal_pos hc0 hct).ne')
      (ENNReal.toReal_pos hσ0 hσt).ne', Real.log_inv]
  ring

end specialUnitaryGroup

end Matrix
