/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary

/-!
# The background field for `SU(n)`

T. Bałaban, CMP 102 (1985), Theorem 1 and Proposition 9, for the gauge group `SU(n)`: the
statement `exists_backgroundField_matrix` of `U(n)` with traceless constraint values. On the
torus `(ℤ/LN)^ι`, one averaging step, `A = M_n(ℂ)` with the `L²` operator norm, `τ = Tr`, and the
axial gauge of an ordering `o` of all the directions.

**Objects.** The traceless fields (`tracelessFields`) and the traceless projection
`w ↦ w - (tr w / n) 1` (`tracelessProj`, the identity on the traceless fields,
`tracelessProj_of_mem`); the traceless axial fields `E` (`tracelessAxialFields`, the axial fields
with traceless values) and the traceless coarse fields `F`. The `SU(n)` problem on `E → F`: the
objective is the holomorphic Wilson action of `Tr` on `E` (`tracelessAxialWilson`, the
restriction of `axialWilson`), the constraint the traceless projection of `G Z` for a coarse
constraint `G` (`tracelessAxialConstraint G`; here `G = coarseLogC`, `-i log M(exp (i Z))`; the
constraint (0.12) in `BackgroundField/BarycentricConstraint.lean`). The constrained critical
points continue analytically from the flat field for every `G` vanishing and analytic at `0` with
linearisation `linearAverageC` (`exists_tracelessAxial_constrainedCritical`).

**Near the flat field the constraint maps traceless fields to traceless fields**
(`eventually_coarseLogC_mem_tracelessFields`), so there the projected constraint is
`-i log M(exp (i Z))` itself. For traceless `Z` the transports of `exp (i Z)` have determinant `1`
(`det_pathHolonomy_expField`, by `Matrix.det_exp`); the local logarithm of a matrix of
determinant `1` near `1` is traceless (`eventually_trace_localLog_eq_zero`:
`exp (tr log a) = det a = 1` with `tr log a` small); so the analytic generator
`∑ₜ wₜ log U(loopₜ)` is traceless (`eventually_trace_averageLogC`), the analytic average has
determinant `1` (`eventually_det_blockAverageC`), and its logarithm is traceless.

**The hypotheses of the implicit function theorem at `0`.** Analyticity
(`analyticAt_tracelessAxialWilson`, `analyticAt_tracelessAxialConstraint_zero`); the flat field
is critical (`fderiv_tracelessAxialWilson_zero`); the linearised constraint is the traceless
projection of the linearised block average `Q` (`fderiv_tracelessAxialConstraint_zero_apply`),
onto `F` since the face field of a traceless `B` is a traceless axial field with `Q` equal to
`B` (`surjective_fderiv_tracelessAxialConstraint_zero`, `faceFieldC_mem_tracelessFields`); the
Hessian is the restriction of the Hessian of `axialWilson`
(`fderiv_fderiv_tracelessAxialWilson_zero_apply_apply`, by
`fderiv_fderiv_comp_continuousLinearMap_apply`), nondegenerate on the kernel
(`tracelessAxial_nondegenerate`: `Q` maps traceless fields to traceless fields,
`linearAverageC_mem_tracelessFields`, so the kernel is that of `Q` on `E`; test against `Z⋆`,
traceless since `tr Z⋆ = conj (tr Z)`; then `eq_zero_of_curlC_eq_zero`). Hence the chart
`exists_tracelessAxial_constrainedCritical` (`AnalyticAt.exists_constrainedCritical`).

**Real data.** The adjoint preserves `E` and `F` (`tracelessAxialStar`, `tracelessStar`) and
commutes with the traceless projection (`tracelessProj_fieldStar`); the objective is real
(`tracelessAxialWilson_tracelessAxialStar`) and the constraint equivariant near `0`
(`eventually_tracelessAxialConstraint_tracelessAxialStar`), so by uniqueness Hermitian traceless
data give a Hermitian background field with real multiplier
(`eventually_tracelessAxialStar_backgroundField`, `tracelessConjDual`). A traceless Hermitian
field gives the special unitary field `exp (i Z)` (`specialUnitaryField`); near the flat field
the generator of its double-contour average is traceless
(`eventually_trace_blockAverageGenerator_unitaryField`), so the carrier's block-averaging map of
`SU(n)` sends it to `exp (i b)` when `-i log M(exp (i Z)) = b`
(`eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField`, from
`toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero` and
`eventually_torusBlockAverageMap_unitaryField`).

**Theorem** (`exists_backgroundField_specialUnitary`). There is `ψ = (Z, λ) : F → E × F⋆`,
analytic at `0` with `ψ 0 = (0, 0)`, such that for traceless coarse data `b` near `0` the field
`Z b` is a critical point of the holomorphic Wilson action on `E` on the constraint set, with
multiplier `λ b`, and `-i log M(exp (i Z b)) = b`; near `(0, 0, 0)` these are the only
constrained critical points; `Z b = O(b)`; for Hermitian traceless `b` the field `Z b` is
Hermitian, `λ b` is real, and the special unitary field `U = exp (i Z b)` has block average
`exp (i b)` under the block-averaging maps of `U(n)` (`torusBlockAverageMap`) and of `SU(n)`
(`torusSpecialUnitaryBlockAverageMap`).

**Differences from the `U(n)` statement.** The data and the multiplier live on the traceless
coarse fields and the background field among the traceless axial fields; the constraint is the
projected one, equal to `-i log M(exp (i Z))` near `0` (a clause of the theorem). Covariance under
constant gauge transformations is not proved here. The differences (1)–(5) from the quoted
statement listed in `GibbsMeasure.Model.LatticeGauge.BackgroundField` remain.
-/

@[expose] public section

open Complex Filter Topology NormedSpace ComplexConjugate
open scoped Matrix.Norms.L2Operator

/-! ### General: the second derivative of a precomposition with a linear map -/

section CompLinear

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The second derivative of a precomposition with a continuous linear map**:
`(f ∘ ι)″(x) h k = f″(ι x) (ι h) (ι k)`, for `f` differentiable near `ι x` with `f′`
differentiable at `ι x`. -/
theorem fderiv_fderiv_comp_continuousLinearMap_apply {f : F → G} (ι : E →L[𝕜] F) {x : E}
    (hf : ∀ᶠ y in 𝓝 (ι x), DifferentiableAt 𝕜 f y)
    (hf' : DifferentiableAt 𝕜 (fderiv 𝕜 f) (ι x)) (h k : E) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ ι)) x h k = fderiv 𝕜 (fderiv 𝕜 f) (ι x) (ι h) (ι k) := by
  set R := (ContinuousLinearMap.compL 𝕜 E F G).flip ι
  have heq : fderiv 𝕜 (f ∘ ι) =ᶠ[𝓝 x] fun y ↦ R (fderiv 𝕜 f (ι y)) := by
    filter_upwards [(ι.continuous.tendsto x).eventually hf] with y hy
    rw [fderiv_comp y hy ι.differentiableAt, ι.fderiv]
    rfl
  have hd : HasFDerivAt (fun y ↦ R (fderiv 𝕜 f (ι y))) (R ∘L fderiv 𝕜 (fderiv 𝕜 f) (ι x) ∘L ι)
      x :=
    R.hasFDerivAt.comp x (hf'.hasFDerivAt.comp x ι.hasFDerivAt)
  rw [heq.fderiv_eq, hd.fderiv]
  rfl

end CompLinear

namespace LatticeGauge

/-! ### Traceless fields -/

section Traceless

variable {n Y : Type*} [Fintype n]

variable (n Y) in
/-- **The traceless fields**: `Z : Y → M_n(ℂ)` with `tr Z(l) = 0` for every `l`. -/
def tracelessFields : Submodule ℂ (Y → Matrix n n ℂ) where
  carrier := {Z | ∀ l, (Z l).trace = 0}
  add_mem' hZ hW l := by simp [Matrix.trace_add, hZ l, hW l]
  zero_mem' l := by simp
  smul_mem' c Z hZ l := by simp [Matrix.trace_smul, hZ l]

theorem mem_tracelessFields {Z : Y → Matrix n n ℂ} :
    Z ∈ tracelessFields n Y ↔ ∀ l, (Z l).trace = 0 :=
  Iff.rfl

variable [DecidableEq n]

/-- The traceless part `a - (tr a / n) 1` of a matrix is traceless. -/
theorem trace_sub_trace_div_smul_one (a : Matrix n n ℂ) :
    (a - (a.trace / Fintype.card n) • (1 : Matrix n n ℂ)).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  · have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [div_mul_cancel₀ _ hc, sub_self]

variable (n Y) in
/-- **The traceless projection** `w ↦ w - (tr w / n) 1` of the fields, pointwise. -/
noncomputable def tracelessProj : (Y → Matrix n n ℂ) →L[ℂ] tracelessFields n Y where
  toFun w := ⟨fun l ↦ w l - ((w l).trace / Fintype.card n) • 1,
    fun l ↦ trace_sub_trace_div_smul_one (w l)⟩
  map_add' w w' := by
    ext1
    funext l
    simp only [Pi.add_apply, Matrix.trace_add, add_div, add_smul, Submodule.coe_add]
    abel
  map_smul' c w := by
    ext1
    funext l
    simp only [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul,
      smul_sub, RingHom.id_apply, Submodule.coe_smul]
  cont := continuous_induced_rng.2 <| continuous_pi fun l ↦ (continuous_apply l).sub
    ((((traceCLM n).continuous.comp (continuous_apply l)).div_const _).smul continuous_const)

theorem coe_tracelessProj_apply (w : Y → Matrix n n ℂ) (l : Y) :
    (tracelessProj n Y w : Y → Matrix n n ℂ) l = w l - ((w l).trace / Fintype.card n) • 1 :=
  rfl

/-- The traceless projection is the identity on the traceless fields. -/
theorem tracelessProj_of_mem {w : Y → Matrix n n ℂ} (hw : w ∈ tracelessFields n Y) :
    tracelessProj n Y w = ⟨w, hw⟩ := by
  ext1
  funext l
  rw [coe_tracelessProj_apply, hw l, zero_div, zero_smul, sub_zero]

@[simp]
theorem tracelessProj_coe (w : tracelessFields n Y) :
    tracelessProj n Y (w : Y → Matrix n n ℂ) = w :=
  tracelessProj_of_mem w.2

theorem fieldStar_mem_tracelessFields {Z : Y → Matrix n n ℂ} (hZ : Z ∈ tracelessFields n Y) :
    fieldStar Z ∈ tracelessFields n Y := fun l ↦ by
  rw [fieldStar_apply, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, hZ l, star_zero]

variable (n Y) in
/-- The adjoint on the traceless fields, a real continuous linear map. -/
noncomputable def tracelessStar : tracelessFields n Y →L[ℝ] tracelessFields n Y where
  toFun Z := ⟨fieldStar (Z : Y → Matrix n n ℂ), fieldStar_mem_tracelessFields Z.2⟩
  map_add' _ _ := Subtype.ext (map_add fieldStar _ _)
  map_smul' r _ := Subtype.ext (map_smul fieldStar r _)
  cont := continuous_induced_rng.2 (fieldStar.continuous.comp continuous_subtype_val)

@[simp]
theorem coe_tracelessStar (Z : tracelessFields n Y) :
    ((tracelessStar n Y Z : tracelessFields n Y) : Y → Matrix n n ℂ) =
      fieldStar (Z : Y → Matrix n n ℂ) :=
  rfl

theorem tracelessStar_tracelessStar (Z : tracelessFields n Y) :
    tracelessStar n Y (tracelessStar n Y Z) = Z :=
  Subtype.ext (fieldStar_fieldStar _)

theorem tracelessStar_smul (c : ℂ) (Z : tracelessFields n Y) :
    tracelessStar n Y (c • Z) = conj c • tracelessStar n Y Z :=
  Subtype.ext (fieldStar_smul c _)

/-- **The traceless projection commutes with the adjoint.** -/
theorem tracelessProj_fieldStar (w : Y → Matrix n n ℂ) :
    tracelessProj n Y (fieldStar w) = tracelessStar n Y (tracelessProj n Y w) := by
  ext1
  funext l
  simp only [coe_tracelessStar, fieldStar_apply, coe_tracelessProj_apply, star_sub, star_smul,
    star_one, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, star_div₀, star_natCast]

variable [Fintype Y]

variable (n Y) in
/-- The conjugate `v ↦ conj (m v⋆)` of a complex linear functional `m` on the traceless fields
(`conjDual` of `m` extended by the traceless projection). -/
noncomputable def tracelessConjDual (m : StrongDual ℂ (tracelessFields n Y)) :
    StrongDual ℂ (tracelessFields n Y) :=
  conjDual (m ∘L tracelessProj n Y) ∘L (tracelessFields n Y).subtypeL

theorem tracelessConjDual_apply (m : StrongDual ℂ (tracelessFields n Y))
    (v : tracelessFields n Y) :
    tracelessConjDual n Y m v = conj (m (tracelessStar n Y v)) := by
  simp only [tracelessConjDual, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    conjDual_apply, tracelessProj_of_mem (fieldStar_mem_tracelessFields v.2)]
  rfl

@[simp]
theorem tracelessConjDual_zero : tracelessConjDual n Y 0 = 0 := by
  ext v
  simp [tracelessConjDual_apply]

theorem continuous_tracelessConjDual : Continuous (tracelessConjDual n Y) :=
  (continuous_conjDual.comp (continuous_id.clm_comp continuous_const)).clm_comp continuous_const

end Traceless

/-! ### Near the flat field the constraint maps traceless fields to traceless fields -/

section Determinant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The local logarithm of a matrix of determinant `1` near `1` is traceless**:
`exp (tr (log a)) = det a = 1`, and `tr (log a)` is small. -/
theorem eventually_trace_localLog_eq_zero :
    ∀ᶠ a in 𝓝 (1 : Matrix n n ℂ), a.det = 1 → (localLog ℂ (Matrix n n ℂ) a).trace = 0 := by
  obtain ⟨han, h0, -, -, hright⟩ := localLog_spec ℂ (Matrix n n ℂ)
  have htr : Tendsto (fun a ↦ traceCLM n (localLog ℂ (Matrix n n ℂ) a)) (𝓝 1) (𝓝 0) := by
    have h := ((traceCLM n).continuous.tendsto _).comp han.continuousAt.tendsto
    rwa [Function.comp_def, h0, map_zero] at h
  filter_upwards [hright, htr.eventually (Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos)]
    with a ha hb hdet
  rw [dist_zero_right, traceCLM_apply] at hb
  have hexp : Complex.exp (localLog ℂ (Matrix n n ℂ) a).trace = Complex.exp 0 := by
    rw [Complex.exp_zero, Complex.exp_eq_exp_ℂ, ← Matrix.det_exp, ha, hdet]
  have him : |(localLog ℂ (Matrix n n ℂ) a).trace.im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt hb
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [(abs_lt.1 him).1])
    ((le_abs_self _).trans him.le) (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le)
    hexp

variable {X ι : Type*} [AddCommGroup X] (e : ι → X)

/-- **The transports of `exp (i Z)` have determinant `1`** for a traceless field `Z`:
`det exp (i Z(l)) = exp (i tr Z(l)) = 1`. -/
theorem det_pathHolonomy_expField {Z : LatticeLink X ι → Matrix n n ℂ}
    (hZ : Z ∈ tracelessFields n (LatticeLink X ι)) (x : X) (w : List (ι × Bool)) :
    ((pathHolonomy e (expField Z) x w : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  have h1 : Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ) ∘ expField Z = 1 := by
    funext l
    ext
    simp [expField, Matrix.det_exp, Matrix.trace_smul, hZ l]
  have h2 := map_pathHolonomy (e := e) (expField Z) (Units.map Matrix.detMonoidHom) x w
  rw [h1, pathHolonomy_one] at h2
  simpa using congrArg Units.val h2

variable [Finite X] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem eventually_trace_localLog_pathHolonomy_expField [Finite ι] (x : X)
    (w : List (ι × Bool)) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ), Z ∈ tracelessFields n (LatticeLink X ι) →
      (localLog ℂ (Matrix n n ℂ)
        ((pathHolonomy e (expField Z) x w : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).trace = 0 := by
  filter_upwards [(tendsto_pathHolonomy_expField_zero e x w).eventually
    eventually_trace_localLog_eq_zero] with Z hZ hZtr
  exact hZ (det_pathHolonomy_expField e hZtr x w)

/-- The analytic generator `∑ₜ wₜ log U(loopₜ)` of a traceless field is traceless near `0`. -/
theorem eventually_trace_averageLogC (L : ℕ) (y : X) (μ : ι) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ), Z ∈ tracelessFields n (LatticeLink X ι) →
      (averageLogC e L Z y μ).trace = 0 := by
  filter_upwards [(loopIndex (ι := ι) L).eventually_all.2 fun t _ ↦
    eventually_trace_localLog_pathHolonomy_expField e y (blockLoopWord L μ t.2.1 t.2.2)]
    with Z h hZ
  simp only [averageLogC, Matrix.trace_sum, Matrix.trace_smul]
  exact Finset.sum_eq_zero fun t ht ↦ by rw [h t ht hZ, smul_zero]

/-- The analytic double-contour average of a traceless field has determinant `1` near `0`. -/
theorem eventually_det_blockAverageC (L : ℕ) (y : X) (μ : ι) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → Matrix n n ℂ), Z ∈ tracelessFields n (LatticeLink X ι) →
      (blockAverageC e L Z y μ).det = 1 := by
  filter_upwards [eventually_trace_averageLogC e L y μ] with Z h hZ
  rw [blockAverageC, Matrix.det_mul, Matrix.det_exp, h hZ, det_pathHolonomy_expField e hZ,
    NormedSpace.exp_zero, one_mul]

variable {L N : ℕ}

/-- **Near the flat field the constraint maps traceless fields to traceless fields**:
`-i log M(exp (i Z))` is traceless, `M(exp (i Z))` having determinant `1`. -/
theorem eventually_coarseLogC_mem_tracelessFields [NeZero L] [NeZero N] :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        coarseLogC L N Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι) := by
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
          (coarseLogC L N Z c).trace = 0 := by
    have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
        blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir) (𝓝 0) (𝓝 1) := by
      simpa using (analyticAt_blockAverageC_zero (A := Matrix n n ℂ) (Pi.single · 1) L
        (torusBlockCenter L N c.site) c.dir).continuousAt.tendsto
    filter_upwards [hM.eventually eventually_trace_localLog_eq_zero,
      eventually_det_blockAverageC (Pi.single · 1) L (torusBlockCenter L N c.site) c.dir]
      with Z h₁ h₂ hZ
    rw [coarseLogC, Matrix.trace_neg, Matrix.trace_smul, h₁ (h₂ hZ), smul_zero, neg_zero]
  filter_upwards [Filter.eventually_all.2 hc] with Z h hZ c
  exact h c hZ

end Determinant

/-! ### The linearised constraint on traceless fields -/

section LinearTraceless

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {L N : ℕ}

/-- The linearised block average of a traceless field is traceless (the abelian block average in
the real and imaginary parts of the trace). -/
theorem linearAverageC_mem_tracelessFields {h : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ}
    (hh : h ∈ tracelessFields n _) :
    linearAverageC L N h ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι) := fun c ↦ by
  have hφ (φ : Matrix n n ℂ →L[ℝ] ℝ) (hφ : ∀ a : Matrix n n ℂ, a.trace = 0 → φ a = 0) :
      φ (linearAverageC L N h c) = 0 := by
    rw [map_linearAverageC, show (fun l ↦ φ (h l)) = 0 from funext fun l ↦ hφ _ (hh l), map_zero,
      Pi.zero_apply]
  apply Complex.ext
  · simpa [traceCLM_apply] using
      hφ (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) fun a ha ↦ by simp [traceCLM_apply, ha]
  · simpa [traceCLM_apply] using
      hφ (Complex.imCLM ∘L (traceCLM n).restrictScalars ℝ) fun a ha ↦ by simp [traceCLM_apply, ha]

omit [Fintype ι] [DecidableEq ι] in
/-- The face field of a traceless coarse field is traceless. -/
theorem faceFieldC_mem_tracelessFields {B : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hB : B ∈ tracelessFields n _) :
    faceFieldC L N B ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) := fun l ↦ by
  rw [faceFieldC]
  split_ifs
  · exact hB _
  · exact Matrix.trace_zero _ _

end LinearTraceless

/-! ### The `SU(n)` problem in the axial gauge -/

section Problem

open scoped ComplexOrder

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] (o : List ι) {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}

variable (n L N) in
/-- **The traceless axial fields**: the axial fields (`axialFields`) with traceless values, the
complexified Lie algebra of `SU(n)` on every link, in the axial gauge. -/
noncomputable def tracelessAxialFields :
    Submodule ℂ (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :=
  axialFields (Matrix n n ℂ) L N o ⊓ tracelessFields n _

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem mem_tracelessAxialFields {Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ} :
    Z ∈ tracelessAxialFields n L N o ↔
      Z ∈ axialFields (Matrix n n ℂ) L N o ∧ Z ∈ tracelessFields n _ :=
  Submodule.mem_inf

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem coe_mem_axialFields (Z : tracelessAxialFields n L N o) :
    (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∈ axialFields (Matrix n n ℂ) L N o :=
  ((mem_tracelessAxialFields o).1 Z.2).1

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem coe_mem_tracelessFields (Z : tracelessAxialFields n L N o) :
    (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∈ tracelessFields n _ :=
  ((mem_tracelessAxialFields o).1 Z.2).2

variable (n L N) in
/-- The inclusion of the traceless axial fields into the axial fields. -/
noncomputable def tracelessAxialIncl :
    tracelessAxialFields n L N o →L[ℂ] axialFields (Matrix n n ℂ) L N o :=
  (tracelessAxialFields n L N o).subtypeL.codRestrict _ (coe_mem_axialFields o)

omit [Fintype ι] [NeZero L] [NeZero N] in
@[simp]
theorem coe_tracelessAxialIncl (Z : tracelessAxialFields n L N o) :
    ((tracelessAxialIncl n L N o Z : axialFields (Matrix n n ℂ) L N o) :
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = Z :=
  rfl

variable (n L N) in
/-- **The `SU(n)` objective**: the holomorphic Wilson action of `Tr` (`axialWilson`) on the
traceless axial fields. -/
noncomputable def tracelessAxialWilson : tracelessAxialFields n L N o → ℂ :=
  axialWilson (Matrix n n ℂ) L N o (traceCLM n) ∘ tracelessAxialIncl n L N o

variable (n L N) in
/-- **The `SU(n)` constraint** of a coarse constraint `G`: the traceless projection of `G Z`
(`axialConstraint`), which near the flat field is `G Z` itself when `G` maps traceless fields to
traceless fields near `0` (`eventually_coarseLogC_mem_tracelessFields`; at (0.12)
`eventually_barycentricCoarseLogC_mem_tracelessFields`). -/
noncomputable def tracelessAxialConstraint (G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
    LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)
    (Z : tracelessAxialFields n L N o) :
    tracelessFields n (LatticeLink (ι → ZMod N) ι) :=
  tracelessProj n _
    (axialConstraint (Matrix n n ℂ) L N o G (tracelessAxialIncl n L N o Z))

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem tracelessAxialConstraint_apply (Z : tracelessAxialFields n L N o) :
    tracelessAxialConstraint n L N o G Z =
      tracelessProj n _ (G (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) :=
  rfl

theorem analyticAt_tracelessAxialWilson (Z₀ : tracelessAxialFields n L N o) :
    AnalyticAt ℂ (tracelessAxialWilson n L N o) Z₀ :=
  (analyticAt_axialWilson o _ _).comp ((tracelessAxialIncl n L N o).analyticAt Z₀)

theorem analyticAt_tracelessAxialConstraint_zero (hGa : AnalyticAt ℂ G 0) :
    AnalyticAt ℂ (tracelessAxialConstraint n L N o G) 0 := by
  have h := analyticAt_axialConstraint_zero (A := Matrix n n ℂ) (L := L) (N := N) o hGa
  rw [← map_zero (tracelessAxialIncl n L N o)] at h
  exact ((tracelessProj n _).analyticAt _).comp (h.comp ((tracelessAxialIncl n L N o).analyticAt 0))

omit [Fintype ι] [NeZero L] [NeZero N] in
@[simp]
theorem tracelessAxialConstraint_zero (G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
    LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) :
    tracelessAxialConstraint n L N o G 0 = tracelessProj n _ (G 0) :=
  rfl

theorem fderiv_tracelessAxialWilson_zero : fderiv ℂ (tracelessAxialWilson n L N o) 0 = 0 := by
  rw [tracelessAxialWilson, fderiv_comp 0 (analyticAt_axialWilson o _ _).differentiableAt
    (tracelessAxialIncl n L N o).differentiableAt, map_zero, fderiv_axialWilson_zero,
    ContinuousLinearMap.zero_comp]

/-- **The linearised `SU(n)` constraint** is the traceless projection of the linearised block
average `Q`. -/
theorem fderiv_tracelessAxialConstraint_zero_apply (hGa : AnalyticAt ℂ G 0)
    (hGd : ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (Z : tracelessAxialFields n L N o) :
    fderiv ℂ (tracelessAxialConstraint n L N o G) 0 Z =
      tracelessProj n _
        (linearAverageC L N (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) := by
  have h₁ : HasFDerivAt (axialConstraint (Matrix n n ℂ) L N o G)
      (fderiv ℂ (axialConstraint (Matrix n n ℂ) L N o G) 0) (tracelessAxialIncl n L N o 0) := by
    rw [map_zero]
    exact (analyticAt_axialConstraint_zero o hGa).differentiableAt.hasFDerivAt
  have h₂ : HasFDerivAt (tracelessAxialConstraint n L N o G) _ 0 :=
    (tracelessProj n _).hasFDerivAt.comp 0 (h₁.comp 0 (tracelessAxialIncl n L N o).hasFDerivAt)
  rw [h₂.fderiv]
  simp only [ContinuousLinearMap.comp_apply, fderiv_axialConstraint_zero_apply _ hGa hGd]
  rfl

/-- **The Hessian of the `SU(n)` objective at the flat field** is the restriction of that of the
`U(n)` objective: `(Z, W) ↦ ∑_p tr (curl Z (p) curl W (p))`. -/
theorem fderiv_fderiv_tracelessAxialWilson_zero_apply_apply (Z W : tracelessAxialFields n L N o) :
    fderiv ℂ (fderiv ℂ (tracelessAxialWilson n L N o)) 0 Z W =
      ∑ p : LatticePlaquette (ι → ZMod (L * N)) ι, traceCLM n (curlC (Pi.single · 1)
        (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) p * curlC (Pi.single · 1)
          (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) p) := by
  rw [tracelessAxialWilson, fderiv_fderiv_comp_continuousLinearMap_apply _
    (Eventually.of_forall fun y ↦ (analyticAt_axialWilson o _ y).differentiableAt)
    (analyticAt_axialWilson o _ _).fderiv.differentiableAt, map_zero,
    fderiv_fderiv_axialWilson_zero_apply_apply o _ traceCLM_mul_comm]
  rfl

/-- **Nondegeneracy of the constrained `SU(n)` Hessian at the flat field**: for `Z` in the kernel
of the linearised constraint with `f″(0) Z W = 0` for every `W` in the kernel, `W = Z⋆` (traceless:
`tr Z⋆ = conj (tr Z)`) gives `∑_p tr (curl Z (p) curl Z (p)⋆) = 0`, hence `curl Z = 0`, and
`Q Z = 0` (`Q Z` is traceless), hence `Z = 0` (`eq_zero_of_curlC_eq_zero`). -/
theorem tracelessAxial_nondegenerate (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hGa : AnalyticAt ℂ G 0)
    (hGd : ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (Z : tracelessAxialFields n L N o)
    (hZ : fderiv ℂ (tracelessAxialConstraint n L N o G) 0 Z = 0)
    (hZW : ∀ W, fderiv ℂ (tracelessAxialConstraint n L N o G) 0 W = 0 →
      fderiv ℂ (fderiv ℂ (tracelessAxialWilson n L N o)) 0 Z W = 0) : Z = 0 := by
  have hQ : linearAverageC L N (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = 0 := by
    rw [fderiv_tracelessAxialConstraint_zero_apply o hGa hGd,
      tracelessProj_of_mem (linearAverageC_mem_tracelessFields (coe_mem_tracelessFields o Z))]
      at hZ
    exact congrArg Subtype.val hZ
  set W : tracelessAxialFields n L N o :=
    ⟨fieldStar (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      (mem_tracelessAxialFields o).2 ⟨star_mem_axialFields o (coe_mem_axialFields o Z),
        fieldStar_mem_tracelessFields (coe_mem_tracelessFields o Z)⟩⟩ with hW
  have hWQ : fderiv ℂ (tracelessAxialConstraint n L N o G) 0 W = 0 := by
    rw [fderiv_tracelessAxialConstraint_zero_apply o hGa hGd]
    change tracelessProj n _ (linearAverageC L N
      (fun l ↦ star ((Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) l))) = 0
    rw [linearAverageC_star, hQ]
    simp only [Pi.zero_apply, star_zero]
    exact map_zero _
  have h0 := hZW W hWQ
  rw [fderiv_fderiv_tracelessAxialWilson_zero_apply_apply] at h0
  change ∑ p, traceCLM n (curlC (Pi.single · 1)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) p * curlC (Pi.single · 1)
      (fun l ↦ star ((Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) l)) p) = 0 at h0
  simp only [curlC_star] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ traceCLM_mul_star_nonneg _).1 h0
  exact Subtype.ext (eq_zero_of_curlC_eq_zero ho ho' (coe_mem_axialFields o Z)
    (fun p ↦ eq_zero_of_traceCLM_mul_star _ (h1 p (Finset.mem_univ p))) hQ)

/-- **The linearised `SU(n)` constraint is onto**: the face field of a traceless coarse field is a
traceless axial field with block average `B` (`faceFieldC`, `linearAverageC_faceFieldC`). -/
theorem surjective_fderiv_tracelessAxialConstraint_zero (hGa : AnalyticAt ℂ G 0)
    (hGd : ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    Function.Surjective (fderiv ℂ (tracelessAxialConstraint n L N o G) 0) := fun B ↦ by
  refine ⟨⟨faceFieldC L N B, (mem_tracelessAxialFields o).2
    ⟨faceFieldC_mem_axialFields (A := Matrix n n ℂ) (L := L) (N := N) o (B : _),
      faceFieldC_mem_tracelessFields B.2⟩⟩, ?_⟩
  rw [fderiv_tracelessAxialConstraint_zero_apply o hGa hGd]
  simp [linearAverageC_faceFieldC]

/-- **The constrained critical points of the `SU(n)` problem continue analytically from the flat
field** for every coarse constraint `G` vanishing and analytic at `0` with linearisation
`linearAverageC` (`AnalyticAt.exists_constrainedCritical` for the traceless axial fields and the
traceless coarse fields). -/
theorem exists_tracelessAxial_constrainedCritical (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    ∃ ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
        tracelessAxialFields n L N o ×
          StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)),
      ψ 0 = (0, 0) ∧ AnalyticAt ℂ ψ 0 ∧
      (∀ᶠ b in 𝓝 0, tracelessAxialConstraint n L N o G (ψ b).1 = b ∧
        fderiv ℂ (tracelessAxialWilson n L N o) (ψ b).1 =
          (ψ b).2 ∘L fderiv ℂ (tracelessAxialConstraint n L N o G) (ψ b).1) ∧
      ∀ᶠ p in 𝓝 ((0, (0, 0)) : tracelessFields n (LatticeLink (ι → ZMod N) ι) ×
          (tracelessAxialFields n L N o ×
            StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)))),
        (tracelessAxialConstraint n L N o G p.2.1 = p.1 ∧
          fderiv ℂ (tracelessAxialWilson n L N o) p.2.1 =
            p.2.2 ∘L fderiv ℂ (tracelessAxialConstraint n L N o G) p.2.1) ↔ ψ p.1 = p.2 := by
  have h := AnalyticAt.exists_constrainedCritical
    (analyticAt_tracelessAxialWilson (n := n) (L := L) (N := N) o 0)
    (analyticAt_tracelessAxialConstraint_zero o hG.2.1) (fderiv_tracelessAxialWilson_zero o)
    (surjective_fderiv_tracelessAxialConstraint_zero o hG.2.1 hG.2.2)
    (tracelessAxial_nondegenerate o ho ho' hG.2.1 hG.2.2)
  rw [tracelessAxialConstraint_zero, hG.1, map_zero] at h
  exact h

end Problem

/-! ### Real data: the adjoint on the traceless axial fields -/

section RealData

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] (o : List ι)

variable (n L N) in
/-- The adjoint on the traceless axial fields, a real continuous linear map. -/
noncomputable def tracelessAxialStar :
    tracelessAxialFields n L N o →L[ℝ] tracelessAxialFields n L N o where
  toFun Z := ⟨fieldStar (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
    (mem_tracelessAxialFields o).2 ⟨star_mem_axialFields o (coe_mem_axialFields o Z),
      fieldStar_mem_tracelessFields (coe_mem_tracelessFields o Z)⟩⟩
  map_add' _ _ := Subtype.ext (map_add fieldStar _ _)
  map_smul' r _ := Subtype.ext (map_smul fieldStar r _)
  cont := continuous_induced_rng.2 (fieldStar.continuous.comp continuous_subtype_val)

omit [Fintype ι] [NeZero L] [NeZero N] in
@[simp]
theorem coe_tracelessAxialStar (Z : tracelessAxialFields n L N o) :
    ((tracelessAxialStar n L N o Z : tracelessAxialFields n L N o) :
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
        fieldStar (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :=
  rfl

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem tracelessAxialStar_tracelessAxialStar (Z : tracelessAxialFields n L N o) :
    tracelessAxialStar n L N o (tracelessAxialStar n L N o Z) = Z :=
  Subtype.ext (fieldStar_fieldStar _)

/-- The `SU(n)` objective is real on the adjoint. -/
theorem tracelessAxialWilson_tracelessAxialStar (Z : tracelessAxialFields n L N o) :
    tracelessAxialWilson n L N o (tracelessAxialStar n L N o Z) =
      conj (tracelessAxialWilson n L N o Z) :=
  wilsonActionC_star _ (traceCLM n)
    (map_star_of_forall_mul_star_nonneg (traceCLM n) traceCLM_mul_star_nonneg) _

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **The `SU(n)` constraint of the adjoint** near the flat field is the adjoint of the
constraint, for a constraint `G` that commutes with the adjoint near `0`: the traceless
projection commutes with the adjoint (`tracelessProj_fieldStar`). -/
theorem eventually_tracelessAxialConstraint_tracelessAxialStar
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
        LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c)) :
    ∀ᶠ Z in 𝓝 (0 : tracelessAxialFields n L N o),
      tracelessAxialConstraint n L N o G (tracelessAxialStar n L N o Z) =
        tracelessStar n _ (tracelessAxialConstraint n L N o G Z) := by
  have h := (tracelessAxialFields n L N o).subtypeL.continuous.tendsto 0
  rw [map_zero] at h
  filter_upwards [h.eventually hGs] with Z hZ
  rw [tracelessAxialConstraint_apply, tracelessAxialConstraint_apply, ← tracelessProj_fieldStar]
  exact congrArg (tracelessProj n _) hZ

/-- **The `SU(n)` background field of real data is Hermitian.** Let `ψ = (Z, λ)`, continuous at
`0` with `ψ 0 = (0, 0)`, parametrise the constrained critical points of the `SU(n)` problem near
`(0, 0, 0)` (`exists_tracelessAxial_constrainedCritical`) of a constraint `G` analytic at `0`
that commutes with the adjoint near `0`. Then for Hermitian traceless coarse data `b` near `0`
the background field `Z b` is Hermitian and the multiplier is real
(`tracelessConjDual (λ b) = λ b`). -/
theorem eventually_tracelessAxialStar_backgroundField
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
        LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hGa : AnalyticAt ℂ G 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
    (h0 : ψ 0 = (0, 0)) (hc : ContinuousAt ψ 0)
    (heq : ∀ᶠ b in 𝓝 0, tracelessAxialConstraint n L N o G (ψ b).1 = b ∧
      fderiv ℂ (tracelessAxialWilson n L N o) (ψ b).1 =
        (ψ b).2 ∘L fderiv ℂ (tracelessAxialConstraint n L N o G) (ψ b).1)
    (huniq : ∀ᶠ p in 𝓝 ((0, (0, 0)) : tracelessFields n (LatticeLink (ι → ZMod N) ι) ×
        (tracelessAxialFields n L N o ×
          StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)))),
      (tracelessAxialConstraint n L N o G p.2.1 = p.1 ∧
        fderiv ℂ (tracelessAxialWilson n L N o) p.2.1 =
          p.2.2 ∘L fderiv ℂ (tracelessAxialConstraint n L N o G) p.2.1) ↔ ψ p.1 = p.2) :
    ∀ᶠ b in 𝓝 0, tracelessStar n _ b = b →
      tracelessAxialStar n L N o (ψ b).1 = (ψ b).1 ∧ tracelessConjDual n _ (ψ b).2 = (ψ b).2 := by
  set σ := tracelessAxialStar n L N o
  have h₁ : Tendsto (fun b ↦ (ψ b).1) (𝓝 0) (𝓝 0) := by
    have := (continuous_fst.continuousAt (x := ψ 0)).comp hc
    simpa [ContinuousAt, Function.comp_def, h0] using this
  have h₂ : Tendsto (fun b ↦ (ψ b).2) (𝓝 0) (𝓝 0) := by
    have := (continuous_snd.continuousAt (x := ψ 0)).comp hc
    simpa [ContinuousAt, Function.comp_def, h0] using this
  have hSt : Tendsto (fun b ↦ (b, (σ (ψ b).1, tracelessConjDual n _ (ψ b).2))) (𝓝 0)
      (𝓝 ((0, (0, 0)) : tracelessFields n (LatticeLink (ι → ZMod N) ι) ×
        (tracelessAxialFields n L N o ×
          StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))))) := by
    have h₃ := (σ.continuous.tendsto 0).comp h₁
    have h₄ := (continuous_tracelessConjDual.tendsto 0).comp h₂
    rw [map_zero] at h₃
    rw [tracelessConjDual_zero] at h₄
    exact tendsto_id.prodMk_nhds (h₃.prodMk_nhds h₄)
  have hg : ∀ᶠ Z in 𝓝 (0 : tracelessAxialFields n L N o), ∀ᶠ W in 𝓝 Z,
      tracelessAxialConstraint n L N o G (σ W) =
        tracelessStar n _ (tracelessAxialConstraint n L N o G W) :=
    (eventually_tracelessAxialConstraint_tracelessAxialStar o hGs).eventually_nhds
  have hga : ∀ᶠ Z in 𝓝 (0 : tracelessAxialFields n L N o),
      AnalyticAt ℂ (tracelessAxialConstraint n L N o G) Z :=
    (analyticAt_tracelessAxialConstraint_zero o hGa).eventually_analyticAt
  have hga' : ∀ᶠ Z in 𝓝 (0 : tracelessAxialFields n L N o),
      AnalyticAt ℂ (tracelessAxialConstraint n L N o G) (σ Z) := by
    have h := σ.continuous.tendsto 0
    rw [map_zero] at h
    exact h.eventually hga
  filter_upwards [hSt.eventually huniq, heq, h₁.eventually (hg.and (hga.and hga'))]
    with b hu hb hgb
  intro hbs
  obtain ⟨hgZ, hgA, hgA'⟩ := hgb
  set Z := (ψ b).1 with hZ
  set m := (ψ b).2 with hm
  have hsol : ψ b = (σ Z, tracelessConjDual n _ m) := by
    refine hu.1 ⟨?_, ?_⟩
    · rw [hgZ.self_of_nhds, hb.1, hbs]
    · change fderiv ℂ (tracelessAxialWilson n L N o) (σ Z) =
        tracelessConjDual n _ m ∘L fderiv ℂ (tracelessAxialConstraint n L N o G) (σ Z)
      ext1 Y'
      obtain ⟨Y, rfl⟩ : ∃ Y, σ Y = Y' := ⟨σ Y', tracelessAxialStar_tracelessAxialStar o Y'⟩
      have hf : fderiv ℂ (tracelessAxialWilson n L N o) (σ Z) (σ Y) =
          conj (fderiv ℂ (tracelessAxialWilson n L N o) Z Y) := by
        have h := fderiv_apply_map_of_eventually_eq_real σ (Complex.conjCLE : ℂ →L[ℝ] ℂ)
          (analyticAt_tracelessAxialWilson o Z).differentiableAt
          (analyticAt_tracelessAxialWilson o _).differentiableAt
          (Eventually.of_forall fun W ↦ by
            simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
            exact tracelessAxialWilson_tracelessAxialStar o W) Y
        simpa using h
      have hgd : fderiv ℂ (tracelessAxialConstraint n L N o G) (σ Z) (σ Y) =
          tracelessStar n _ (fderiv ℂ (tracelessAxialConstraint n L N o G) Z Y) :=
        fderiv_apply_map_of_eventually_eq_real σ (tracelessStar n _) hgA.differentiableAt
          hgA'.differentiableAt (hgZ.mono fun W hW ↦ by exact hW) Y
      rw [ContinuousLinearMap.comp_apply, hf, hgd, tracelessConjDual_apply,
        tracelessStar_tracelessStar, hb.2]
      rfl
  rw [Prod.ext_iff] at hsol
  exact ⟨hsol.1.symm, hsol.2.symm⟩

end RealData

/-! ### Traceless Hermitian fields: the special unitary configurations -/

section SpecialUnitaryField

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The special unitary field `exp (i Z)` of a traceless Hermitian field `Z`
(`Matrix.exp_I_smul_mem_specialUnitaryGroup`). -/
noncomputable def specialUnitaryField {Y : Type*} (Z : Y → Matrix n n ℂ) (hZ : fieldStar Z = Z)
    (htr : Z ∈ tracelessFields n Y) : Y → Matrix.specialUnitaryGroup n ℂ :=
  fun l ↦ ⟨exp (I • Z l), Matrix.exp_I_smul_mem_specialUnitaryGroup (congrFun hZ l) (htr l)⟩

@[simp]
theorem coe_specialUnitaryField {Y : Type*} (Z : Y → Matrix n n ℂ) (hZ : fieldStar Z = Z)
    (htr : Z ∈ tracelessFields n Y) (l : Y) :
    (specialUnitaryField Z hZ htr l : Matrix n n ℂ) = exp (I • Z l) :=
  rfl

/-- In `U(n)` the special unitary field is the unitary field. -/
theorem toUnitary_specialUnitaryField {Y : Type*} (Z : Y → Matrix n n ℂ) (hZ : fieldStar Z = Z)
    (htr : Z ∈ tracelessFields n Y) (l : Y) :
    Matrix.specialUnitaryGroup.toUnitary (specialUnitaryField Z hZ htr l) = unitaryField Z hZ l :=
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem toUnitaryField_specialUnitaryField (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)
    (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) :
    toUnitaryField (specialUnitaryField Z hZ htr) = unitaryField Z hZ :=
  rfl

/-- **The generator of the double-contour average of a traceless Hermitian field is traceless**
near the flat field: it is `∑ₜ wₜ arg U(loopₜ)` (`blockAverageGenerator_eq_sum`), and
`i arg U(loopₜ) = log U(loopₜ)` is traceless (`eventually_trace_localLog_pathHolonomy_expField`). -/
theorem eventually_trace_blockAverageGenerator_unitaryField [NeZero L] [NeZero N] :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n _ → ∀ hZ : fieldStar Z = Z, ∀ c : LatticeLink (ι → ZMod N) ι,
        (blockAverageGenerator (Pi.single · 1) L (unitaryField Z hZ) (torusBlockCenter L N c.site)
          c.dir).trace = 0 := by
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n _ → ∀ hZ : fieldStar Z = Z,
          (blockAverageGenerator (Pi.single · 1) L (unitaryField Z hZ)
            (torusBlockCenter L N c.site) c.dir).trace = 0 := by
    filter_upwards [(loopIndex (ι := ι) L).eventually_all.2 fun t _ ↦
      (eventually_trace_localLog_pathHolonomy_expField (Pi.single · 1)
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2)).and
      (eventually_localLog_pathHolonomy_expField_eq_arg (Pi.single · 1)
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2))] with Z h hZt hZ
    rw [blockAverageGenerator_eq_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    obtain ⟨h₁, h₂⟩ := h t ht
    have h₃ := h₁ hZt
    rw [h₂ hZ, Matrix.trace_smul, smul_eq_mul] at h₃
    rw [Matrix.trace_smul, (mul_eq_zero.1 h₃).resolve_left I_ne_zero, smul_zero]
  filter_upwards [Filter.eventually_all.2 hc] with Z h hZt hZ c
  exact h c hZt hZ

/-- **The block average in `SU(n)`**: near the flat field, for a traceless Hermitian field `Z`
with `-i log M(exp (i Z)) = b`, the carrier's block-averaging map for special unitary fields
(`torusSpecialUnitaryBlockAverageMap`) sends `exp (i Z)` to `exp (i b)`. -/
theorem eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField [NeZero L] [NeZero N] :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)), coarseLogC L N Z = b →
          torusSpecialUnitaryBlockAverageMap L N (specialUnitaryField Z hZ htr) =
            specialUnitaryField b hb hbtr := by
  filter_upwards [eventually_torusBlockAverageMap_unitaryField (A := Matrix n n ℂ) (L := L)
    (N := N), eventually_trace_blockAverageGenerator_unitaryField (n := n) (L := L) (N := N)]
    with Z hM hgen hZ htr b hb hbtr hZb
  funext c
  apply Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
  rw [toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero _ c
    (by rw [coe_torusSpecialUnitaryBlockGenerator, toUnitaryField_specialUnitaryField]
        exact hgen htr hZ c),
    toUnitaryField_specialUnitaryField, hM hZ b hb hZb, toUnitary_specialUnitaryField]

end SpecialUnitaryField

/-! ### The background field for `SU(n)` -/

section Background

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}

/-- **The background field of the `SU(n)` Wilson action at the flat field** (T. Bałaban,
CMP 102 (1985), Theorem 1 and Proposition 9, gauge group `SU(n)`, near the flat field, one
averaging step on the torus `(ℤ/LN)^ι`, constants not quantified). For the axial gauge of an
ordering `o` of the directions there is `ψ = (Z, λ)` from the traceless coarse fields to the
traceless axial fields and the multipliers, analytic at `0` with `ψ 0 = (0, 0)`, such that
* for traceless coarse data `b` near `0` (complex: `V = exp (i b)` in `SL(n, ℂ)` near `1`) the
  traceless axial field `Z b` satisfies the constraint `-i log M(exp (i Z b)) = b` and is a
  critical point of the holomorphic Wilson action on the traceless constraint set, with
  Lagrange multiplier `λ b` on the traceless coarse fields;
* near `(0, 0, 0)` these are the only constrained critical points;
* `Z b = O(b)` in the sup norm of the fields (a volume-dependent constant);
* for Hermitian traceless data (`V = exp (i b)` in `SU(n)`) the background field is Hermitian,
  the multiplier is real, and `U = exp (i Z b)` is a special unitary field
  (`specialUnitaryField`) with block average `M(U) = V`, both under the block-averaging map
  (0.4) of `U(n)` (`torusBlockAverageMap`) and under that of `SU(n)`
  (`torusSpecialUnitaryBlockAverageMap`). -/
theorem exists_backgroundField_specialUnitary (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
        tracelessAxialFields n L N o ×
          StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)),
      ψ 0 = (0, 0) ∧ AnalyticAt ℂ ψ 0 ∧
      (∀ᶠ b in 𝓝 0, tracelessAxialConstraint n L N o (coarseLogC L N) (ψ b).1 = b ∧
        fderiv ℂ (tracelessAxialWilson n L N o) (ψ b).1 =
          (ψ b).2 ∘L fderiv ℂ (tracelessAxialConstraint n L N o (coarseLogC L N)) (ψ b).1) ∧
      (∀ᶠ p in 𝓝 ((0, (0, 0)) : tracelessFields n (LatticeLink (ι → ZMod N) ι) ×
          (tracelessAxialFields n L N o ×
            StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)))),
        (tracelessAxialConstraint n L N o (coarseLogC L N) p.2.1 = p.1 ∧
          fderiv ℂ (tracelessAxialWilson n L N o) p.2.1 =
            p.2.2 ∘L fderiv ℂ (tracelessAxialConstraint n L N o (coarseLogC L N)) p.2.1) ↔
          ψ p.1 = p.2) ∧
      (∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0, coarseLogC L N
        ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = b) ∧
      (fun b ↦ (ψ b).1) =O[𝓝 0] (fun b ↦ b) ∧
      ∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0,
        ∀ hb : fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b,
        ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1,
          tracelessConjDual n _ (ψ b).2 = (ψ b).2 ∧
          torusBlockAverageMap L N (unitaryField _ hZ) = unitaryField _ hb ∧
          torusSpecialUnitaryBlockAverageMap L N
            (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1)) =
              specialUnitaryField _ hb b.2 := by
  obtain ⟨ψ, h0, ha, heq, huniq⟩ :=
    exists_tracelessAxial_constrainedCritical (n := n) (L := L) (N := N) o ho ho'
      ⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩
  have hZ0 : Tendsto (fun b ↦ ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
      (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun p : tracelessAxialFields n L N o ×
        StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)) ↦
          ((p.1 : tracelessAxialFields n L N o) :
            LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :=
      continuous_subtype_val.comp continuous_fst
    simpa [h0, Function.comp_def] using (hcont.tendsto (ψ 0)).comp ha.continuousAt.tendsto
  have hlog : ∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0, coarseLogC L N
      ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = b := by
    filter_upwards [heq, hZ0.eventually eventually_coarseLogC_mem_tracelessFields] with b hb hmem
    have h := hb.1
    rw [tracelessAxialConstraint_apply,
      tracelessProj_of_mem (hmem (coe_mem_tracelessFields o (ψ b).1))] at h
    exact congrArg Subtype.val h
  refine ⟨ψ, h0, ha, heq, huniq, hlog, ?_, ?_⟩
  · have h := ha.differentiableAt.fst.hasFDerivAt.isBigO_sub
    rw [h0] at h
    exact (h.congr_left fun b ↦ sub_eq_self.2 rfl).congr_right fun b ↦ sub_zero b
  · filter_upwards [eventually_tracelessAxialStar_backgroundField (n := n) (L := L) (N := N) o
        (G := coarseLogC L N) analyticAt_coarseLogC_zero eventually_coarseLogC_star h0
        ha.continuousAt heq huniq,
      hlog, hZ0.eventually eventually_torusBlockAverageMap_unitaryField,
      hZ0.eventually eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField]
      with b hherm hb hM hSU hbs
    obtain ⟨h₁, h₂⟩ := hherm (Subtype.ext hbs)
    have hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1 :=
      congrArg Subtype.val h₁
    exact ⟨hZ, h₂, hM hZ b hbs hb, hSU hZ _ b hbs b.2 hb⟩

end Background

end LatticeGauge
