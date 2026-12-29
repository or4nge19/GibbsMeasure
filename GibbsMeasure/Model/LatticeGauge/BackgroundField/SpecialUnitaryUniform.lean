/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Uniform
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryMinimum
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessPart

/-!
# The volume-uniform background field for `SU(n)`

T. Bałaban, CMP 102 (1985): the contraction argument of Theorem 1, with neighbourhoods and the
bounds (7)–(10) independent of the volume, for the gauge group `SU(n)`: one averaging step on the
torus `(ℤ/LN)^ι`, `A = M_n(ℂ)` with the `L²` operator norm, `τ = Tr`, the axial gauge of an
ordering `o` of all directions. The `U(n)` statement is `exists_uniform_backgroundField`
(`BackgroundField/Uniform.lean`). For `n ≥ 3` the `U(n)` solution of traceless data is not
traceless in general, so the `SU(n)` background field is a separate fixed point.

**Equations** (`IsSpecialUnitaryBackgroundFieldEq`): for `x = (Y, μ)`, the constraint
`-i log M(exp (i E Y)) = b` and criticality of the holomorphic Wilson action along every axial
link in every traceless direction, with the multiplier pairing `m_μ`.

**The projected problem.** `Π` is the pointwise traceless part `a ↦ a - (tr a / n) 1`
(`Matrix.tracelessPartCLM`, `tracelessPiCLM`, `tracelessProdCLM`, of norm at most
`‖tracelessPartCLM n‖`), which commutes with real matrices acting coordinatewise
(`map_matrixAct`), hence with the linearised equations `K` (`borderedOp_tracelessProdCLM`). The
projected nonlinear part `x ↦ Π N (Π x)` is analytic and quadratically Lipschitz on a ball
independent of the volume (`exists_tracelessRemainder_lipschitz`), so
`K x + Π N (Π x) = (b, 0)` has the contraction solution (`exists_analyticOnNhd_solution_add`).
For traceless `b` the solution is traceless (`tracelessProdCLM_eq_self_of_borderedOp_add`:
`K (Π x) = Π (K x) = K x`). On traceless unknowns the projected equations are `Π (K x + N x)`
(`borderedOp_add_tracelessProdCLM_eq`), whose components are
`Π (-i log M(exp (i E Y)))` (`borderedOp_add_backgroundRemainder_fst`) and the traceless parts of
the Riesz representatives of `f′(E Y) δ_a - m_μ Q′(E Y) δ_a`
(`borderedOp_add_backgroundRemainder_snd_apply`). On every ball of analyticity of the constraint
the constraint of a traceless field is traceless (`coarseLogC_mem_tracelessFields_of_analyticOnNhd`,
the identity theorem on the ball of the traceless fields), and a matrix has zero traceless part
iff it is trace-orthogonal to the traceless matrices (`tracelessPartCLM_eq_zero_iff`). So on
traceless unknowns the projected problem is the `SU(n)` problem
(`tracelessProdCLM_borderedOp_add_backgroundRemainder_eq_iff`).

**Theorem** (`exists_uniform_specialUnitaryBackgroundField`). There are `ε, r > 0` and `C ≥ 0`
depending on `d`, `L` and `n` only such that on every torus there is `ξ = (Y, μ)`, analytic on
`‖b‖ < ε`, with `‖ξ b‖ ≤ C ‖b‖` and `‖ξ b - K⁻¹ (b, 0)‖ ≤ C ‖b‖²`; for traceless `b` with
`‖b‖ < ε`, `Y` and `μ` are traceless, `ξ b` solves the `SU(n)` equations, and it is the only
traceless solution in the closed ball of radius `r`.

**The charts.** Every chart `ψ` of the constrained critical points of the `SU(n)` problem is `ξ`
near `0`: `Z b = E Y(b)` and `λ b = m_μ(b)` on the traceless coarse fields
(`IsSpecialUnitaryBackgroundFieldChart.eventually_eq_of_isSpecialUnitaryBackgroundFieldEq`, from
`fderiv_tracelessAxialWilson_apply`, `fderiv_tracelessAxialConstraint_apply`,
`pairing_tracelessProj`).

**Not in this file.** Kernel decay of `ξ′(b)` and the `k`-step problem.
-/

@[expose] public section

open Filter Topology Metric Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### The traceless part of a matrix, pointwise -/

section TracelessPart

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- **The pointwise traceless part** of a field of matrices. -/
noncomputable def tracelessPiCLM (κ : Type*) : (κ → Matrix n n ℂ) →L[ℂ] (κ → Matrix n n ℂ) :=
  ContinuousLinearMap.pi fun l ↦ tracelessPartCLM n ∘L ContinuousLinearMap.proj l

variable {κ : Type*}

theorem tracelessPiCLM_apply (w : κ → Matrix n n ℂ) (l : κ) :
    tracelessPiCLM n κ w l = tracelessPartCLM n (w l) :=
  rfl

theorem tracelessPiCLM_mem (w : κ → Matrix n n ℂ) : tracelessPiCLM n κ w ∈ tracelessFields n κ :=
  fun l ↦ trace_tracelessPartCLM (w l)

theorem tracelessPiCLM_eq_self_iff {w : κ → Matrix n n ℂ} :
    tracelessPiCLM n κ w = w ↔ w ∈ tracelessFields n κ :=
  ⟨fun h ↦ h ▸ tracelessPiCLM_mem w,
    fun h ↦ funext fun l ↦ tracelessPartCLM_of_trace_eq_zero (h l)⟩

theorem tracelessPiCLM_tracelessPiCLM (w : κ → Matrix n n ℂ) :
    tracelessPiCLM n κ (tracelessPiCLM n κ w) = tracelessPiCLM n κ w :=
  tracelessPiCLM_eq_self_iff.2 (tracelessPiCLM_mem w)

theorem norm_tracelessPiCLM_le [Fintype κ] (w : κ → Matrix n n ℂ) :
    ‖tracelessPiCLM n κ w‖ ≤ ‖tracelessPartCLM n‖ * ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦
    ((tracelessPartCLM n).le_opNorm (w l)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm w l) (norm_nonneg _))

theorem tracelessPiCLM_matrixAct {m : Type*} [Fintype κ] (X : Matrix m κ ℝ)
    (v : κ → Matrix n n ℂ) :
    tracelessPiCLM n m (matrixAct X v) = matrixAct X (tracelessPiCLM n κ v) :=
  map_matrixAct ((tracelessPartCLM n).restrictScalars ℝ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) X v

end TracelessPart

/-! ### The traceless projection of the bordered problem -/

section Prod

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The pointwise traceless part on a product of fields of matrices. -/
noncomputable def tracelessProdCLM (κ κ' : Type*) :
    ((κ → Matrix n n ℂ) × (κ' → Matrix n n ℂ)) →L[ℂ] ((κ → Matrix n n ℂ) × (κ' → Matrix n n ℂ)) :=
  (tracelessPiCLM n κ).prodMap (tracelessPiCLM n κ')

variable {κ κ' : Type*}

theorem tracelessProdCLM_apply (x : (κ → Matrix n n ℂ) × (κ' → Matrix n n ℂ)) :
    tracelessProdCLM n κ κ' x = (tracelessPiCLM n κ x.1, tracelessPiCLM n κ' x.2) :=
  rfl

theorem tracelessProdCLM_eq_self_iff {x : (κ → Matrix n n ℂ) × (κ' → Matrix n n ℂ)} :
    tracelessProdCLM n κ κ' x = x ↔ x.1 ∈ tracelessFields n κ ∧ x.2 ∈ tracelessFields n κ' := by
  rw [tracelessProdCLM_apply, Prod.ext_iff, tracelessPiCLM_eq_self_iff, tracelessPiCLM_eq_self_iff]

theorem tracelessProdCLM_tracelessProdCLM (x : (κ → Matrix n n ℂ) × (κ' → Matrix n n ℂ)) :
    tracelessProdCLM n κ κ' (tracelessProdCLM n κ κ' x) = tracelessProdCLM n κ κ' x :=
  tracelessProdCLM_eq_self_iff.2 ⟨tracelessPiCLM_mem _, tracelessPiCLM_mem _⟩

theorem norm_tracelessProdCLM_le [Fintype κ] [Fintype κ']
    (x : (κ → Matrix n n ℂ) × (κ' → Matrix n n ℂ)) :
    ‖tracelessProdCLM n κ κ' x‖ ≤ ‖tracelessPartCLM n‖ * ‖x‖ := by
  rw [tracelessProdCLM_apply, Prod.norm_def]
  refine max_le ((norm_tracelessPiCLM_le _).trans ?_) ((norm_tracelessPiCLM_le _).trans ?_) <;>
  · gcongr
    first
    | exact norm_fst_le x
    | exact norm_snd_le x

end Prod

section Bordered

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}

/-- **The linearised equations commute with the traceless projections.** -/
theorem borderedOp_tracelessProdCLM
    (x : (Abelian.AxialLink L N o → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) :
    borderedOp (Matrix n n ℂ) L N o (tracelessProdCLM n _ _ x) =
      tracelessProdCLM n _ _ (borderedOp (Matrix n n ℂ) L N o x) := by
  rw [borderedOp_apply, borderedOp_apply, tracelessProdCLM_apply, tracelessProdCLM_apply]
  simp only [map_sub, tracelessPiCLM_matrixAct]

theorem axialEmbed_mem_tracelessFields {Y : Abelian.AxialLink L N o → Matrix n n ℂ}
    (hY : Y ∈ tracelessFields n _) :
    axialEmbed (Matrix n n ℂ) L N o Y ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) :=
  fun l ↦ by
    by_cases h : l ∈ Abelian.treeLinks L N o
    · rw [axialEmbed_apply_of_mem Y h, trace_zero]
    · rw [show l = (⟨l, h⟩ : Abelian.AxialLink L N o).1 from rfl, axialEmbed_apply_val]
      exact hY _

end Bordered

/-! ### The components of the equations -/

section Components

variable {ι A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype ι] [LinearOrder ι]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι} {τ : A →L[ℂ] ℂ}

/-- The constraint component of the equations `K x + N x`. -/
theorem borderedOp_add_backgroundRemainder_fst
    (x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :
    (borderedOp A L N o x + backgroundRemainder A L N o τ x).1 =
      coarseLogC L N (axialEmbed A L N o x.1) := by
  simp [borderedOp_apply, backgroundRemainder]

/-- The criticality component of the equations `K x + N x` along an axial link: the Riesz
representative of `f′(E Y) δ_a - m_μ Q′(E Y) δ_a`. -/
theorem borderedOp_add_backgroundRemainder_snd_apply (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A))
    (a : Abelian.AxialLink L N o) :
    (borderedOp A L N o x + backgroundRemainder A L N o τ x).2 a = traceRiesz τ
      (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) (axialEmbed A L N o x.1) ∘L
          ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1 -
        pairing N τ x.2 ∘L fderiv ℂ (coarseLogC L N) (axialEmbed A L N o x.1) ∘L
          ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1) := by
  simp only [Prod.snd_add, Pi.add_apply, borderedOp_apply, backgroundRemainder, Pi.sub_apply]
  rw [← traceRiesz_hessian_axialEmbed hτ hfaith x.1 a,
    ← traceRiesz_pairing_fderiv_coarseLogC_zero hfaith x.2 a, ← map_sub, ← map_add]
  congr 1
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  abel

end Components

/-! ### The `SU(n)` equations -/

section Equations

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}

/-- **The constraint maps traceless fields to traceless fields on every ball of analyticity**:
for traceless `Z` with `‖Z‖ < R`, `-i log M(exp (i Z))` is traceless, when every component of
the constraint is analytic on the ball of radius `R` (the identity theorem on the ball of the
traceless fields, from `eventually_coarseLogC_mem_tracelessFields` near `0`). -/
theorem coarseLogC_mem_tracelessFields_of_analyticOnNhd {R : ℝ}
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ coarseLogC L N Z c) (ball 0 R))
    {Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ} (hZ : Z ∈ tracelessFields n _)
    (hZR : ‖Z‖ < R) : coarseLogC L N Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι) := by
  intro c
  set S := tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι)
  have hf : AnalyticOnNhd ℂ (fun W : S ↦ traceCLM n (coarseLogC L N
      (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) c)) (ball 0 R) := fun W hW ↦ by
    have hW' : (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∈ ball 0 R := by
      simpa using hW
    exact ((traceCLM n).analyticAt _).comp (AnalyticAt.comp
      (g := fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ coarseLogC L N Z c)
      (hC c _ hW') (S.subtypeL.analyticAt W))
  have h0 : (fun W : S ↦ traceCLM n (coarseLogC L N
      (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) c)) =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto (fun W : S ↦ (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
        (𝓝 0) (𝓝 0) := by
      simpa using S.subtypeL.continuous.tendsto 0
    filter_upwards [ht.eventually (eventually_coarseLogC_mem_tracelessFields (n := n) (ι := ι)
      (L := L) (N := N))] with W hW
    exact hW W.2 c
  have hR : 0 < R := (norm_nonneg _).trans_lt hZR
  have hZb : (⟨Z, hZ⟩ : S) ∈ ball 0 R := by
    rw [mem_ball_zero_iff]
    exact hZR
  have hEq := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected
    (mem_ball_self hR) h0 hZb
  rw [Pi.zero_apply] at hEq
  beta_reduce at hEq
  rw [traceCLM_apply] at hEq
  exact hEq

variable (n L N o) in
/-- **The `SU(n)` background-field equations** in axial coordinates `x = (Y, μ)` for coarse data
`b`: the constraint `-i log M(exp (i E Y)) = b`, and criticality of the holomorphic Wilson action
of `Tr` along every axial link in every traceless direction, with the multiplier pairing `m_μ`. -/
def IsSpecialUnitaryBackgroundFieldEq (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)
    (x : (Abelian.AxialLink L N o → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) :
    Prop :=
  coarseLogC L N (axialEmbed (Matrix n n ℂ) L N o x.1) = b ∧
    ∀ (a : Abelian.AxialLink L N o) (v : Matrix n n ℂ), v.trace = 0 →
      fderiv ℂ (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1)
          (traceCLM n) 1) (axialEmbed (Matrix n n ℂ) L N o x.1)
          (Pi.single a.1 v) =
        pairing N (traceCLM n) x.2 (fderiv ℂ (coarseLogC L N)
          (axialEmbed (Matrix n n ℂ) L N o x.1) (Pi.single a.1 v))

/-- **The `SU(n)` equations are the traceless projection of the `U(n)` equations**: for traceless
data `b` and a traceless field `Y` with `‖Y‖ < R` on a ball of analyticity of the constraint,
`Π (K x + N x) = (b, 0)` iff `x` solves the `SU(n)` equations. -/
theorem tracelessProdCLM_borderedOp_add_backgroundRemainder_eq_iff {R : ℝ}
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ coarseLogC L N Z c) (ball 0 R))
    {b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {x : (Abelian.AxialLink L N o → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}
    (hx : x.1 ∈ tracelessFields n _) (hxR : ‖x.1‖ < R) :
    tracelessProdCLM n _ _ (borderedOp (Matrix n n ℂ) L N o x +
        backgroundRemainder (Matrix n n ℂ) L N o (traceCLM n) x) = (b, 0) ↔
      IsSpecialUnitaryBackgroundFieldEq n L N o b x := by
  have hlog := coarseLogC_mem_tracelessFields_of_analyticOnNhd hC
    (axialEmbed_mem_tracelessFields hx) ((norm_axialEmbed_le _).trans_lt hxR)
  rw [tracelessProdCLM_apply, Prod.ext_iff]
  simp only
  rw [borderedOp_add_backgroundRemainder_fst, tracelessPiCLM_eq_self_iff.2 hlog]
  refine and_congr Iff.rfl ?_
  rw [funext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [Pi.zero_apply, tracelessPiCLM_apply, borderedOp_add_backgroundRemainder_snd_apply
    traceCLM_mul_comm eq_zero_of_traceCLM_mul_star, tracelessPartCLM_eq_zero_iff]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [← traceCLM_apply, ← traceDual_apply, traceDual_traceRiesz eq_zero_of_traceCLM_mul_star,
    _root_.sub_apply, sub_eq_zero]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]

end Equations

/-! ### The projected problem -/

section Projected

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}

/-- On traceless unknowns the projected equations `K x + Π N (Π x)` are `Π (K x + N x)`. -/
theorem borderedOp_add_tracelessProdCLM_eq
    {x : (Abelian.AxialLink L N o → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}
    (hx : tracelessProdCLM n _ _ x = x) :
    borderedOp (Matrix n n ℂ) L N o x + tracelessProdCLM n _ _
        (backgroundRemainder (Matrix n n ℂ) L N o (traceCLM n) (tracelessProdCLM n _ _ x)) =
      tracelessProdCLM n _ _ (borderedOp (Matrix n n ℂ) L N o x +
        backgroundRemainder (Matrix n n ℂ) L N o (traceCLM n) x) := by
  rw [hx, map_add, ← borderedOp_tracelessProdCLM, hx]

/-- **Solutions of the projected equations with traceless data are traceless**: applying `Π`,
`K (Π x) = Π (K x) = K x`, and `K` is invertible. -/
theorem tracelessProdCLM_eq_self_of_borderedOp_add (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ} (hb : b ∈ tracelessFields n _)
    {x : (Abelian.AxialLink L N o → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}
    (h : borderedOp (Matrix n n ℂ) L N o x + tracelessProdCLM n _ _
        (backgroundRemainder (Matrix n n ℂ) L N o (traceCLM n) (tracelessProdCLM n _ _ x)) =
      (b, 0)) :
    tracelessProdCLM n _ _ x = x := by
  have hb0 : tracelessProdCLM n (LatticeLink (ι → ZMod N) ι) (Abelian.AxialLink L N o)
      ((b, 0) : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ×
        (Abelian.AxialLink L N o → Matrix n n ℂ)) = (b, 0) :=
    tracelessProdCLM_eq_self_iff.2 ⟨hb, Submodule.zero_mem _⟩
  have h₁ := congrArg (tracelessProdCLM n _ _) h
  rw [map_add, tracelessProdCLM_tracelessProdCLM, hb0, ← h] at h₁
  have h₂ : borderedOp (Matrix n n ℂ) L N o (tracelessProdCLM n _ _ x) =
      borderedOp (Matrix n n ℂ) L N o x := by
    rw [borderedOp_tracelessProdCLM]
    exact add_right_cancel h₁
  have h₃ := congrArg (borderedInv (Matrix n n ℂ) L N o) h₂
  rwa [borderedInv_borderedOp ho ho', borderedInv_borderedOp ho ho'] at h₃

end Projected

/-! ### The volume-uniform `SU(n)` background field -/

section Main

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {o : List ι}

variable (n o) in
/-- **The projected remainder is analytic and quadratically Lipschitz on a ball independent of
the volume**: there are `R > r₀ > 0` and `C ≥ 0` depending on `d`, `L`, `n` only such that on
every torus every constraint component is analytic on the ball of radius `R`, the projected
nonlinear part `x ↦ Π N (Π x)` is analytic on the ball of radius `r₀`, and
`‖Π N (Π x) - Π N (Π x')‖ ≤ C max (‖x‖, ‖x'‖) ‖x - x'‖` on the ball of radius `r₀ / 2`
(`exists_backgroundRemainder_lipschitz`, `‖Π‖ ≤ ‖tracelessPartCLM n‖`). -/
theorem exists_tracelessRemainder_lipschitz (L : ℕ) [NeZero L] :
    ∃ R r₀ CN : ℝ, 0 < r₀ ∧ r₀ < R ∧ 0 ≤ CN ∧ ∀ (N : ℕ) [NeZero N],
      (∀ c, AnalyticOnNhd ℂ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
        coarseLogC L N Z c) (ball 0 R)) ∧
      AnalyticOnNhd ℂ (fun x ↦ tracelessProdCLM n _ _ (backgroundRemainder (Matrix n n ℂ) L N o
        (traceCLM n) (tracelessProdCLM n _ _ x))) (ball 0 r₀) ∧
      ∀ x ∈ closedBall (0 : (Abelian.AxialLink L N o → Matrix n n ℂ) ×
          (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) (r₀ / 2),
        ∀ x' ∈ closedBall (0 : (Abelian.AxialLink L N o → Matrix n n ℂ) ×
          (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) (r₀ / 2),
        ‖tracelessProdCLM n _ _ (backgroundRemainder (Matrix n n ℂ) L N o (traceCLM n)
            (tracelessProdCLM n _ _ x)) -
          tracelessProdCLM n _ _ (backgroundRemainder (Matrix n n ℂ) L N o (traceCLM n)
            (tracelessProdCLM n _ _ x'))‖ ≤ CN * max ‖x‖ ‖x'‖ * ‖x - x'‖ := by
  obtain ⟨R, CN, hR, hCN, hN⟩ := exists_backgroundRemainder_lipschitz (Matrix n n ℂ) o L
    (traceCLM n)
  set c := max 1 ‖tracelessPartCLM n‖ with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := one_pos.trans_le hc1
  have hcP : ‖tracelessPartCLM n‖ ≤ c := le_max_right _ _
  refine ⟨R, R / (4 * c), c ^ 3 * CN, by positivity, ?_, by positivity, fun N _ ↦ ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hC, hNan, hNlip⟩ := hN N
  have hP {κ κ' : Type _} [Fintype κ] [Fintype κ']
      (x : (κ → Matrix n n ℂ) × (κ' → Matrix n n ℂ)) :
      ‖tracelessProdCLM n κ κ' x‖ ≤ c * ‖x‖ :=
    (norm_tracelessProdCLM_le x).trans (mul_le_mul_of_nonneg_right hcP (norm_nonneg _))
  refine ⟨hC, fun x hx ↦ ?_, fun x hx x' hx' ↦ ?_⟩
  · have hPx : tracelessProdCLM n _ _ x ∈ ball (0 : (Abelian.AxialLink L N o → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) (R / 4) := by
      rw [mem_ball_zero_iff] at hx ⊢
      calc ‖tracelessProdCLM n _ _ x‖ ≤ c * ‖x‖ := hP x
        _ < c * (R / (4 * c)) := by gcongr
        _ = R / 4 := by field_simp
    exact ((tracelessProdCLM n _ _).analyticAt _).comp
      ((hNan _ hPx).comp ((tracelessProdCLM n _ _).analyticAt x))
  · rw [mem_closedBall_zero_iff] at hx hx'
    have hb (y : (Abelian.AxialLink L N o → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) (hy : ‖y‖ ≤ R / (4 * c) / 2) :
        tracelessProdCLM n _ _ y ∈ closedBall (0 : (Abelian.AxialLink L N o → Matrix n n ℂ) ×
          (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) (R / 4 / 2) := by
      rw [mem_closedBall_zero_iff]
      calc ‖tracelessProdCLM n _ _ y‖ ≤ c * ‖y‖ := hP y
        _ ≤ c * (R / (4 * c) / 2) := by gcongr
        _ = R / 4 / 2 := by field_simp
    have h₁ := hNlip _ (hb x hx) _ (hb x' hx')
    have hmax : max ‖tracelessProdCLM n _ _ x‖ ‖tracelessProdCLM n _ _ x'‖ ≤ c * max ‖x‖ ‖x'‖ :=
      max_le ((hP x).trans (by gcongr; exact le_max_left _ _))
        ((hP x').trans (by gcongr; exact le_max_right _ _))
    have hsub : ‖tracelessProdCLM n _ _ x - tracelessProdCLM n _ _ x'‖ ≤ c * ‖x - x'‖ := by
      rw [← map_sub]
      exact hP _
    rw [← map_sub]
    calc _ ≤ c * ‖backgroundRemainder (Matrix n n ℂ) L N o (traceCLM n)
            (tracelessProdCLM n _ _ x) - backgroundRemainder (Matrix n n ℂ) L N o (traceCLM n)
              (tracelessProdCLM n _ _ x')‖ := hP _
      _ ≤ c * (CN * (c * max ‖x‖ ‖x'‖) * (c * ‖x - x'‖)) := by
          gcongr
          exact h₁.trans (by gcongr)
      _ = c ^ 3 * CN * max ‖x‖ ‖x'‖ * ‖x - x'‖ := by ring

/-- **The volume-uniform `SU(n)` background field** (T. Bałaban, CMP 102 (1985), the contraction
argument for Theorem 1 with the bounds (7)–(10), gauge group `SU(n)`, one averaging step on the
torus `(ℤ/LN)^ι`). For `A = M_n(ℂ)` with the `L²` operator norm, `τ = Tr`, and an ordering `o` of
all directions there are `ε, r > 0` and `C ≥ 0`, depending on `d`, `L` and `n` only, such that on
every torus there is `ξ = (Y, μ)`, analytic on the ball of radius `ε` of the coarse data, with
`‖ξ b‖ ≤ C ‖b‖` and `‖ξ b - (H b, Λ b)‖ ≤ C ‖b‖²` (`borderedInv`) for `‖b‖ < ε`, and for
traceless `b` with `‖b‖ < ε`: `Y` and `μ` are traceless, `ξ b` solves the `SU(n)` equations
(`IsSpecialUnitaryBackgroundFieldEq`: the constraint `-i log M(exp (i E Y)) = b` and criticality
along every axial link in every traceless direction, multiplier pairing `m_μ`), and `ξ b` is the
only traceless solution in the closed ball of radius `r`. The map `ξ` is the solution of the
projected problem `K x + Π N (Π x) = (b, 0)` (`exists_analyticOnNhd_solution_add`,
`exists_tracelessRemainder_lipschitz`); for traceless `b` it is traceless
(`tracelessProdCLM_eq_self_of_borderedOp_add`), and on traceless unknowns the projected problem
is the `SU(n)` one (`tracelessProdCLM_borderedOp_add_backgroundRemainder_eq_iff`). -/
theorem exists_uniform_specialUnitaryBackgroundField (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ ε r C : ℝ, 0 < ε ∧ 0 < r ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N],
      ∃ ξ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
          (Abelian.AxialLink L N o → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ),
        AnalyticOnNhd ℂ ξ (ball 0 ε) ∧
        ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ε,
          ‖ξ b‖ ≤ C * ‖b‖ ∧ ‖ξ b - borderedInv (Matrix n n ℂ) L N o (b, 0)‖ ≤ C * ‖b‖ ^ 2 ∧
          (b ∈ tracelessFields n _ →
            (ξ b).1 ∈ tracelessFields n _ ∧ (ξ b).2 ∈ tracelessFields n _ ∧
            IsSpecialUnitaryBackgroundFieldEq n L N o b (ξ b) ∧
            ∀ x ∈ closedBall (0 : (Abelian.AxialLink L N o → Matrix n n ℂ) ×
                (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) r,
              x.1 ∈ tracelessFields n _ → x.2 ∈ tracelessFields n _ →
                IsSpecialUnitaryBackgroundFieldEq n L N o b x → x = ξ b) := by
  obtain ⟨CK, hCK, hK⟩ := exists_norm_borderedInv_le (Matrix n n ℂ) (o := o) L ho ho'
  obtain ⟨R, r₀, CN, hr₀, hr₀R, hCN, hN⟩ := exists_tracelessRemainder_lipschitz n o (ι := ι) L
  set ε := min (r₀ / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεr : 2 * CK * ε < R := by
    have h₁ : ε ≤ r₀ / (4 * CK) := min_le_left _ _
    calc 2 * CK * ε ≤ 2 * CK * (r₀ / (4 * CK)) := by gcongr
      _ = r₀ / 2 := by field_simp; ring
      _ < R := by linarith
  refine ⟨ε, 2 * CK * ε, max (2 * CK) (4 * CK ^ 3 * CN), hε0, by positivity,
    le_max_of_le_left (by positivity), fun N _ ↦ ?_⟩
  obtain ⟨hC, hNan, hNlip⟩ := hN N
  obtain ⟨ξ, hξan, hξ⟩ := exists_analyticOnNhd_solution_add (borderedOp (Matrix n n ℂ) L N o)
    (borderedInv (Matrix n n ℂ) L N o) (borderedOp_borderedInv ho ho')
    (borderedInv_borderedOp ho ho') hCK hCN hr₀ (hK N)
    (by simp [backgroundRemainder_zero]) hNan hNlip
  have hnorm (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) :
      ‖((b, 0) : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ×
        (Abelian.AxialLink L N o → Matrix n n ℂ))‖ = ‖b‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  have hmaps : Set.MapsTo (fun b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ ↦
      ((b, 0) : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ×
        (Abelian.AxialLink L N o → Matrix n n ℂ))) (ball 0 ε) (ball 0 ε) := fun b hb ↦ by
    rw [mem_ball_zero_iff] at hb ⊢
    rw [hnorm]
    exact hb
  have hinl : AnalyticOnNhd ℂ (fun b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ ↦
      ((b, 0) : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ×
        (Abelian.AxialLink L N o → Matrix n n ℂ))) (ball 0 ε) :=
    analyticOnNhd_id.prod analyticOnNhd_const
  refine ⟨fun b ↦ ξ (b, 0), hξan.comp hinl hmaps, fun b hb ↦ ?_⟩
  have hb' : ((b, 0) : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ×
      (Abelian.AxialLink L N o → Matrix n n ℂ)) ∈ ball 0 ε := by
    rw [mem_ball_zero_iff, hnorm]
    exact mem_ball_zero_iff.1 hb
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hξ _ hb'
  rw [hnorm] at h₂ h₃
  refine ⟨h₂.trans (by gcongr; exact le_max_left _ _),
    h₃.trans (by gcongr; exact le_max_right _ _), fun hbt ↦ ?_⟩
  have hfix := tracelessProdCLM_eq_self_of_borderedOp_add ho ho' hbt h₁
  obtain ⟨hx₁, hx₂⟩ := tracelessProdCLM_eq_self_iff.1 hfix
  have hxR : ‖(ξ (b, 0)).1‖ < R := by
    refine (norm_fst_le _).trans_lt (h₂.trans_lt ?_)
    calc 2 * CK * ‖b‖ < 2 * CK * ε := by gcongr; exact mem_ball_zero_iff.1 hb
      _ < R := hεr
  refine ⟨hx₁, hx₂, (tracelessProdCLM_borderedOp_add_backgroundRemainder_eq_iff hC hx₁ hxR).1
    ((borderedOp_add_tracelessProdCLM_eq hfix).symm.trans h₁), fun x hx hx₁' hx₂' hxe ↦ ?_⟩
  have hfix' : tracelessProdCLM n _ _ x = x := tracelessProdCLM_eq_self_iff.2 ⟨hx₁', hx₂'⟩
  have hxR' : ‖x.1‖ < R :=
    (norm_fst_le x).trans_lt ((mem_closedBall_zero_iff.1 hx).trans_lt hεr)
  refine h₄ x hx ?_
  rw [borderedOp_add_tracelessProdCLM_eq hfix']
  exact (tracelessProdCLM_borderedOp_add_backgroundRemainder_eq_iff hC hx₁' hxR').2 hxe

end Main

/-! ### Every `SU(n)` chart is the volume-uniform `SU(n)` background field near `0` -/

section Chart

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}

/-- The derivative of the `SU(n)` objective is that of the holomorphic Wilson action. -/
theorem fderiv_tracelessAxialWilson_apply (Z k : tracelessAxialFields n L N o) :
    fderiv ℂ (tracelessAxialWilson n L N o) Z k =
      fderiv ℂ (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1)
        (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) k := by
  have h : HasFDerivAt (tracelessAxialWilson n L N o)
      (fderiv ℂ (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1)
        (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∘L
          (tracelessAxialFields n L N o).subtypeL) Z :=
    (analyticAt_wilsonActionC _ _ 1 _).differentiableAt.hasFDerivAt.comp Z
      (tracelessAxialFields n L N o).subtypeL.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The derivative of the `SU(n)` constraint is the traceless projection of that of the
constraint. -/
theorem fderiv_tracelessAxialConstraint_apply {Z : tracelessAxialFields n L N o}
    (hZ : DifferentiableAt ℂ (coarseLogC (A := Matrix n n ℂ) (ι := ι) L N)
      (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
    (k : tracelessAxialFields n L N o) :
    fderiv ℂ (tracelessAxialConstraint n L N o (coarseLogC L N)) Z k = tracelessProj n _
      (fderiv ℂ (coarseLogC L N) (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) k) := by
  have h : HasFDerivAt (tracelessAxialConstraint n L N o (coarseLogC L N))
      (tracelessProj n _ ∘L fderiv ℂ (coarseLogC L N)
        (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∘L
          (tracelessAxialFields n L N o).subtypeL) Z :=
    (tracelessProj n _).hasFDerivAt.comp Z
      (hZ.hasFDerivAt.comp Z (tracelessAxialFields n L N o).subtypeL.hasFDerivAt)
  rw [h.fderiv]
  rfl

/-- The multiplier pairing of a traceless field only sees the traceless part. -/
theorem pairing_tracelessProj {μ : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hμ : μ ∈ tracelessFields n _) (w : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) :
    pairing N (traceCLM n) μ (tracelessProj n _ w : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) =
      pairing N (traceCLM n) μ w := by
  rw [pairing_apply, pairing_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [coe_tracelessProj_apply, mul_sub, map_sub, mul_smul_comm, mul_one, map_smul,
    traceCLM_apply (μ c), hμ c, smul_zero, sub_zero]

/-- **Every `SU(n)` chart is the volume-uniform background field near the flat field**: a map
`ξ = (Y, μ)` analytic on a ball with `‖ξ b‖ ≤ C ‖b‖`, traceless and solving the `SU(n)` equations
for traceless data, agrees near `0` with every chart of the constrained critical points of the
`SU(n)` problem: `Z b = E Y(b)` and `λ b = m_μ(b)` on the traceless coarse fields. -/
theorem IsSpecialUnitaryBackgroundFieldChart.eventually_eq_of_isSpecialUnitaryBackgroundFieldEq
    {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
    (hψ : IsSpecialUnitaryBackgroundFieldChart n L N o ψ)
    {ξ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
      (Abelian.AxialLink L N o → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}
    {ε C : ℝ} (hε : 0 < ε) (hξan : AnalyticOnNhd ℂ ξ (ball 0 ε))
    (hξC : ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ε, ‖ξ b‖ ≤ C * ‖b‖)
    (hξ : ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ε,
      b ∈ tracelessFields n _ → (ξ b).1 ∈ tracelessFields n _ ∧ (ξ b).2 ∈ tracelessFields n _ ∧
        IsSpecialUnitaryBackgroundFieldEq n L N o b (ξ b)) :
    ∀ᶠ b : tracelessFields n (LatticeLink (ι → ZMod N) ι) in 𝓝 0,
      ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
          axialEmbed (Matrix n n ℂ) L N o (ξ b).1 ∧
        (ψ b).2 = pairing N (traceCLM n) (ξ b).2 ∘L
          (tracelessFields n (LatticeLink (ι → ZMod N) ι)).subtypeL := by
  have hξ0 : ξ 0 = 0 := norm_le_zero_iff.1 (by simpa using hξC 0 (mem_ball_self hε))
  have hcont : ContinuousAt ξ 0 := (hξan 0 (mem_ball_self hε)).continuousAt
  have hval : Tendsto (fun b : tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
      (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) (𝓝 0)
      (𝓝 0) := by
    simpa using (tracelessFields n (LatticeLink (ι → ZMod N) ι)).subtypeL.continuous.tendsto 0
  have hξS := hcont.tendsto.comp hval
  rw [hξ0] at hξS
  -- the chart candidate, traceless axial by construction
  have hmem (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) : axialEmbed (Matrix n n ℂ) L N o
      (tracelessPiCLM n _ (ξ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)).1) ∈
        tracelessAxialFields n L N o :=
    (mem_tracelessAxialFields o).2 ⟨axialEmbed_mem_axialFields _,
      axialEmbed_mem_tracelessFields (tracelessPiCLM_mem _)⟩
  set Zt : tracelessFields n (LatticeLink (ι → ZMod N) ι) → tracelessAxialFields n L N o :=
    fun b ↦ ⟨_, hmem b⟩ with hZt
  set lam : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)) := fun b ↦
    pairing N (traceCLM n) (ξ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)).2 ∘L
      (tracelessFields n (LatticeLink (ι → ZMod N) ι)).subtypeL
    with hlam
  have hE : Tendsto (fun b : tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
      ((Zt b : tracelessAxialFields n L N o) :
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) (𝓝 0) (𝓝 0) := by
    have h := ((axialEmbed (Matrix n n ℂ) L N o ∘L tracelessPiCLM n _ ∘L
      ContinuousLinearMap.fst ℂ _ _).continuous.tendsto 0).comp hξS
    simpa [Function.comp_def] using h
  have hZ : Tendsto Zt (𝓝 0) (𝓝 0) := tendsto_subtype_rng.2 (by simpa using hE)
  have hL : Tendsto lam (𝓝 0) (𝓝 0) := by
    have h := ((((tracelessFields n (LatticeLink (ι → ZMod N) ι)).subtypeL.precomp
      (τ := RingHom.id ℂ) ℂ) ∘L pairing N (traceCLM n) ∘L
      ContinuousLinearMap.snd ℂ _ _).continuous.tendsto 0).comp hξS
    simpa [Function.comp_def] using h
  have hΦ : Tendsto (fun b : tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
      (b, (Zt b, lam b))) (𝓝 0)
      (𝓝 ((0, (0, 0)) : (tracelessFields n (LatticeLink (ι → ZMod N) ι)) ×
        (tracelessAxialFields n L N o ×
          StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))))) :=
    tendsto_id.prodMk_nhds (hZ.prodMk_nhds hL)
  have hC0 : ∀ᶠ b : tracelessFields n (LatticeLink (ι → ZMod N) ι) in 𝓝 0,
      DifferentiableAt ℂ (coarseLogC (A := Matrix n n ℂ) (ι := ι) L N)
      ((Zt b : tracelessAxialFields n L N o) : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :=
    (hE.eventually analyticAt_coarseLogC_zero.eventually_analyticAt).mono fun _ h ↦
      h.differentiableAt
  filter_upwards [hΦ.eventually hψ.2.2.2, hC0, hval.eventually (ball_mem_nhds _ hε)] with
    b h₁ h₂ h₃
  obtain ⟨hY, hμ, hcon, hcrit⟩ := hξ _ h₃ b.2
  have hZb : ((Zt b : tracelessAxialFields n L N o) :
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
        axialEmbed (Matrix n n ℂ) L N o (ξ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)).1 := by
    change axialEmbed (Matrix n n ℂ) L N o (tracelessPiCLM n _ _) = _
    rw [tracelessPiCLM_eq_self_iff.2 hY]
  have hsol : ψ b = (Zt b, lam b) := by
    refine h₁.1 ⟨?_, ?_⟩
    · apply Subtype.ext
      rw [tracelessAxialConstraint_apply, hZb, hcon, tracelessProj_coe]
    · ext1 k
      rw [ContinuousLinearMap.comp_apply, fderiv_tracelessAxialWilson_apply,
        fderiv_tracelessAxialConstraint_apply h₂]
      change _ = pairing N (traceCLM n) (ξ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)).2
        ((tracelessProj n (LatticeLink (ι → ZMod N) ι) (fderiv ℂ (coarseLogC L N)
          ((Zt b : tracelessAxialFields n L N o) : LatticeLink (ι → ZMod (L * N)) ι →
            Matrix n n ℂ) (k : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) :
              tracelessFields n (LatticeLink (ι → ZMod N) ι)) :
                LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)
      rw [pairing_tracelessProj hμ, hZb]
      have hk : (k : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
          ∑ a : Abelian.AxialLink L N o,
            Pi.single a.1 ((k : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) a.1) := by
        rw [← axialEmbed_eq_sum, axialEmbed_restrict (coe_mem_axialFields o k)]
      rw [hk, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ hcrit a _ (coe_mem_tracelessFields o k a.1)
  rw [hsol]
  exact ⟨hZb, rfl⟩

end Chart

end LatticeGauge
