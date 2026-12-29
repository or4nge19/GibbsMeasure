/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Bordered
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local
public import GibbsMeasure.Mathlib.Analysis.Analytic.QuantitativeImplicit
public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder

/-!
# The volume-uniform background field

T. Bałaban, *Variational problem and background fields in renormalization group method for
lattice gauge theories*, CMP 102 (1985): the contraction argument of Theorem 1, with
neighbourhoods and the bounds (7)–(10) independent of the volume, for one averaging step on the
torus `(ℤ/LN)^ι` and the gauge group the unitary group of a finite-dimensional C⋆-algebra `A`
with a faithful trace `τ` (`A = M_n(ℂ)`, `τ = Tr`: `U(n)`).

**Coordinates.** Axial fields `E Y` (`axialEmbed`, `‖E Y‖ ≤ ‖Y‖`), `Y` on the links off the
axial trees (`Abelian.AxialLink`); multipliers are coarse fields `μ` acting by
`m_μ w = ∑_c τ (μ(c) w(c))` (`pairing`, onto: `pairing_surjective`); functionals on `A` are
represented through the trace pairing (`traceDual`, inverse `traceRiesz` for a faithful `τ`).
The equations (`IsBackgroundFieldEq`) are `-i log M(exp (i E Y)) = b` and `f′(E Y) δ_a =
m_μ Q′(E Y) δ_a` on every axial link `a`, `f` the holomorphic Wilson action and `Q` the
constraint; they are the equations of the axial charts (`isBackgroundFieldEq_iff_axial`,
`IsBackgroundFieldChart`).

**Splitting** (`borderedOp_add_backgroundRemainder_eq_iff`): the equations are
`K x + N x = (b, 0)`, `x = (Y, μ)`, with `K (Y, μ) = (T Y, Dᵀ D Y - Tᵀ μ)` the linearisation at
the flat field (`borderedOp`; `linearAverageC_axialEmbed`, `traceRiesz_hessian_axialEmbed`,
`traceRiesz_pairing_fderiv_coarseLogC_zero`), inverted by `K⁻¹ (B, ρ) = (H B + G ρ, Λ B + G' ρ)`
with `‖K⁻¹‖` bounded uniformly in the volume (`borderedInv`, `exists_norm_borderedInv_le`, from
`exists_norm_axialBordered_le`), and `N` the nonlinear part (`backgroundRemainder`): `N 0 = 0`,
analytic (`analyticOnNhd_backgroundRemainder`), and `‖N x - N x'‖ ≤ C max (‖x‖, ‖x'‖) ‖x - x'‖`
on a ball, `C` and the radius independent of the volume (`norm_backgroundRemainder_sub_le`,
`exists_backgroundRemainder_lipschitz`). The constraint on a block sees only the links within
`2 d L + 2 L` of its centre and the action along a link only the plaquettes through it; every
local function is bounded on a ball of fixed radius (`BackgroundField/Local.lean`), so the
dimension-free Cauchy estimates (`Analytic/Remainder.lean`) apply link by link and block by
block in the supremum norm.

**Theorem** (`exists_uniform_backgroundField`). There are `ε, r > 0` and `C ≥ 0` depending on
`d`, `L`, `A` and `τ` only such that on every torus there is `ξ = (Y, μ)`, analytic on
`‖b‖ < ε`, solving the equations, with `‖ξ b‖ ≤ C ‖b‖`, `‖ξ b - K⁻¹ (b, 0)‖ ≤ C ‖b‖²`, and the
only solution in the ball of radius `r` (the contraction `exists_analyticOnNhd_solution_add`).
In field form `‖E Y(b) - h_b‖ ≤ C ‖b‖²`, `h_b = abelianBackground b = (ψ′(0) b).1`
(`norm_axialEmbed_sub_abelianBackground_le`, `axialEmbed_borderedInv_fst`,
`IsBackgroundFieldChart.fderiv_eq_abelianBackground`), and every chart `ψ` is `ξ` near `0`
(`IsBackgroundFieldChart.eventually_eq_of_isBackgroundFieldEq`): `ξ` continues the background
field analytically to a ball independent of the volume.

**Not in this file.** Kernel decay of `ξ′(b)` at every `b` of the ball is
`exists_uniform_backgroundField_decay` (`BackgroundField/UniformDecay.lean`; at `b = 0` it is
(T2), `exists_norm_fderiv_backgroundField_le`). The `k`-step problem on nested domains and
`SU(n)` are not treated.
-/

@[expose] public section

open Filter Topology Metric Matrix

namespace LatticeGauge

/-! ### The trace pairing and its Riesz map -/

section Riesz

variable {A : Type*} [CStarAlgebra A] (τ : A →L[ℂ] ℂ)

/-- The trace pairing `m ↦ (v ↦ τ (m v))`. -/
noncomputable def traceDual : A →L[ℂ] StrongDual ℂ A :=
  ContinuousLinearMap.compL ℂ A A ℂ τ ∘L ContinuousLinearMap.mul ℂ A

@[simp]
theorem traceDual_apply (m v : A) : traceDual τ m v = τ (m * v) :=
  rfl

theorem injective_traceDual (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    Function.Injective (traceDual τ) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm ↦ hfaith m ?_
  simpa using congrArg (fun φ : StrongDual ℂ A ↦ φ (star m)) hm

variable [FiniteDimensional ℂ A]

theorem bijective_traceDual (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    Function.Bijective (traceDual τ) := by
  refine ⟨injective_traceDual τ hfaith, ?_⟩
  have hdim : Module.finrank ℂ A = Module.finrank ℂ (StrongDual ℂ A) := by
    rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := A)
      (F' := ℂ)), Subspace.dual_finrank_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (traceDual τ : A →ₗ[ℂ] StrongDual ℂ A))).1 (injective_traceDual τ hfaith)

open Classical in
/-- **The Riesz map of the trace pairing**: the inverse of `traceDual τ` for a faithful `τ` on a
finite-dimensional C⋆-algebra (`0` otherwise). -/
noncomputable def traceRiesz : StrongDual ℂ A →L[ℂ] A :=
  if h : Function.Bijective (traceDual τ) then
    ((LinearEquiv.ofBijective (traceDual τ : A →ₗ[ℂ] StrongDual ℂ A)
      h).toContinuousLinearEquiv.symm : StrongDual ℂ A →L[ℂ] A)
  else 0

variable {τ}

theorem traceDual_traceRiesz (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (φ : StrongDual ℂ A) : traceDual τ (traceRiesz τ φ) = φ := by
  have h := bijective_traceDual τ hfaith
  simp only [traceRiesz, h, ↓reduceDIte]
  exact (LinearEquiv.ofBijective (traceDual τ : A →ₗ[ℂ] StrongDual ℂ A) h).apply_symm_apply φ

theorem traceRiesz_traceDual (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (m : A) :
    traceRiesz τ (traceDual τ m) = m :=
  injective_traceDual τ hfaith (traceDual_traceRiesz hfaith _)

theorem traceRiesz_eq_of_forall (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    {φ : StrongDual ℂ A} {m : A} (h : ∀ v, φ v = τ (m * v)) : traceRiesz τ φ = m := by
  rw [show φ = traceDual τ m from ContinuousLinearMap.ext h, traceRiesz_traceDual hfaith]

theorem traceRiesz_eq_zero_iff (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    {φ : StrongDual ℂ A} : traceRiesz τ φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← traceDual_traceRiesz hfaith φ, h, map_zero]

end Riesz

/-! ### Fields in axial gauge, the multiplier pairing -/

section Embed

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι}

variable (A L N o) in
/-- **The axial fields in coordinates**, `ℂ`-linearly: a field on the links off the axial trees
(`Abelian.AxialLink`), extended by `0` on the trees. -/
noncomputable def axialEmbed :
    (Abelian.AxialLink L N o → A) →L[ℂ] (LatticeLink (ι → ZMod (L * N)) ι → A) where
  toFun Y l := if h : l ∈ Abelian.treeLinks L N o then 0 else Y ⟨l, h⟩
  map_add' Y Y' := by
    funext l
    by_cases h : l ∈ Abelian.treeLinks L N o <;> simp [h]
  map_smul' r Y := by
    funext l
    by_cases h : l ∈ Abelian.treeLinks L N o <;> simp [h]
  cont := continuous_pi fun l ↦ by
    by_cases h : l ∈ Abelian.treeLinks L N o
    · simp only [h, ↓reduceDIte]
      exact continuous_const
    · simp only [h, ↓reduceDIte]
      exact continuous_apply _

theorem axialEmbed_apply_of_mem (Y : Abelian.AxialLink L N o → A)
    {l : LatticeLink (ι → ZMod (L * N)) ι} (h : l ∈ Abelian.treeLinks L N o) :
    axialEmbed A L N o Y l = 0 := by
  simp [axialEmbed, h]

theorem axialEmbed_apply_val (Y : Abelian.AxialLink L N o → A) (a : Abelian.AxialLink L N o) :
    axialEmbed A L N o Y a.1 = Y a := by
  simp [axialEmbed, a.2]

theorem norm_axialEmbed_le (Y : Abelian.AxialLink L N o → A) :
    ‖axialEmbed A L N o Y‖ ≤ ‖Y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l ↦ by
    by_cases h : l ∈ Abelian.treeLinks L N o
    · rw [axialEmbed_apply_of_mem Y h, norm_zero]
      exact norm_nonneg _
    · exact (axialEmbed_apply_val Y ⟨l, h⟩).symm ▸ norm_le_pi_norm Y _

theorem axialEmbed_mem_axialFields (Y : Abelian.AxialLink L N o → A) :
    axialEmbed A L N o Y ∈ axialFields A L N o := fun _ hl ↦
  axialEmbed_apply_of_mem Y (mem_axialLinks_iff_mem_treeLinks.1 hl)

theorem axialEmbed_restrict {Z : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hZ : Z ∈ axialFields A L N o) :
    axialEmbed A L N o (fun a ↦ Z a.1) = Z := by
  funext l
  by_cases h : l ∈ Abelian.treeLinks L N o
  · rw [axialEmbed_apply_of_mem _ h, hZ l (mem_axialLinks_iff_mem_treeLinks.2 h)]
  · exact axialEmbed_apply_val (fun a ↦ Z a.1) ⟨l, h⟩

theorem axialEmbed_single (a : Abelian.AxialLink L N o) (v : A) :
    axialEmbed A L N o (Pi.single a v) = Pi.single a.1 v := by
  funext l
  by_cases h : l ∈ Abelian.treeLinks L N o
  · rw [axialEmbed_apply_of_mem _ h, Pi.single_eq_of_ne (fun e : l = a.1 ↦ a.2 (e ▸ h))]
  · rw [show l = (⟨l, h⟩ : Abelian.AxialLink L N o).1 from rfl, axialEmbed_apply_val]
    by_cases e : (⟨l, h⟩ : Abelian.AxialLink L N o) = a
    · subst e
      simp
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne fun e' ↦ e (Subtype.ext e')]

/-- The real coordinates of an axial field in coordinates. -/
theorem map_axialEmbed (φ : A →L[ℝ] ℝ) (Y : Abelian.AxialLink L N o → A) :
    (fun l ↦ φ (axialEmbed A L N o Y l)) = Abelian.axialExtend L N o (fun a ↦ φ (Y a)) := by
  funext l
  by_cases h : l ∈ Abelian.treeLinks L N o
  · simp [axialEmbed_apply_of_mem _ h, Abelian.axialExtend, h]
  · simp only [Abelian.axialExtend, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]
    exact congrArg φ (axialEmbed_apply_val Y ⟨l, h⟩)

variable [FiniteDimensional ℂ A] (τ : A →L[ℂ] ℂ)

variable (N) in
/-- **The multiplier pairing**: a field `μ` on the coarse links acts on coarse fields by
`w ↦ ∑_c τ (μ(c) w(c))`. -/
noncomputable def pairing :
    (LatticeLink (ι → ZMod N) ι → A) →L[ℂ] StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ ↦ ∑ c, (traceDual τ (μ c)).comp (ContinuousLinearMap.proj c)
      map_add' := fun μ μ' ↦ by
        simp only [Pi.add_apply, map_add, ContinuousLinearMap.add_comp, Finset.sum_add_distrib]
      map_smul' := fun z μ ↦ by
        simp only [Pi.smul_apply, map_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply,
          Finset.smul_sum] }

theorem pairing_apply (μ w : LatticeLink (ι → ZMod N) ι → A) :
    pairing N τ μ w = ∑ c, τ (μ c * w c) := by
  simp [pairing]

theorem pairing_surjective (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (lam : StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)) :
    pairing N τ (fun c ↦ traceRiesz τ (lam ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) c)) =
      lam := by
  ext1 w
  rw [pairing_apply]
  conv_rhs => rw [← Finset.univ_sum_single w, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← traceDual_apply, traceDual_traceRiesz hfaith]
  rfl

end Embed

/-! ### The linearisation at the flat field in coordinates -/

section Linearisation

theorem matrixAct_single {m n R A : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [AddCommMonoid A] [Module R A] (X : Matrix m n R) (j : n) (v : A) :
    matrixAct X (Pi.single j v) = fun i ↦ X i j • v := by
  funext i
  simp [matrixAct_apply, Pi.single_apply]

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι}

/-- The linearised constraint of an axial field: `Q (E Y) = T Y`. -/
theorem linearAverageC_axialEmbed (Y : Abelian.AxialLink L N o → A) :
    linearAverageC L N (axialEmbed A L N o Y) = matrixAct (Abelian.axialBlockAverage L N o) Y := by
  funext c
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  rw [map_sub, map_linearAverageC, map_axialEmbed, ← Abelian.axialBlockAverage_mulVec]
  simp only [matrixAct_apply, map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, sub_self]

/-- The curl of an axial field: `curl (E Y) = D Y`. -/
theorem curlC_axialEmbed (Y : Abelian.AxialLink L N o → A)
    (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    curlC (Pi.single · 1) (axialEmbed A L N o Y) p = matrixAct (axialCurlMatrix L N o) Y p := by
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  rw [map_sub, map_curlC, map_axialEmbed, ← Abelian.curlMatrix_mulVec,
    ← Abelian.mul_axialExtendMatrix_mulVec]
  simp only [matrixAct_apply, map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, sub_self]

/-- The derivative of the constraint at the flat field is the linearised block average. -/
theorem fderiv_coarseLogC_zero_apply (h : LatticeLink (ι → ZMod (L * N)) ι → A) :
    fderiv ℂ (coarseLogC (A := A) L N) 0 h = linearAverageC L N h :=
  fderiv_apply_eq_of_hasDerivAt_real_line analyticAt_coarseLogC_zero.differentiableAt
    (by simpa using hasDerivAt_coarseLogC_smul_zero (A := A) (L := L) (N := N) h)

/-- **The Hessian of the holomorphic Wilson action at the flat field**:
`f″(0) h k = ∑_p τ (curl h (p) curl k (p))`, for a trace `τ`. -/
theorem fderiv_fderiv_wilsonActionC_zero_apply_apply {X : Type*} [AddCommGroup X] [Fintype X]
    (e : ι → X) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (h k : LatticeLink X ι → A) :
    fderiv ℂ (fderiv ℂ (wilsonActionC e τ (1 : LatticeLink X ι → unitary A))) 0 h k =
      ∑ p : LatticePlaquette X ι, τ (curlC e h p * curlC e k p) := by
  set B := fderiv ℂ (fderiv ℂ (wilsonActionC e τ (1 : LatticeLink X ι → unitary A))) 0
  have hsym : B k h = B h k :=
    ((analyticAt_wilsonActionC e τ
        (1 : LatticeLink X ι → unitary A) 0).contDiffAt.isSymmSndFDerivAt_of_omega).eq k h
  have hp := fderiv_fderiv_wilsonActionC_zero_apply e τ hτ (h + k)
  have hm := fderiv_fderiv_wilsonActionC_zero_apply e τ hτ (h - k)
  simp only [curlC_add, curlC_sub, map_add, map_sub, _root_.add_apply, _root_.sub_apply,
    add_mul, mul_add, sub_mul, mul_sub] at hp hm
  have hc (p : LatticePlaquette X ι) : τ (curlC e k p * curlC e h p) =
      τ (curlC e h p * curlC e k p) := hτ _ _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hc] at hp hm
  rw [hsym] at hp hm
  linear_combination (hp - hm) / 4

theorem map_real_smul_mul (τ : A →L[ℂ] ℂ) (r : ℝ) (x y : A) :
    τ (x * (r • y)) = r * τ (x * y) := by
  rw [mul_smul_comm, ← Complex.coe_smul, map_smul, smul_eq_mul]

theorem map_real_smul_mul' (τ : A →L[ℂ] ℂ) (r : ℝ) (x y : A) :
    τ ((r • x) * y) = r * τ (x * y) := by
  rw [smul_mul_assoc, ← Complex.coe_smul, map_smul, smul_eq_mul]

variable [FiniteDimensional ℂ A] {τ : A →L[ℂ] ℂ}

/-- **The Hessian at the flat field along an axial link** is `Dᵀ D`:
`f″(0) (E Y) (δ_a v) = τ ((Dᵀ D Y)(a) v)`. -/
theorem traceRiesz_hessian_axialEmbed (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (Y : Abelian.AxialLink L N o → A)
    (a : Abelian.AxialLink L N o) :
    traceRiesz τ (fderiv ℂ (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0
        (axialEmbed A L N o Y) ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1) =
      matrixAct ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) Y a := by
  refine traceRiesz_eq_of_forall hfaith fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    fderiv_fderiv_wilsonActionC_zero_apply_apply _ τ hτ, ← axialEmbed_single]
  simp only [curlC_axialEmbed, matrixAct_single, map_real_smul_mul, matrixAct_mul,
    matrixAct_apply (axialCurlMatrix L N o)ᵀ, Finset.sum_mul, map_sum, map_real_smul_mul',
    transpose_apply]

/-- **The multiplier term at the flat field along an axial link** is `Tᵀ`:
`m (Q (δ_a v)) = τ ((Tᵀ μ)(a) v)`. -/
theorem traceRiesz_pairing_fderiv_coarseLogC_zero (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (μ : LatticeLink (ι → ZMod N) ι → A) (a : Abelian.AxialLink L N o) :
    traceRiesz τ (pairing N τ μ ∘L fderiv ℂ (coarseLogC (A := A) L N) 0 ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1) =
      matrixAct (Abelian.axialBlockAverage L N o)ᵀ μ a := by
  refine traceRiesz_eq_of_forall hfaith fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply, fderiv_coarseLogC_zero_apply, ← axialEmbed_single,
    linearAverageC_axialEmbed, pairing_apply, matrixAct_single]
  simp only [map_real_smul_mul, matrixAct_apply, Finset.sum_mul, map_sum, map_real_smul_mul',
    transpose_apply]

end Linearisation

/-! ### The bordered operator and its inverse -/

section BorderedOp

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι}

variable (A L N o) in
/-- **The linearised background-field equations at the flat field**:
`(Y, μ) ↦ (T Y, Dᵀ D Y - Tᵀ μ)`. -/
noncomputable def borderedOp :
    ((Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) →L[ℂ]
      ((LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A)) :=
  ContinuousLinearMap.prod
    (matrixActCLM ℂ (Abelian.axialBlockAverage L N o) ∘L ContinuousLinearMap.fst ℂ _ _)
    (matrixActCLM ℂ ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) ∘L
        ContinuousLinearMap.fst ℂ _ _ -
      matrixActCLM ℂ (Abelian.axialBlockAverage L N o)ᵀ ∘L ContinuousLinearMap.snd ℂ _ _)

variable (A L N o) in
/-- **The inverse of the bordered operator**: `(B, ρ) ↦ (H B + G ρ, Λ B + G' ρ)`. -/
noncomputable def borderedInv :
    ((LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A)) →L[ℂ]
      ((Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :=
  ContinuousLinearMap.prod
    (matrixActCLM ℂ (abelianMinimizer L N o) ∘L ContinuousLinearMap.fst ℂ _ _ +
      matrixActCLM ℂ (axialGreen L N o) ∘L ContinuousLinearMap.snd ℂ _ _)
    (matrixActCLM ℂ (abelianMultiplier L N o) ∘L ContinuousLinearMap.fst ℂ _ _ +
      matrixActCLM ℂ (axialGreenMultiplier L N o) ∘L ContinuousLinearMap.snd ℂ _ _)

theorem borderedOp_apply (x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :
    borderedOp A L N o x = (matrixAct (Abelian.axialBlockAverage L N o) x.1,
      matrixAct ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) x.1 -
        matrixAct (Abelian.axialBlockAverage L N o)ᵀ x.2) :=
  rfl

theorem borderedInv_apply
    (y : (LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A)) :
    borderedInv A L N o y = (matrixAct (abelianMinimizer L N o) y.1 +
        matrixAct (axialGreen L N o) y.2,
      matrixAct (abelianMultiplier L N o) y.1 + matrixAct (axialGreenMultiplier L N o) y.2) :=
  rfl

theorem borderedOp_borderedInv (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (y : (LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A)) :
    borderedOp A L N o (borderedInv A L N o y) = y := by
  obtain ⟨h₁, h₂⟩ := (axialBordered_iff (B := y.1) (ρ := y.2) ho ho').2 ⟨rfl, rfl⟩
  exact Prod.ext h₁ h₂

theorem borderedInv_borderedOp (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :
    borderedInv A L N o (borderedOp A L N o x) = x := by
  obtain ⟨h₁, h₂⟩ := (axialBordered_iff (Y := x.1) (μ := x.2) ho ho').1 ⟨rfl, rfl⟩
  exact Prod.ext h₁.symm h₂.symm

variable (A) in
/-- **The inverse of the bordered operator is bounded uniformly in the volume.** -/
theorem exists_norm_borderedInv_le (L : ℕ) [NeZero L] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], ‖borderedInv A L N o‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_norm_axialBordered_le (o := o) L ho ho'
  refine ⟨2 * C + 1, by positivity, fun N _ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  obtain ⟨h₁, h₂⟩ := h N (A := A) y.1 y.2
  have hy : ‖y.1‖ + ‖y.2‖ ≤ 2 * ‖y‖ := by
    have := norm_fst_le y
    have := norm_snd_le y
    linarith
  rw [borderedInv_apply, Prod.norm_def]
  refine max_le (h₁.trans ?_) (h₂.trans ?_) <;>
  · nlinarith [norm_nonneg y]

end BorderedOp

/-! ### The nonlinear remainder -/

section Remainder

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

theorem norm_localWilson_le {X : Type*} [AddCommGroup X] [Fintype X] (e : ι → X)
    (τ : A →L[ℂ] ℂ) (l : LatticeLink X ι) (Z : LatticeLink X ι → A) {r : ℝ}
    (hr : ∀ l, ‖Z l‖ ≤ r) :
    ‖localWilson e τ l Z‖ ≤ (plaquettesAt ι e l).card * (‖τ‖ * (1 + Real.exp (4 * r))) := by
  rw [← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun p _ ↦ norm_plaquetteTerm_le e τ p Z hr)

theorem norm_single_clm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (l : κ) : ‖ContinuousLinearMap.single ℂ (fun _ : κ ↦ F) l‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [ContinuousLinearMap.single_apply, Pi.norm_single, one_mul]

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι} [FiniteDimensional ℂ A]

variable (A L N o) in
/-- **The nonlinear part of the background-field equations** in axial coordinates
`x = (Y, μ)`: the constraint minus its linearisation, `-i log M(exp (i E Y)) - T Y`, and along
every axial link `a` the Riesz representative of `(f′(E Y) - f″(0) (E Y)) δ_a - m_μ
(Q′(E Y) - Q′(0)) δ_a`, `f` the holomorphic Wilson action, `Q` the constraint and `m_μ` the
multiplier pairing. -/
noncomputable def backgroundRemainder (τ : A →L[ℂ] ℂ)
    (x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :
    (LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A) :=
  (coarseLogC L N (axialEmbed A L N o x.1) - matrixAct (Abelian.axialBlockAverage L N o) x.1,
    fun a ↦ traceRiesz τ
      ((fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) (axialEmbed A L N o x.1) -
          fderiv ℂ (fderiv ℂ
              (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0 (axialEmbed A L N o x.1)) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1 -
      pairing N τ x.2 ∘L (fderiv ℂ (coarseLogC L N) (axialEmbed A L N o x.1) -
          fderiv ℂ (coarseLogC L N) 0) ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1))

variable (A L N o) in
/-- **The background-field equations** in axial coordinates `x = (Y, μ)` for coarse data `b`:
the constraint `-i log M(exp (i E Y)) = b`, and criticality of the holomorphic Wilson action
along every axial link with the multiplier pairing `m_μ`. -/
def IsBackgroundFieldEq (τ : A →L[ℂ] ℂ) (b : LatticeLink (ι → ZMod N) ι → A)
    (x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) : Prop :=
  coarseLogC L N (axialEmbed A L N o x.1) = b ∧ ∀ a : Abelian.AxialLink L N o,
    fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) (axialEmbed A L N o x.1) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1 =
      pairing N τ x.2 ∘L fderiv ℂ (coarseLogC L N) (axialEmbed A L N o x.1) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1

variable {τ : A →L[ℂ] ℂ}

/-- **The background-field equations are `K x + N x = (b, 0)`**, `K` the bordered operator. -/
theorem borderedOp_add_backgroundRemainder_eq_iff (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (b : LatticeLink (ι → ZMod N) ι → A)
    (x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :
    borderedOp A L N o x + backgroundRemainder A L N o τ x = (b, 0) ↔
      IsBackgroundFieldEq A L N o τ b x := by
  have e₁ : (borderedOp A L N o x + backgroundRemainder A L N o τ x).1 =
      coarseLogC L N (axialEmbed A L N o x.1) := by
    simp [borderedOp_apply, backgroundRemainder]
  have e₂ (a : Abelian.AxialLink L N o) :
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
  constructor
  · intro h
    refine ⟨e₁.symm.trans (congrArg Prod.fst h), fun a ↦ ?_⟩
    have h₂ := congrFun (congrArg Prod.snd h) a
    rw [e₂] at h₂
    exact sub_eq_zero.1 ((traceRiesz_eq_zero_iff hfaith).1 h₂)
  · rintro ⟨h₁, h₂⟩
    refine Prod.ext (e₁.trans h₁) (funext fun a ↦ ?_)
    rw [e₂, h₂ a, sub_self, map_zero]
    rfl

theorem backgroundRemainder_zero : backgroundRemainder A L N o τ 0 = 0 := by
  refine Prod.ext ?_ (funext fun a ↦ ?_) <;>
  simp [backgroundRemainder, coarseLogC_zero, matrixAct_zero,
    fderiv_wilsonActionC_zero (Pi.single · (1 : ZMod (L * N))) τ]

/-- **The nonlinear part is analytic** on every ball on which the constraint is. -/
theorem analyticOnNhd_backgroundRemainder {R : ℝ}
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c) (ball 0 R)) :
    AnalyticOnNhd ℂ (backgroundRemainder A L N o τ) (ball 0 R) := by
  have hCpi : AnalyticOnNhd ℂ (coarseLogC (A := A) (ι := ι) L N) (ball 0 R) := fun Z hZ ↦
    analyticAt_pi_iff.2 fun c ↦ hC c Z hZ
  have hC' := hCpi.fderiv
  intro x hx
  have hE : axialEmbed A L N o x.1 ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R := by
    rw [mem_ball_zero_iff] at hx ⊢
    exact ((norm_axialEmbed_le _).trans (norm_fst_le x)).trans_lt hx
  set E := axialEmbed A L N o ∘L
    ContinuousLinearMap.fst ℂ (Abelian.AxialLink L N o → A) (LatticeLink (ι → ZMod N) ι → A)
  have hEa : AnalyticAt ℂ (fun x : (Abelian.AxialLink L N o → A) ×
      (LatticeLink (ι → ZMod N) ι → A) ↦ axialEmbed A L N o x.1) x := E.analyticAt x
  refine AnalyticAt.prod ?_ (analyticAt_pi_iff.2 fun a ↦ ?_)
  · exact (AnalyticAt.comp (g := coarseLogC L N) (f := fun x : (Abelian.AxialLink L N o → A) ×
      (LatticeLink (ι → ZMod N) ι → A) ↦ axialEmbed A L N o x.1) (hCpi _ hE) hEa).sub
      ((matrixActCLM ℂ (Abelian.axialBlockAverage L N o) ∘L
        ContinuousLinearMap.fst ℂ _ _).analyticAt x)
  · set S := ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ A) a.1
    have h₁ : AnalyticAt ℂ (fun x : (Abelian.AxialLink L N o → A) ×
        (LatticeLink (ι → ZMod N) ι → A) ↦
          fderiv ℂ (wilsonActionC (Γ := unitary A)
              (Pi.single · 1) τ 1) (axialEmbed A L N o x.1)) x :=
      AnalyticAt.comp (g := fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1))
        (f := fun x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
          axialEmbed A L N o x.1) (analyticAt_wilsonActionC (Γ := unitary A) _ τ 1 _).fderiv hEa
    have h₂ : AnalyticAt ℂ (fun x : (Abelian.AxialLink L N o → A) ×
        (LatticeLink (ι → ZMod N) ι → A) ↦ fderiv ℂ (fderiv ℂ
          (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0 (axialEmbed A L N o x.1)) x :=
      (fderiv ℂ (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0 ∘L E).analyticAt x
    have h₃ : AnalyticAt ℂ (fun x : (Abelian.AxialLink L N o → A) ×
        (LatticeLink (ι → ZMod N) ι → A) ↦ (fderiv ℂ (coarseLogC L N)
          (axialEmbed A L N o x.1) - fderiv ℂ (coarseLogC L N) 0) ∘L S) x :=
      (((ContinuousLinearMap.compL ℂ A (LatticeLink (ι → ZMod (L * N)) ι → A)
        (LatticeLink (ι → ZMod N) ι → A)).flip S).analyticAt _).comp
        ((AnalyticAt.comp (g := fderiv ℂ (coarseLogC L N)) (f := fun x : (Abelian.AxialLink L N o →
          A) × (LatticeLink (ι → ZMod N) ι → A) ↦ axialEmbed A L N o x.1) (hC' _ hE) hEa).sub
            (analyticAt_const (v := fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0)))
    have h₄ : AnalyticAt ℂ (fun x : (Abelian.AxialLink L N o → A) ×
        (LatticeLink (ι → ZMod N) ι → A) ↦ pairing N τ x.2) x :=
      (pairing N τ ∘L ContinuousLinearMap.snd ℂ _ _).analyticAt x
    have hW := (((ContinuousLinearMap.compL ℂ A (LatticeLink (ι → ZMod (L * N)) ι → A) ℂ).flip
      S).analyticAt _).comp (h₁.sub h₂)
    have hM := (ContinuousLinearMap.analyticAt_bilinear
      (ContinuousLinearMap.compL ℂ A (LatticeLink (ι → ZMod N) ι → A) ℂ) _).comp (h₄.prod h₃)
    exact ((traceRiesz τ).analyticAt _).comp (hW.sub hM)

omit [FiniteDimensional ℂ A] in
theorem norm_traceDual_mul_sub_mul_le (τ : A →L[ℂ] ℂ) (p q r s : A) :
    ‖τ (p * r) - τ (q * s)‖ ≤ ‖τ‖ * (‖p - q‖ * ‖r‖ + ‖q‖ * ‖r - s‖) := by
  have hsplit : p * r - q * s = (p - q) * r + q * (r - s) := by
    rw [sub_mul, mul_sub]
    abel
  rw [← map_sub, hsplit]
  exact (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_nonneg _))

section Bounds

variable {R : ℝ}
  (hC : ∀ c, AnalyticOnNhd ℂ
    (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c) (ball 0 R))
  (hCb : ∀ c, ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
    ‖coarseLogC L N Z c‖ ≤ 1)

omit [FiniteDimensional ℂ A] in
include hC in
theorem fderiv_coarseLogC_apply_apply {W : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hW : W ∈ ball 0 R) (h : LatticeLink (ι → ZMod (L * N)) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) :
    fderiv ℂ (coarseLogC L N) W h c = fderiv ℂ (fun Z ↦ coarseLogC L N Z c) W h := by
  rw [fderiv_apply (differentiableAt_pi.2 fun c ↦ (hC c W hW).differentiableAt) c]
  rfl

include hC hCb in
/-- **The constraint component of the remainder**: `‖N₁ x - N₁ x'‖ ≤ 8 / R² ρ ‖E Y - E Y'‖`. -/
theorem norm_backgroundRemainder_fst_sub_le (hR : 0 < R)
    {x x' : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)} {ρ : ℝ}
    (hρ : ρ ≤ R / 4) (hZ : ‖axialEmbed A L N o x.1‖ ≤ ρ) (hZ' : ‖axialEmbed A L N o x'.1‖ ≤ ρ) :
    ‖(backgroundRemainder A L N o τ x - backgroundRemainder A L N o τ x').1‖ ≤
      8 / R ^ 2 * ρ * ‖axialEmbed A L N o x.1 - axialEmbed A L N o x'.1‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hZ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
  have h0 : (0 : LatticeLink (ι → ZMod (L * N)) ι → A) ∈ ball 0 R := mem_ball_self (by linarith)
  have hlin : fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0
      (axialEmbed A L N o x.1 - axialEmbed A L N o x'.1) =
        matrixAct (Abelian.axialBlockAverage L N o) x.1 c -
          matrixAct (Abelian.axialBlockAverage L N o) x'.1 c := by
    rw [← fderiv_coarseLogC_apply_apply hC h0, ← map_sub, fderiv_coarseLogC_zero_apply,
      linearAverageC_axialEmbed, matrixAct_sub, Pi.sub_apply]
  have hrem := norm_sub_sub_fderiv_zero_le hR (hC c) (hCb c) hρ hZ hZ'
  rw [mul_one] at hrem
  refine le_of_eq_of_le ?_ hrem
  rw [hlin]
  simp only [backgroundRemainder, Prod.fst_sub, Pi.sub_apply]
  congr 1
  abel

include hC in
/-- **The multiplier term near a link**: outside the blocks within `2 d L + 2 L` of the link the
derivative of the constraint along the link vanishes, and on them it is `O(‖Z‖)`. -/
theorem pairing_comp_fderiv_coarseLogC_apply (hR : 0 < R) {Z : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hZ : ‖Z‖ ≤ R / 4) (μ : LatticeLink (ι → ZMod N) ι → A)
    (l : LatticeLink (ι → ZMod (L * N)) ι) (v : A) :
    (pairing N τ μ ∘L (fderiv ℂ (coarseLogC L N) Z - fderiv ℂ (coarseLogC L N) 0) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l) v =
      ∑ c ∈ Finset.univ.filter (fun c : LatticeLink (ι → ZMod N) ι ↦
        torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L),
        τ (μ c * (fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z (Pi.single l v) -
          fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0 (Pi.single l v))) := by
  have hZb : Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R :=
    mem_ball_zero_iff.2 (by linarith)
  have h0 : (0 : LatticeLink (ι → ZMod (L * N)) ι → A) ∈ ball 0 R := mem_ball_self hR
  have hloc (c : LatticeLink (ι → ZMod N) ι)
      (hc : ¬ torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L)
      {W : LatticeLink (ι → ZMod (L * N)) ι → A} (hW : W ∈ ball 0 R) :
      fderiv ℂ (fun Z ↦ coarseLogC L N Z c) W (Pi.single l v) = 0 := by
    have := fderiv_comp_single_eq_zero (hC c W hW).differentiableAt
      (fun b ↦ coarseLogC_add_single_of_lt W c b (not_le.1 hc))
    exact congrArg (fun φ ↦ φ v) this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, pairing_apply,
    _root_.sub_apply, Pi.sub_apply, fderiv_coarseLogC_apply_apply hC hZb,
    fderiv_coarseLogC_apply_apply hC h0]
  refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rw [hloc c hc hZb, hloc c hc h0, sub_self, mul_zero, map_zero]

include hC hCb in
/-- **The multiplier term of the remainder**: `‖m_μ (Q′(Z) - Q′(0)) δ_l - m_μ' (Q′(Z') - Q′(0)) δ_l‖
≤ Cnt ‖τ‖ 16 / R² ρ δ` for `‖Z‖, ‖Z'‖, ‖μ'‖ ≤ ρ ≤ R / 4` and `‖μ - μ'‖, ‖Z - Z'‖ ≤ δ`. -/
theorem norm_pairing_comp_fderiv_coarseLogC_sub_le (hR : 0 < R) {Cnt : ℝ}
    (hCnt : ∀ y : ι → ZMod (L * N), ((Finset.univ.filter fun c : LatticeLink (ι → ZMod N) ι ↦
      torusDist y (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L).card : ℝ) ≤
        Cnt)
    {ρ δ : ℝ} (hρ : ρ ≤ R / 4) {Z Z' : LatticeLink (ι → ZMod (L * N)) ι → A} (hZ : ‖Z‖ ≤ ρ)
    (hZ' : ‖Z'‖ ≤ ρ) (hZZ : ‖Z - Z'‖ ≤ δ) {μ μ' : LatticeLink (ι → ZMod N) ι → A}
    (hμ' : ‖μ'‖ ≤ ρ) (hμμ : ‖μ - μ'‖ ≤ δ) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖pairing N τ μ ∘L (fderiv ℂ (coarseLogC L N) Z - fderiv ℂ (coarseLogC L N) 0) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l -
      pairing N τ μ' ∘L (fderiv ℂ (coarseLogC L N) Z' - fderiv ℂ (coarseLogC L N) 0) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l‖ ≤
      Cnt * ‖τ‖ * (16 / R ^ 2) * ρ * δ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hZ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hZZ
  have hCnt0 : 0 ≤ Cnt := (Nat.cast_nonneg _).trans (hCnt 0)
  have hZ4 : ‖Z‖ ≤ R / 4 := hZ.trans hρ
  have hZ4' : ‖Z'‖ ≤ R / 4 := hZ'.trans hρ
  have h04 : ‖(0 : LatticeLink (ι → ZMod (L * N)) ι → A)‖ ≤ R / 4 := by
    rw [norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [_root_.sub_apply, pairing_comp_fderiv_coarseLogC_apply hC hR hZ4,
    pairing_comp_fderiv_coarseLogC_apply hC hR hZ4', ← Finset.sum_sub_distrib]
  set T := Finset.univ.filter fun c : LatticeLink (ι → ZMod N) ι ↦
    torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L
  have hterm (c : LatticeLink (ι → ZMod N) ι) :
      ‖τ (μ c * (fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z (Pi.single l v) -
          fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0 (Pi.single l v))) -
        τ (μ' c * (fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z' (Pi.single l v) -
          fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0 (Pi.single l v)))‖ ≤
        ‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖ := by
    have hu := norm_fderiv_sub_fderiv_le_of_ball_zero hR (hC c) (hCb c) hZ4 h04
    have huu := norm_fderiv_sub_fderiv_le_of_ball_zero hR (hC c) (hCb c) hZ4 hZ4'
    rw [sub_zero, mul_one] at hu
    rw [mul_one] at huu
    have hu' : ‖fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z (Pi.single l v) -
        fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0 (Pi.single l v)‖ ≤ 8 / R ^ 2 * ρ * ‖v‖ := by
      rw [← _root_.sub_apply]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hu (norm_nonneg _))).trans ?_
      rw [Pi.norm_single]
      gcongr
    have huu' : ‖(fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z (Pi.single l v) -
        fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0 (Pi.single l v)) -
          (fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z' (Pi.single l v) -
            fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0 (Pi.single l v))‖ ≤
        8 / R ^ 2 * δ * ‖v‖ := by
      rw [sub_sub_sub_cancel_right, ← _root_.sub_apply]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right huu (norm_nonneg _))).trans ?_
      rw [Pi.norm_single]
      gcongr
    have h₁ : ‖μ c - μ' c‖ ≤ δ := (norm_le_pi_norm (μ - μ') c).trans hμμ
    have h₂ : ‖μ' c‖ ≤ ρ := (norm_le_pi_norm μ' c).trans hμ'
    refine (norm_traceDual_mul_sub_mul_le τ _ _ _ _).trans ?_
    calc ‖τ‖ * (‖μ c - μ' c‖ * ‖fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z (Pi.single l v) -
          fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0 (Pi.single l v)‖ + ‖μ' c‖ *
          ‖(fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z (Pi.single l v) -
            fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0 (Pi.single l v)) -
          (fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z' (Pi.single l v) -
            fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0 (Pi.single l v))‖)
        ≤ ‖τ‖ * (δ * (8 / R ^ 2 * ρ * ‖v‖) + ρ * (8 / R ^ 2 * δ * ‖v‖)) := by
          gcongr
      _ = ‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖ := by ring
  calc _ ≤ T.card • (‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hterm c)
    _ = T.card * (‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖) := nsmul_eq_mul _ _
    _ ≤ Cnt * (‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖) := by
        gcongr
        exact hCnt l.site
    _ = Cnt * ‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖ := by ring

end Bounds

omit [FiniteDimensional ℂ A] in
/-- **The Wilson term of the remainder**: `‖(f_l′(Z) - f_l′(Z') - f_l″(0) (Z - Z')) δ_l‖ ≤
8 (2 MW / R) / (R / 2)² ρ ‖Z - Z'‖` for `‖Z‖, ‖Z'‖ ≤ ρ ≤ R / 8`, `MW` a bound of the local
Wilson action `f_l` on the ball of radius `R`. -/
theorem norm_fderiv_localWilson_remainder_le {X : Type*} [AddCommGroup X] [Fintype X]
    [DecidableEq X] (e : ι → X) (τ : A →L[ℂ] ℂ) (l : LatticeLink X ι) {R MW ρ : ℝ} (hR : 0 < R)
    (hW : ∀ Z ∈ ball (0 : LatticeLink X ι → A) R, ‖localWilson e τ l Z‖ ≤ MW)
    (hρ : ρ ≤ R / 8) {Z Z' : LatticeLink X ι → A} (hZ : ‖Z‖ ≤ ρ) (hZ' : ‖Z'‖ ≤ ρ) :
    ‖(fderiv ℂ (localWilson e τ l) Z - fderiv ℂ (localWilson e τ l) Z' -
        fderiv ℂ (fderiv ℂ (localWilson e τ l)) 0 (Z - Z')) ∘L
          ContinuousLinearMap.single ℂ (fun _ ↦ A) l‖ ≤
      8 * (2 * MW / R) / (R / 2) ^ 2 * ρ * ‖Z - Z'‖ := by
  have hgan : AnalyticOnNhd ℂ (fderiv ℂ (localWilson e τ l)) (ball 0 (R / 2)) := fun z _ ↦
    (analyticAt_localWilson e τ l z).fderiv
  have hgb : ∀ z ∈ ball (0 : LatticeLink X ι → A) (R / 2),
      ‖fderiv ℂ (localWilson e τ l) z‖ ≤ 2 * MW / R := fun z hz ↦
    norm_fderiv_le_of_ball_zero hR (fun w _ ↦
      (analyticAt_localWilson e τ l w).differentiableAt.differentiableWithinAt) hW
      (mem_ball_zero_iff.1 hz).le
  have hrem := norm_sub_sub_fderiv_zero_le (half_pos hR) hgan hgb
    (by linarith : ρ ≤ R / 2 / 4) hZ hZ'
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hMW : 0 ≤ 8 * (2 * MW / R) / (R / 2) ^ 2 * ρ * ‖Z - Z'‖ := (norm_nonneg _).trans hrem
  calc _ ≤ 8 * (2 * MW / R) / (R / 2) ^ 2 * ρ * ‖Z - Z'‖ * 1 :=
        mul_le_mul hrem (norm_single_clm_le l) (norm_nonneg _) hMW
    _ = _ := mul_one _

/-- The Euler–Lagrange component of the difference of the remainders. -/
theorem backgroundRemainder_snd_sub_apply
    (x x' : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A))
    (a : Abelian.AxialLink L N o) :
    (backgroundRemainder A L N o τ x - backgroundRemainder A L N o τ x').2 a =
      traceRiesz τ ((fderiv ℂ (localWilson (Pi.single · 1) τ a.1) (axialEmbed A L N o x.1) -
          fderiv ℂ (localWilson (Pi.single · 1) τ a.1) (axialEmbed A L N o x'.1) -
          fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ a.1)) 0
            (axialEmbed A L N o x.1 - axialEmbed A L N o x'.1)) ∘L
            ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1 -
        (pairing N τ x.2 ∘L (fderiv ℂ (coarseLogC L N) (axialEmbed A L N o x.1) -
            fderiv ℂ (coarseLogC L N) 0) ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1 -
          pairing N τ x'.2 ∘L (fderiv ℂ (coarseLogC L N) (axialEmbed A L N o x'.1) -
            fderiv ℂ (coarseLogC L N) 0) ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1)) := by
  simp only [backgroundRemainder, Prod.snd_sub, Pi.sub_apply, ← map_sub]
  congr 1
  simp only [ContinuousLinearMap.sub_comp, map_sub, fderiv_wilsonActionC_comp_single,
    fderiv_fderiv_wilsonActionC_apply_comp_single]
  abel

/-- **The quadratic Lipschitz bound of the nonlinear part**, in sup norms: on the ball of radius
`R / 8`, `‖N x - N x'‖ ≤ C max (‖x‖, ‖x'‖) ‖x - x'‖` with `C` depending only on the radius `R` of
a ball on which every constraint component is analytic and bounded by `1`, on a bound `MW` of
the local Wilson actions there, on a bound `Cnt` of the number of blocks within `2 d L + 2 L` of
a site, and on `τ`. The proof is local: by `coarseLogC_add_single_of_lt` and
`fderiv_wilsonActionC_comp_single` only those blocks and the local Wilson action of the link
enter, and each is controlled by the dimension-free Cauchy estimates
(`norm_sub_sub_fderiv_zero_le`, `norm_fderiv_sub_fderiv_le_of_ball_zero`). -/
theorem norm_backgroundRemainder_sub_le {R MW Cnt : ℝ} (hR : 0 < R)
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c) (ball 0 R))
    (hCb : ∀ c, ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      ‖coarseLogC L N Z c‖ ≤ 1)
    (hMW : 0 ≤ MW) (hW : ∀ l, ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      ‖localWilson (Pi.single · 1) τ l Z‖ ≤ MW)
    (hCnt : ∀ y : ι → ZMod (L * N), ((Finset.univ.filter fun c : LatticeLink (ι → ZMod N) ι ↦
      torusDist y (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L).card : ℝ) ≤
        Cnt)
    {x x' : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)}
    (hx : ‖x‖ ≤ R / 8) (hx' : ‖x'‖ ≤ R / 8) :
    ‖backgroundRemainder A L N o τ x - backgroundRemainder A L N o τ x'‖ ≤
      max (8 / R ^ 2) (‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 +
        Cnt * ‖τ‖ * (16 / R ^ 2))) * max ‖x‖ ‖x'‖ * ‖x - x'‖ := by
  set ρ := max ‖x‖ ‖x'‖
  have hρ : ρ ≤ R / 8 := max_le hx hx'
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans (le_max_left _ _)
  have hZ : ‖axialEmbed A L N o x.1‖ ≤ ρ :=
    ((norm_axialEmbed_le _).trans (norm_fst_le x)).trans (le_max_left _ _)
  have hZ' : ‖axialEmbed A L N o x'.1‖ ≤ ρ :=
    ((norm_axialEmbed_le _).trans (norm_fst_le x')).trans (le_max_right _ _)
  have hZZ : ‖axialEmbed A L N o x.1 - axialEmbed A L N o x'.1‖ ≤ ‖x - x'‖ := by
    rw [← map_sub]
    exact (norm_axialEmbed_le _).trans (norm_fst_le (x - x'))
  have hμ : ‖x.2 - x'.2‖ ≤ ‖x - x'‖ := norm_snd_le (x - x')
  have hμ' : ‖x'.2‖ ≤ ρ := (norm_snd_le x').trans (le_max_right _ _)
  have hxx : 0 ≤ ‖x - x'‖ := norm_nonneg _
  have hcW : 0 ≤ 8 * (2 * MW / R) / (R / 2) ^ 2 * ρ :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg zero_le_two hMW)
      hR.le)) (sq_nonneg _)) hρ0
  have hK0 : 0 ≤ max (8 / R ^ 2) (‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 +
      Cnt * ‖τ‖ * (16 / R ^ 2))) * ρ * ‖x - x'‖ :=
    mul_nonneg (mul_nonneg (le_max_of_le_left (by positivity)) hρ0) hxx
  rw [Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg hK0).2 fun a ↦ ?_)
  · refine (norm_backgroundRemainder_fst_sub_le hC hCb hR (by linarith) hZ hZ').trans ?_
    calc 8 / R ^ 2 * ρ * ‖axialEmbed A L N o x.1 - axialEmbed A L N o x'.1‖
        ≤ 8 / R ^ 2 * ρ * ‖x - x'‖ := by gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [backgroundRemainder_snd_sub_apply]
    have hWd := norm_fderiv_localWilson_remainder_le (Pi.single · 1) τ a.1 hR (hW a.1) hρ hZ hZ'
    have hMd := norm_pairing_comp_fderiv_coarseLogC_sub_le (τ := τ) hC hCb hR hCnt (by linarith)
      hZ hZ' hZZ hμ' hμ a.1
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hWd.trans (mul_le_mul_of_nonneg_left hZZ hcW)) hMd))
        (norm_nonneg _))).trans ?_
    calc ‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 * ρ * ‖x - x'‖ +
          Cnt * ‖τ‖ * (16 / R ^ 2) * ρ * ‖x - x'‖)
        = ‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 + Cnt * ‖τ‖ * (16 / R ^ 2)) * ρ *
            ‖x - x'‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Remainder

/-! ### The volume-uniform background field -/

section Main

variable {ι A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype ι] [LinearOrder ι]
  {o : List ι}

variable (A o) in
/-- **The remainder is analytic and quadratically Lipschitz on a ball independent of the
volume**: there are `R > 0` and `C ≥ 0` depending on `d`, `L`, `A` and `τ` only such that on
every torus every constraint component is analytic on the ball of radius `R`, the nonlinear
part of the background-field equations is analytic on the ball of radius `R / 4`, and
`‖N x - N x'‖ ≤ C max (‖x‖, ‖x'‖) ‖x - x'‖` on the ball of radius `R / 8`. -/
theorem exists_backgroundRemainder_lipschitz (L : ℕ) [NeZero L] (τ : A →L[ℂ] ℂ) :
    ∃ R CN : ℝ, 0 < R ∧ 0 ≤ CN ∧ ∀ (N : ℕ) [NeZero N],
      (∀ c, AnalyticOnNhd ℂ
        (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c) (ball 0 R)) ∧
      AnalyticOnNhd ℂ (backgroundRemainder A L N o τ) (ball 0 (R / 4)) ∧
      ∀ x ∈ closedBall (0 : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A))
          (R / 4 / 2), ∀ x' ∈ closedBall (0 : (Abelian.AxialLink L N o → A) ×
            (LatticeLink (ι → ZMod N) ι → A)) (R / 4 / 2),
        ‖backgroundRemainder A L N o τ x - backgroundRemainder A L N o τ x'‖ ≤
          CN * max ‖x‖ ‖x'‖ * ‖x - x'‖ := by
  obtain ⟨R, hR, hC⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  set d := Fintype.card ι
  set MW : ℝ := (d * d * (d + 1) : ℝ) * (‖τ‖ * (1 + Real.exp (4 * R)))
  set Cnt : ℝ := d * (Real.exp (2 * d * L + 2 * L) * (2 / (1 - Real.exp (-1))) ^ d)
  refine ⟨R, max (8 / R ^ 2) (‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 +
    Cnt * ‖τ‖ * (16 / R ^ 2))), hR, le_max_of_le_left (by positivity),
    fun N _ ↦ ⟨fun c ↦ (hC N c).1, ?_, fun x hx x' hx' ↦ ?_⟩⟩
  · exact (analyticOnNhd_backgroundRemainder fun c ↦ (hC N c).1).mono
      (ball_subset_ball (by linarith))
  · rw [mem_closedBall_zero_iff] at hx hx'
    refine norm_backgroundRemainder_sub_le hR (fun c ↦ (hC N c).1) (fun c ↦ (hC N c).2)
      (by positivity) (fun l Z hZ ↦ ?_)
      (fun y ↦ Abelian.card_filter_torusDist_center_le y _) (by linarith) (by linarith)
    have hr : ∀ l', ‖Z l'‖ ≤ R := fun l' ↦
      (norm_le_pi_norm Z l').trans (mem_ball_zero_iff.1 hZ).le
    refine (norm_localWilson_le _ τ l Z hr).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast card_plaquettesAt_le l

/-- **The volume-uniform background field** (T. Bałaban, CMP 102 (1985), the contraction
argument for Theorem 1 with the bounds (7)–(10), one averaging step on the torus `(ℤ/LN)^ι`).
For a faithful trace `τ` on a finite-dimensional C⋆-algebra `A` (`A = M_n(ℂ)`, `τ = Tr`: the
gauge group `U(n)`) and an ordering `o` of all directions there are `ε, r > 0` and `C ≥ 0`,
depending on `d`, `L`, `A` and `τ` only, such that on every torus there is `ξ = (Y, μ)`,
analytic on the ball of radius `ε` of the coarse data in the supremum norm, with: for every
complex `b` with `‖b‖ < ε`, `ξ b` solves the background-field equations
(`IsBackgroundFieldEq`: the constraint `-i log M(exp (i E Y)) = b` and criticality along every
axial link with multiplier pairing `m_μ`), `‖ξ b‖ ≤ C ‖b‖`,
`‖ξ b - (H b, Λ b)‖ ≤ C ‖b‖²` (`borderedInv`, the inverse of the linearised equations), and
`ξ b` is the only solution in the closed ball of radius `r`. -/
theorem exists_uniform_backgroundField (L : ℕ) [NeZero L] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ ε r C : ℝ, 0 < ε ∧ 0 < r ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N],
      ∃ ξ : (LatticeLink (ι → ZMod N) ι → A) →
          (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A),
        AnalyticOnNhd ℂ ξ (ball 0 ε) ∧ ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε,
          IsBackgroundFieldEq A L N o τ b (ξ b) ∧ ‖ξ b‖ ≤ C * ‖b‖ ∧
          ‖ξ b - borderedInv A L N o (b, 0)‖ ≤ C * ‖b‖ ^ 2 ∧
          ∀ x ∈ closedBall (0 : (Abelian.AxialLink L N o → A) ×
              (LatticeLink (ι → ZMod N) ι → A)) r,
            IsBackgroundFieldEq A L N o τ b x → x = ξ b := by
  obtain ⟨CK, hCK, hK⟩ := exists_norm_borderedInv_le A (o := o) L ho ho'
  obtain ⟨R, CN, hR, hCN, hN⟩ := exists_backgroundRemainder_lipschitz A o L τ
  set ε := min (R / 4 / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨ε, 2 * CK * ε, max (2 * CK) (4 * CK ^ 3 * CN), hε0, by positivity,
    le_max_of_le_left (by positivity), fun N _ ↦ ?_⟩
  obtain ⟨-, hNan, hNlip⟩ := hN N
  obtain ⟨ξ, hξan, hξ⟩ := exists_analyticOnNhd_solution_add (borderedOp A L N o)
    (borderedInv A L N o) (borderedOp_borderedInv ho ho') (borderedInv_borderedOp ho ho') hCK hCN
    (by positivity : 0 < R / 4) (hK N) backgroundRemainder_zero hNan hNlip
  have hnorm (b : LatticeLink (ι → ZMod N) ι → A) :
      ‖((b, 0) : (LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A))‖ = ‖b‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  have hmaps : Set.MapsTo (fun b : LatticeLink (ι → ZMod N) ι → A ↦
      ((b, 0) : (LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A)))
        (ball 0 ε) (ball 0 ε) := fun b hb ↦ by
    rw [mem_ball_zero_iff] at hb ⊢
    rw [hnorm]
    exact hb
  have hinl : AnalyticOnNhd ℂ (fun b : LatticeLink (ι → ZMod N) ι → A ↦
      ((b, 0) : (LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A))) (ball 0 ε) :=
    analyticOnNhd_id.prod analyticOnNhd_const
  refine ⟨fun b ↦ ξ (b, 0), hξan.comp hinl hmaps, fun b hb ↦ ?_⟩
  have hb' : ((b, 0) : (LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A)) ∈
      ball 0 ε := by
    rw [mem_ball_zero_iff, hnorm]
    exact mem_ball_zero_iff.1 hb
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hξ _ hb'
  rw [hnorm] at h₂ h₃
  refine ⟨(borderedOp_add_backgroundRemainder_eq_iff hτ hfaith b _).1 h₁,
    h₂.trans (by gcongr; exact le_max_left _ _), h₃.trans (by gcongr; exact le_max_right _ _),
    fun x hx hxb ↦ h₄ x hx ((borderedOp_add_backgroundRemainder_eq_iff hτ hfaith b x).2 hxb)⟩

end Main

/-! ### The axial formulation, the charts and the linearisation -/

section Axial

variable {ι A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype ι] [LinearOrder ι]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι} {τ : A →L[ℂ] ℂ}

omit [FiniteDimensional ℂ A] in
theorem axialEmbed_eq_sum (Y : Abelian.AxialLink L N o → A) :
    axialEmbed A L N o Y = ∑ a, Pi.single a.1 (Y a) := by
  conv_lhs => rw [← Finset.univ_sum_single Y]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ axialEmbed_single a (Y a)

omit [FiniteDimensional ℂ A] in
theorem fderiv_axialWilson_eq (Z : axialFields A L N o) :
    fderiv ℂ (axialWilson A L N o τ) Z =
      fderiv ℂ (wilsonActionC (Γ := unitary A)
          (Pi.single · 1) τ 1) Z ∘L (axialFields A L N o).subtypeL :=
  ((analyticAt_wilsonActionC (Γ := unitary A) _ τ 1 _).differentiableAt.hasFDerivAt.comp Z
    (axialFields A L N o).subtypeL.hasFDerivAt).fderiv

omit [FiniteDimensional ℂ A] in
theorem fderiv_axialConstraint_eq {Z : axialFields A L N o}
    (hZ : DifferentiableAt ℂ (coarseLogC (A := A) (ι := ι) L N) Z) :
    fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) Z =
      fderiv ℂ (coarseLogC L N) Z ∘L (axialFields A L N o).subtypeL :=
  (hZ.hasFDerivAt.comp Z (axialFields A L N o).subtypeL.hasFDerivAt).fderiv

/-- **The background-field equations in coordinates are those of the axial gauge**: the
constraint and the criticality on the axial fields with multiplier `m_μ`
(`IsBackgroundFieldChart`), wherever the constraint is differentiable. -/
theorem isBackgroundFieldEq_iff_axial (b : LatticeLink (ι → ZMod N) ι → A)
    (x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A))
    (hx : DifferentiableAt ℂ (coarseLogC (A := A) (ι := ι) L N) (axialEmbed A L N o x.1)) :
    IsBackgroundFieldEq A L N o τ b x ↔
      axialConstraint A L N o (coarseLogC L N)
          ⟨axialEmbed A L N o x.1, axialEmbed_mem_axialFields x.1⟩ = b ∧
        fderiv ℂ (axialWilson A L N o τ) ⟨axialEmbed A L N o x.1, axialEmbed_mem_axialFields x.1⟩ =
          pairing N τ x.2 ∘L fderiv ℂ (axialConstraint A L N o (coarseLogC L N))
            ⟨axialEmbed A L N o x.1, axialEmbed_mem_axialFields x.1⟩ := by
  rw [fderiv_axialWilson_eq, fderiv_axialConstraint_eq hx]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h a ↦ ?_⟩
  · ext1 k
    have hk : (k : LatticeLink (ι → ZMod (L * N)) ι → A) =
        ∑ a : Abelian.AxialLink L N o, Pi.single a.1 ((k : LatticeLink (ι → ZMod (L * N)) ι → A)
          a.1) := by
      rw [← axialEmbed_eq_sum, axialEmbed_restrict k.2]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [hk, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg
      (fun φ : A →L[ℂ] ℂ ↦ φ ((k : LatticeLink (ι → ZMod (L * N)) ι → A) a.1)) (h a)
  · ext1 v
    have hmem : (Pi.single a.1 v : LatticeLink (ι → ZMod (L * N)) ι → A) ∈
        axialFields A L N o := by
      rw [← axialEmbed_single]
      exact axialEmbed_mem_axialFields _
    simpa using congrArg (fun φ ↦ φ ⟨Pi.single a.1 v, hmem⟩) h

/-- **Every chart is the volume-uniform background field near the flat field**: a solution `ξ`
of the background-field equations on a ball, analytic with `‖ξ b‖ ≤ C ‖b‖`, agrees near `0`
with every chart of the constrained critical points (`IsBackgroundFieldChart`). -/
theorem IsBackgroundFieldChart.eventually_eq_of_isBackgroundFieldEq
    {ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hψ : IsBackgroundFieldChart A L N o τ ψ)
    {ξ : (LatticeLink (ι → ZMod N) ι → A) →
      (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)} {ε C : ℝ}
    (hε : 0 < ε) (hξan : AnalyticOnNhd ℂ ξ (ball 0 ε))
    (hξ : ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε,
      IsBackgroundFieldEq A L N o τ b (ξ b) ∧ ‖ξ b‖ ≤ C * ‖b‖) :
    ∀ᶠ b in 𝓝 0, ψ b = (⟨axialEmbed A L N o (ξ b).1, axialEmbed_mem_axialFields _⟩,
      pairing N τ (ξ b).2) := by
  have hξ0 : ξ 0 = 0 := norm_le_zero_iff.1 (by simpa using (hξ 0 (mem_ball_self hε)).2)
  have hcont : ContinuousAt ξ 0 := (hξan 0 (mem_ball_self hε)).continuousAt
  have hE : Tendsto (fun b ↦ axialEmbed A L N o (ξ b).1) (𝓝 0) (𝓝 0) := by
    have := ((axialEmbed A L N o ∘L ContinuousLinearMap.fst ℂ _ _).continuous.tendsto
      (ξ 0)).comp hcont
    simpa [Function.comp_def, hξ0] using this
  have hP : Tendsto (fun b ↦ pairing N τ (ξ b).2) (𝓝 0) (𝓝 0) := by
    have := ((pairing N τ ∘L ContinuousLinearMap.snd ℂ _ _).continuous.tendsto (ξ 0)).comp hcont
    simpa [Function.comp_def, hξ0] using this
  have hΦ : Tendsto (fun b ↦ (b, ((⟨axialEmbed A L N o (ξ b).1, axialEmbed_mem_axialFields _⟩ :
      axialFields A L N o), pairing N τ (ξ b).2))) (𝓝 0) (𝓝 ((0, (0, 0)) :
        (LatticeLink (ι → ZMod N) ι → A) × (axialFields A L N o ×
          StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)))) :=
    tendsto_id.prodMk_nhds ((tendsto_subtype_rng.2 hE).prodMk_nhds hP)
  have hC0 : ∀ᶠ b in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → A),
      DifferentiableAt ℂ (coarseLogC (A := A) (ι := ι) L N) (axialEmbed A L N o (ξ b).1) :=
    (hE.eventually analyticAt_coarseLogC_zero.eventually_analyticAt).mono fun _ h ↦
      h.differentiableAt
  filter_upwards [hΦ.eventually hψ.2.2.2, hC0, ball_mem_nhds _ hε] with b h₁ h₂ h₃
  exact h₁.1 ((isBackgroundFieldEq_iff_axial b (ξ b) h₂).1 (hξ b h₃).1)

omit [FiniteDimensional ℂ A] in
/-- The linearised background field in coordinates is the abelian background field. -/
theorem axialEmbed_borderedInv_fst (b : LatticeLink (ι → ZMod N) ι → A) :
    axialEmbed A L N o (borderedInv A L N o (b, 0)).1 = abelianBackground L N o b := by
  rw [borderedInv_apply]
  simp only [matrixAct_zero, add_zero]
  funext l
  by_cases h : l ∈ Abelian.treeLinks L N o
  · simp [axialEmbed_apply_of_mem _ h, abelianBackground, h]
  · rw [show l = (⟨l, h⟩ : Abelian.AxialLink L N o).1 from rfl, axialEmbed_apply_val,
      abelianBackground_apply_val]

omit [FiniteDimensional ℂ A] in
theorem norm_axialEmbed_sub_abelianBackground_le (b : LatticeLink (ι → ZMod N) ι → A)
    (x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :
    ‖axialEmbed A L N o x.1 - abelianBackground L N o b‖ ≤
      ‖x - borderedInv A L N o (b, 0)‖ := by
  rw [← axialEmbed_borderedInv_fst, ← map_sub, ← Prod.fst_sub]
  exact (norm_axialEmbed_le _).trans (norm_fst_le _)

end Axial

end LatticeGauge
