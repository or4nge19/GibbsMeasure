/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondInvariant
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConjInvariantForm
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Map

/-!
# The vacuum polarisation tensor

T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, CMP 109 (1987),
(1.20)–(1.21).

**Definition** (1.20). For a functional `F` of the coarse data `B : Y → A`, analytic at `0`,
`Π(c, a; c′, b) = F″(0) (δ_c a) (δ_{c′} b)` (`polarization`); as a bilinear form in the colours
`(a, b)`: `polarizationForm`. In CMP 109, `F(B) = E^{(j+1)}(g_j, U_{j+1}(e^{iB}))`, a term of
the effective action read through the background field. Here `F b = E (Z(b))`, with `ψ = (Z, λ)`
a chart of the background field (`IsBackgroundFieldChart`) and `E` a functional of the fine
logarithmic field (`chartPolarization`).

**Properties.**
* `polarization_comm`: `Π(c, a; c′, b) = Π(c′, b; c, a)`.
* `polarization_fieldConj`: if `F` is invariant near `0` under the conjugation `b ↦ g b g⁻¹` by a
  unit (a constant gauge transformation), then `Π(c, g a g⁻¹; c′, g b g⁻¹) = Π(c, a; c′, b)`.
  `polarization_comp_equiv`: if `F` is invariant under a relabelling `b ↦ b ∘ σ` of the coarse
  links (a lattice translation), then `Π(σ⁻¹ c, a; σ⁻¹ c′, b) = Π(c, a; c′, b)`.
* **The factor `δ^{ab}`** (`exists_polarization_eq_mul_trace`). For `A = M_n(ℂ)`, invariance
  under every unitary conjugation gives `Π(c, a; c′, b) = π(c, c′) tr (a b)` for traceless `b`,
  from `Matrix.exists_eq_smul_trace_mul`. In an orthonormal basis `t^a` of `𝔰𝔲(n)` for the trace
  form, `Π^{ab} = π δ^{ab}`. Only one constant appears because `𝔰𝔲(n)` is simple; CMP 109 ER-174
  concerns several simple factors.
* **Through the background field** (`IsBackgroundFieldChart.polarization_fieldConj`). If `E` is
  invariant near `0` under constant conjugation, then so is `b ↦ E(Z(b))`, by the covariance of
  the chart (`IsBackgroundFieldChart.eventually_axialConj`, CMP 102 (181) for constant `v`). Its
  polarisation therefore has the factor `δ^{ab}`
  (`IsBackgroundFieldChart.exists_polarization_eq_mul_trace`).

**The linearised background field** (`IsBackgroundFieldChart.polarization_eq_add`):
`Π(c, a; c′, b) = E″(0) (h_{δ_c a}, h_{δ_{c′} b}) + E′(0) (Z″(0) (δ_c a, δ_{c′} b))`, with
`h = Z′(0)` the linearised background field. For Hermitian data `h` is the abelian minimiser
(`IsBackgroundFieldChart.fderiv_eq_of_linear`, `isMinOn_fderiv`). This is the second derivative
"in the directions `𝔥 δ_x`" of the carrier's `LocalHessian` (`CouplingIncrement.lean`).

**The linear term** (CMP 109 (4.14)). An invariant functional has
`F′(0) Z = ∑_c κ(c) tr Z(c)` (`exists_fderiv_eq_sum_trace`, from
`Matrix.exists_eq_mul_trace_of_conj_invariant`), so `F′(0)` vanishes on the traceless fields
(`fderiv_eq_zero_of_trace_eq_zero`). This is where semisimplicity enters. For `E` that is
invariant and critical, `Π = E″(0) (h, h)`. The term `E′(0) (Z″(0) (u, v))` vanishes once
`Z″(0)` is traceless on traceless data; that is not proved here for the `U(n)` chart.

**Euclidean covariance** of `Π` through the background field is proved in
`BackgroundField/Translation.lean` (translations, `IsBackgroundFieldChart.polarization_shift`;
with the colour factor, `IsBackgroundFieldChart.exists_polarization_eq_mul_trace_sub`) and
`BackgroundField/Hypercubic.lean` (rotations and reflections, through gauge invariance of `E`:
`IsBackgroundFieldChart.polarization_latticeIsometry`); their composites `x ↦ r x + s` and the
hypercubic covariance of `π_{μν}` are `BackgroundField/Euclidean.lean`
(`IsBackgroundFieldChart.polarization_affineSignedPerm`,
`IsBackgroundFieldChart.coeff_signedPerm_of_polarization_eq_mul_trace`).

**Owed.**
* The limit `T^{(j+1)} ↗ ℤ^d` of (1.22), which needs the localised representation (1.7) and
  infinite-volume limits of the derivatives of the background field.
* The identification of `β_{j+1}` with the coefficient `∑_x Π_{μν}(x) x_μ x_ν`. On `ℤ^d` that
  coefficient is the carrier's `betaCoefficient` (second equality of (1.22), `InductiveClass.lean`).
* Smoothness of `β` in the coupling.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {Y A : Type*} [Fintype Y] [DecidableEq Y] [NormedAddCommGroup A] [NormedSpace ℂ A]

/-! ### The polarisation tensor of a functional of the coarse data -/

section Polarization

/-- **The vacuum polarisation tensor** (CMP 109 (1.20)): `Π(c, a; c′, b) = F″(0) (δ_c a) (δ_{c′} b)`
for a functional `F` of the coarse data. -/
noncomputable def polarization (F : (Y → A) → ℂ) (c : Y) (a : A) (c' : Y) (b : A) : ℂ :=
  fderiv ℂ (fderiv ℂ F) 0 (Pi.single c a) (Pi.single c' b)

/-- The polarisation tensor between two coarse links as a bilinear form in the colours. -/
noncomputable def polarizationForm (F : (Y → A) → ℂ) (c c' : Y) : A →ₗ[ℂ] A →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (polarization F c · c' ·)
    (fun a a' b ↦ by simp [polarization, Pi.single_add])
    (fun r a b ↦ by simp [polarization, Pi.single_smul])
    (fun a b b' ↦ by simp only [polarization, Pi.single_add, map_add])
    (fun r a b ↦ by simp only [polarization, Pi.single_smul, map_smul, smul_eq_mul])

omit [Fintype Y] in
theorem polarizationForm_apply (F : (Y → A) → ℂ) (c c' : Y) (a b : A) :
    polarizationForm F c c' a b = polarization F c a c' b :=
  rfl

/-- **The polarisation tensor is symmetric.** -/
theorem polarization_comm {F : (Y → A) → ℂ} (hF : AnalyticAt ℂ F 0) (c c' : Y) (a b : A) :
    polarization F c a c' b = polarization F c' b c a :=
  fderiv_fderiv_apply_comm_of_analyticAt hF _ _

/-- **Relabelling the coarse links** (lattice translations): if `F (b ∘ σ) = F b` near `0`, then
`Π(σ⁻¹ c, a; σ⁻¹ c′, b) = Π(c, a; c′, b)`. -/
theorem polarization_comp_equiv {F : (Y → A) → ℂ} (hF : AnalyticAt ℂ F 0) (σ : Y ≃ Y)
    (hσ : ∀ᶠ b in 𝓝 (0 : Y → A), F (b ∘ σ) = F b) (c c' : Y) (a b : A) :
    polarization F (σ.symm c) a (σ.symm c') b = polarization F c a c' b := by
  set T : (Y → A) →L[ℂ] (Y → A) :=
    { toLinearMap := LinearMap.funLeft ℂ A σ
      cont := continuous_pi fun y ↦ continuous_apply (σ y) }
  have hT (y : Y) (x : A) : T (Pi.single y x) = Pi.single (σ.symm y) x := by
    funext z
    change (Pi.single y x : Y → A) (σ z) = (Pi.single (σ.symm y) x : Y → A) z
    by_cases h : z = σ.symm y
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
      exact fun h' ↦ h (by rw [← h', Equiv.symm_apply_apply])
  have := fderiv_fderiv_apply_map_eq_of_eventually' hF T hσ (Pi.single c a) (Pi.single c' b)
  rwa [hT, hT] at this

end Polarization

/-! ### Constant gauge transformations -/

section Gauge

variable {A : Type*} [CStarAlgebra A]

/-- **Constant gauge transformations**: if `F (g b g⁻¹) = F b` near `0`, then
`Π(c, g a g⁻¹; c′, g b g⁻¹) = Π(c, a; c′, b)`. -/
theorem polarization_fieldConj {F : (Y → A) → ℂ} (hF : AnalyticAt ℂ F 0) (g : Aˣ)
    (hg : ∀ᶠ b in 𝓝 (0 : Y → A), F (fieldConj g b) = F b) (c c' : Y) (a b : A) :
    polarization F c (g * a * ↑g⁻¹) c' (g * b * ↑g⁻¹) = polarization F c a c' b := by
  have hT (y : Y) (x : A) : fieldConj g (Pi.single y x) = Pi.single y (g * x * ↑g⁻¹) := by
    funext z
    rw [fieldConj_apply]
    by_cases h : z = y
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have := fderiv_fderiv_apply_map_eq_of_eventually' hF (fieldConj g) hg (Pi.single c a)
    (Pi.single c' b)
  rwa [hT, hT] at this

end Gauge

/-! ### The factor `δ^{ab}` -/

section Colour

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The factor `δ^{ab}`** (CMP 109 (1.21)): for `A = M_n(ℂ)` and `F` invariant near `0` under
the conjugation by every unitary, `Π(c, a; c′, b) = π(c, c′) tr (a b)` for traceless `b`. -/
theorem exists_polarization_eq_mul_trace {F : (Y → Matrix n n ℂ) → ℂ} (hF : AnalyticAt ℂ F 0)
    (hg : ∀ u : unitary (Matrix n n ℂ),
      ∀ᶠ b in 𝓝 (0 : Y → Matrix n n ℂ), F (fieldConj (Unitary.toUnits u) b) = F b)
    (c c' : Y) : ∃ π : ℂ, ∀ a b : Matrix n n ℂ, b.trace = 0 →
      polarization F c a c' b = π * (a * b).trace := by
  have hinv : Matrix.IsUnitaryConjInvariant (polarizationForm F c c') := by
    intro u hu X Y'
    have h := polarization_fieldConj hF (Unitary.toUnits ⟨u, hu⟩) (hg ⟨u, hu⟩) c c' X Y'
    simpa [polarizationForm_apply, Unitary.val_toUnits_apply, Unitary.coe_star] using h
  obtain ⟨π, hπ⟩ := Matrix.exists_eq_smul_trace_mul hinv
  exact ⟨π, fun a b hb ↦ by rw [← polarizationForm_apply, hπ a b hb]⟩

omit [DecidableEq Y] in
/-- **The linear term of an invariant functional is a trace** (CMP 109 (4.14), the semisimple
part): for `F` differentiable at `0` and invariant near `0` under the conjugation by every unitary,
`F′(0) Z = ∑_c κ(c) tr Z(c)`. In particular `F′(0)` vanishes on the traceless fields, the
directions of `𝔰𝔲(n)`. -/
theorem exists_fderiv_eq_sum_trace {F : (Y → Matrix n n ℂ) → ℂ} (hF : DifferentiableAt ℂ F 0)
    (hg : ∀ u : unitary (Matrix n n ℂ),
      ∀ᶠ b in 𝓝 (0 : Y → Matrix n n ℂ), F (fieldConj (Unitary.toUnits u) b) = F b) :
    ∃ κ : Y → ℂ, ∀ Z : Y → Matrix n n ℂ, fderiv ℂ F 0 Z = ∑ c, κ c * (Z c).trace := by
  classical
  have hlink (c : Y) : ∃ κ : ℂ, ∀ X : Matrix n n ℂ,
      fderiv ℂ F 0 (Pi.single c X) = κ * X.trace := by
    refine Matrix.exists_eq_mul_trace_of_conj_invariant
      ((fderiv ℂ F 0).toLinearMap.comp (LinearMap.single ℂ (fun _ ↦ Matrix n n ℂ) c))
      fun u hu X ↦ ?_
    have h := fderiv_apply_map_eq_of_eventually hF (fieldConj (Unitary.toUnits ⟨u, hu⟩))
      (hg ⟨u, hu⟩) (Pi.single c X)
    have hT : fieldConj (Unitary.toUnits ⟨u, hu⟩) (Pi.single c X : Y → Matrix n n ℂ) =
        Pi.single c (u * X * star u) := by
      funext z
      rw [fieldConj_apply]
      by_cases hz : z = c
      · subst hz; simp [Unitary.val_toUnits_apply]
      · simp [Pi.single_eq_of_ne hz]
    rw [hT] at h
    simpa using h
  choose κ hκ using hlink
  refine ⟨κ, fun Z ↦ ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single Z]
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ hκ c (Z c)

omit [Fintype Y] [DecidableEq Y] in
/-- **`F′(0)` vanishes on the traceless fields** (CMP 109 (4.14) for `SU(n)`). -/
theorem fderiv_eq_zero_of_trace_eq_zero [Finite Y] {F : (Y → Matrix n n ℂ) → ℂ}
    (hF : DifferentiableAt ℂ F 0)
    (hg : ∀ u : unitary (Matrix n n ℂ),
      ∀ᶠ b in 𝓝 (0 : Y → Matrix n n ℂ), F (fieldConj (Unitary.toUnits u) b) = F b)
    {Z : Y → Matrix n n ℂ} (hZ : ∀ c, (Z c).trace = 0) : fderiv ℂ F 0 Z = 0 := by
  have := Fintype.ofFinite Y
  obtain ⟨κ, hκ⟩ := exists_fderiv_eq_sum_trace hF hg
  rw [hκ]
  exact Finset.sum_eq_zero fun c _ ↦ by rw [hZ c, mul_zero]

end Colour

/-! ### Through the background field -/

section Chart

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι} {τ : A →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → A) →
    axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}

namespace IsBackgroundFieldChart

/-- A functional of the fine field read through the background field is analytic at `0`. -/
theorem analyticAt_comp (hψ : IsBackgroundFieldChart A L N o τ ψ)
    {E : (LatticeLink (ι → ZMod (L * N)) ι → A) → ℂ} (hE : AnalyticAt ℂ E 0) :
    AnalyticAt ℂ (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) 0 := by
  set Φ : axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * N)) ι → A) :=
    (axialFields A L N o).subtypeL.comp (ContinuousLinearMap.fst ℂ _ _)
  have h1 : AnalyticAt ℂ (Φ ∘ ψ) 0 := (Φ.analyticAt _).comp hψ.2.1
  have h0 : (Φ ∘ ψ) 0 = 0 := by simp only [Function.comp_apply]; rw [hψ.1]; rfl
  have hE' : AnalyticAt ℂ E ((Φ ∘ ψ) 0) := by rw [h0]; exact hE
  exact hE'.comp h1

/-- **The polarisation tensor of a term read through the background field is invariant under
constant gauge transformations** (CMP 109 (1.21), first step): if the functional `E` of the fine
field is invariant near `0` under the conjugation by a unit `g`, then the polarisation tensor of
`b ↦ E (Z b)` is invariant under `(a, b) ↦ (g a g⁻¹, g b g⁻¹)`. -/
theorem polarization_fieldConj (hψ : IsBackgroundFieldChart A L N o τ ψ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {E : (LatticeLink (ι → ZMod (L * N)) ι → A) → ℂ}
    (hE : AnalyticAt ℂ E 0) (g : Aˣ)
    (hEg : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), E (fieldConj g Z) = E Z)
    (c c' : LatticeLink (ι → ZMod N) ι) (a b : A) :
    polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) c
        (g * a * ↑g⁻¹) c' (g * b * ↑g⁻¹) =
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) c a c' b := by
  refine LatticeGauge.polarization_fieldConj (hψ.analyticAt_comp hE) g ?_ c c' a b
  have hZ : Tendsto (fun b ↦ ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0) (𝓝 0) := by
    have := (continuous_subtype_val.tendsto _).comp hψ.tendsto_fst
    simpa [Function.comp_def] using this
  filter_upwards [hψ.eventually_axialConj hτ g analyticAt_coarseLogC_zero
    (eventually_coarseLogC_fieldConj g), hZ.eventually hEg] with b h₁ h₂
  rw [h₁, coe_axialConj]
  exact h₂

/-- **The polarisation tensor through the background field** (CMP 109 (1.20)): with
`h_u = Z′(0) u` the linearised background field (`IsBackgroundFieldChart.fderiv_eq_of_linear`:
the abelian minimiser for Hermitian data),
`Π(c, a; c′, b) = E″(0) (h_{δ_c a}, h_{δ_{c′} b}) + E′(0) (Z″(0) (δ_c a, δ_{c′} b))`. -/
theorem polarization_eq_add (hψ : IsBackgroundFieldChart A L N o τ ψ)
    {E : (LatticeLink (ι → ZMod (L * N)) ι → A) → ℂ} (hE : AnalyticAt ℂ E 0)
    (c c' : LatticeLink (ι → ZMod N) ι) (a b : A) :
    polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) c a c' b =
      fderiv ℂ (fderiv ℂ E) 0
          ((fderiv ℂ ψ 0 (Pi.single c a)).1 : LatticeLink (ι → ZMod (L * N)) ι → A)
          ((fderiv ℂ ψ 0 (Pi.single c' b)).1 : LatticeLink (ι → ZMod (L * N)) ι → A) +
        fderiv ℂ E 0 (fderiv ℂ (fderiv ℂ (fun b ↦
          ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A))) 0 (Pi.single c a)
            (Pi.single c' b)) := by
  set Φ : axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * N)) ι → A) :=
    (axialFields A L N o).subtypeL.comp (ContinuousLinearMap.fst ℂ _ _)
  have hg : AnalyticAt ℂ (Φ ∘ ψ) 0 := (Φ.analyticAt _).comp hψ.2.1
  have h0 : (Φ ∘ ψ) 0 = 0 := by simp only [Function.comp_apply]; rw [hψ.1]; rfl
  have hE' : AnalyticAt ℂ E ((Φ ∘ ψ) 0) := by rw [h0]; exact hE
  have h := fderiv_fderiv_comp_apply hE' hg (Pi.single c a) (Pi.single c' b)
  have hd : fderiv ℂ (Φ ∘ ψ) 0 = Φ.comp (fderiv ℂ ψ 0) :=
    (Φ.hasFDerivAt.comp 0 hψ.2.1.differentiableAt.hasFDerivAt).fderiv
  rw [hd, h0] at h
  exact h

end IsBackgroundFieldChart

end Chart

section ChartColour

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι} {τ : Matrix n n ℂ →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
    axialFields (Matrix n n ℂ) L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}

/-- **The factor `δ^{ab}` through the background field** (CMP 109 (1.21)): for `G ⊆ U(n)`, a trace
`τ`, and a functional `E` of the fine field invariant near `0` under the conjugation by every
unitary, the polarisation tensor of `b ↦ E (Z b)` is `π(c, c′) tr (a b)` on traceless `b`. -/
theorem IsBackgroundFieldChart.exists_polarization_eq_mul_trace
    (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o τ ψ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ} (hE : AnalyticAt ℂ E 0)
    (hEg : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (c c' : LatticeLink (ι → ZMod N) ι) :
    ∃ π : ℂ, ∀ a b : Matrix n n ℂ, b.trace = 0 →
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) c a
        c' b = π * (a * b).trace := by
  have hinv : Matrix.IsUnitaryConjInvariant (polarizationForm
      (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) c c') := by
    intro u hu X Y'
    have h := hψ.polarization_fieldConj hτ hE (Unitary.toUnits ⟨u, hu⟩) (hEg ⟨u, hu⟩) c c' X Y'
    simpa [polarizationForm_apply, Unitary.val_toUnits_apply, Unitary.coe_star] using h
  obtain ⟨π, hπ⟩ := Matrix.exists_eq_smul_trace_mul hinv
  exact ⟨π, fun a b hb ↦ by rw [← polarizationForm_apply, hπ a b hb]⟩

end ChartColour

end LatticeGauge
