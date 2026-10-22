/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Minimum
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuitySpecialUnitary

/-!
# The `SU(n)` background field is the minimiser

T. Bałaban, CMP 102 (1985), Theorem 1 for the gauge group `SU(n)`: the regular critical orbit of
the Wilson action on `{U | M(U) = V}` is a minimum. One averaging step on the torus `(ℤ/LN)^ι`,
`A = M_n(ℂ)` with the `L²` operator norm, `τ = Tr`, the axial gauge of an ordering `o` of all the
directions; the `U(n)` statement is `BackgroundField/Minimum.lean`.

**The chart.** `IsSpecialUnitaryBackgroundFieldChart`: the four clauses of
`IsBackgroundFieldChart` on the traceless fields (`tracelessAxialWilson`,
`tracelessAxialConstraint` of `BackgroundField/SpecialUnitary.lean`); one exists
(`exists_isSpecialUnitaryBackgroundFieldChart`), and `specialUnitaryBackgroundField` is such a
chart chosen once. Near `0` its constraint is `-i log M(exp (i Z b)) = b` itself
(`IsSpecialUnitaryBackgroundFieldChart.eventually_coarseLogC_eq`), and Hermitian data give a
Hermitian field and a real multiplier
(`IsSpecialUnitaryBackgroundFieldChart.eventually_tracelessAxialStar`).

**The first-order condition at a real constrained minimum**
(`IsLocalMinOn.apply_eq_zero_of_hasStrictFDerivAt_of_conj`): for real structures `σ`, `ρ`
(conjugate-linear involutions) and a real objective and constraint strictly differentiable at a
real point with onto constraint derivative, a local minimum of `Re W` among the real points of the
level set makes `W′` vanish on the kernel of `G′` (the real Lagrange theorem applied to
`Y ↦ Re W (Re Y)` under `Y ↦ G (Re Y) + i G′(Im Y)`). With the traceless face field as right
inverse (`tracelessFaceFieldCLM`, `tracelessConstraintFace`) the multiplier is
`tracelessMultiplier`, tending to `0` at the flat field (`tendsto_tracelessMultiplier`), so a
Hermitian traceless constrained local minimum near `0` is the chart value
(`IsSpecialUnitaryBackgroundFieldChart.eventually_eq_of_isLocalMin`).

**Theorem** (`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn`). For `0 < ε` with
`((d + 1) L)² · 2 ε < 1` and Hermitian traceless coarse data `b` near `0`, `V = exp (i b)` in
`SU(n)`: the special unitary background field `exp (i Z b)` lies among the `SU(n)` competitors
(`specialUnitaryAxialCompetitors`: block axial gauge, every plaquette within `ε` of `1`, block
average `torusSpecialUnitaryBlockAverageMap L N U = V`), which are compact
(`isCompact_specialUnitaryAxialCompetitors`), and is their unique minimiser of the Wilson action
`∑_p Re Tr (1 - U(∂p))`. A minimiser has action at most that of `exp (i Z b)`, hence small
plaquettes (`exists_pos_norm_plaquetteHolonomy_sub_one_lt`); on small plaquettes the `SU(n)` block
average is the `U(n)` one (`exists_torusBlockAverageMap_toUnitaryField_eq`), so the nonlinear
axial-gauge estimate (`norm_sub_one_le_of_torusAxial`) puts all links near `1`; the minimiser is
then `exp (i Z)` for its argument `Z` (`exists_unitaryField_eq_of_mem_specialUnitaryGroup`), a
Hermitian traceless axial field minimising locally on its constraint set
(`isLocalMinOn_tracelessAxialWilson_of_isMinOn`), hence the chart value
(`IsSpecialUnitaryBackgroundFieldChart.exists_eq_of_isMinOn`). Without the gauge condition
(`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform`): among all special
unitary fields with every plaquette within `ε` of `1` and block average `V`, `exp (i Z b)`
minimises the action, and every minimiser is a gauge transform of it by an `SU(n)`-valued
transformation equal to `1` at the block centres: the unique critical orbit.

**Differences from the quoted statement.** One averaging step; the neighbourhood of `b` is the
volume-dependent one of the implicit function theorem. Gauge covariance (181) is
`BackgroundField/SpecialUnitaryCovariance.lean`.
-/

@[expose] public section

open Complex Filter Topology NormedSpace ComplexConjugate
open scoped Matrix.Norms.L2Operator

/-! ### Real structures and the Lagrange condition at a real constrained minimum -/

section RealStructure

variable {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup T]
  [NormedSpace ℂ T]

namespace ContinuousLinearMap

variable {σ : V →L[ℝ] V}

/-- A conjugate-linear involution fixes the real part `(v + σ v) / 2`. -/
theorem map_half_smul_add_self (hσ : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v)
    (hσσ : ∀ v, σ (σ v) = v) (v : V) :
    σ ((2⁻¹ : ℂ) • (v + σ v)) = (2⁻¹ : ℂ) • (v + σ v) := by
  rw [hσ, map_add, hσσ, add_comm, map_inv₀, map_ofNat]

/-- A conjugate-linear involution fixes the imaginary part `(v - σ v) / (2 i)`. -/
theorem map_neg_I_div_two_smul_sub_self (hσ : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v)
    (hσσ : ∀ v, σ (σ v) = v) (v : V) :
    σ ((-I / 2) • (v - σ v)) = (-I / 2) • (v - σ v) := by
  rw [hσ, map_sub, hσσ, map_div₀, map_neg, conj_I, map_ofNat, ← neg_sub, smul_neg, ← neg_smul,
    neg_div, neg_neg]

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- A vector is its real part plus `i` times its imaginary part. -/
theorem half_smul_add_add_I_smul_neg_I_div_two_smul_sub {M : Type*} [AddCommGroup M]
    [Module ℂ M] (v w : M) :
    (2⁻¹ : ℂ) • (v + w) + I • ((-I / 2) • (v - w)) = v := by
  rw [smul_smul, show I * (-I / 2) = (2⁻¹ : ℂ) by rw [mul_div_assoc', mul_neg, I_mul_I]; ring,
    ← smul_add, add_add_sub_cancel, ← two_smul ℂ v, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

theorem map_add_I_smul_of_eq (hσ : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v) {u w : V}
    (hu : σ u = u) (hw : σ w = w) : σ (u + I • w) = u - I • w := by
  rw [map_add, hσ, hu, hw, conj_I, neg_smul, ← sub_eq_add_neg]

/-- If `u + i w = 0` with `σ u = u` and `σ w = w`, then `u = w = 0`. -/
theorem eq_zero_of_add_I_smul_eq_zero (hσ : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v) {u w : V}
    (hu : σ u = u) (hw : σ w = w) (h : u + I • w = 0) : u = 0 ∧ w = 0 := by
  have h' : u - I • w = 0 := by
    rw [← map_add_I_smul_of_eq hσ hu hw, h, map_zero]
  have hu0 : u = 0 := by
    have h2 : (2 : ℂ) • u = 0 := by
      rw [two_smul]
      calc u + u = (u + I • w) + (u - I • w) := by abel
        _ = 0 := by rw [h, h', add_zero]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨hu0, ?_⟩
  rw [hu0, zero_add] at h
  exact (smul_eq_zero.1 h).resolve_left I_ne_zero

/-- The real part of `u + i w` is `u`, for `σ u = u` and `σ w = w`. -/
theorem half_smul_add_map_add_I_smul (hσ : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v) {u w : V}
    (hu : σ u = u) (hw : σ w = w) :
    (2⁻¹ : ℂ) • ((u + I • w) + σ (u + I • w)) = u := by
  rw [map_add_I_smul_of_eq hσ hu hw, add_add_sub_cancel, ← two_smul ℂ u, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The imaginary part of `u + i w` is `w`, for `σ u = u` and `σ w = w`. -/
theorem neg_I_div_two_smul_sub_map_add_I_smul (hσ : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v)
    {u w : V} (hu : σ u = u) (hw : σ w = w) :
    (-I / 2) • ((u + I • w) - σ (u + I • w)) = w := by
  rw [map_add_I_smul_of_eq hσ hu hw, add_sub_sub_cancel, ← two_smul ℂ (I • w), smul_smul,
    smul_smul]
  have : -I / 2 * 2 * I = 1 := by
    rw [div_mul_cancel₀ _ two_ne_zero, neg_mul, I_mul_I, neg_neg]
  rw [this, one_smul]

end ContinuousLinearMap

open ContinuousLinearMap in
/-- **The Lagrange condition at a real constrained minimum.** Let `σ`, `ρ` be real structures
(conjugate-linear involutions) on complex Banach spaces `V`, `T`; let `W : V → ℂ` be real
(`W (σ v) = conj (W v)`) and `G : V → T` real (`G (σ v) = ρ (G v)`) near a real point `x₀`,
strictly differentiable at `x₀` with complex derivatives `W′`, `G′`, and `G′` onto. If `Re W`
has at `x₀` a local minimum among the real points of the level set `{G = G x₀}`, then `W′`
vanishes on the kernel of `G′`. The proof applies the real Lagrange multiplier theorem
(`IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt`) to `Y ↦ Re W (Re Y)` under the
constraint `Y ↦ G (Re Y) + i G′(Im Y)`, whose derivative is onto, and splits complex directions
into real and imaginary parts. -/
theorem IsLocalMinOn.apply_eq_zero_of_hasStrictFDerivAt_of_conj [CompleteSpace V]
    [CompleteSpace T] {W : V → ℂ} {G : V → T} {x₀ : V} {DW : V →L[ℂ] ℂ} {DG : V →L[ℂ] T}
    {σ : V →L[ℝ] V} {ρ : T →L[ℝ] T}
    (hmin : IsLocalMinOn (fun x ↦ (W x).re) {x | σ x = x ∧ G x = G x₀} x₀)
    (hσ : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v) (hσσ : ∀ v, σ (σ v) = v)
    (hρ : ∀ (c : ℂ) w, ρ (c • w) = conj c • ρ w) (hρρ : ∀ w, ρ (ρ w) = w)
    (hW : HasStrictFDerivAt W DW x₀) (hG : HasStrictFDerivAt G DG x₀)
    (hWσ : ∀ᶠ v in 𝓝 x₀, W (σ v) = conj (W v)) (hGσ : ∀ᶠ v in 𝓝 x₀, G (σ v) = ρ (G v))
    (hsurj : Function.Surjective DG) (hx₀ : σ x₀ = x₀) {h : V} (hh : DG h = 0) : DW h = 0 := by
  -- the derivatives commute with the real structures
  have sW (k : V) : DW (σ k) = conj (DW k) := by
    have h₁ := fderiv_apply_map_of_eventually_eq_real σ (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      hW.differentiableAt (by rw [hx₀]; exact hW.differentiableAt)
      (hWσ.mono fun v hv ↦ by simpa using hv) k
    rw [hx₀, hW.hasFDerivAt.fderiv] at h₁
    simpa using h₁
  have sG (k : V) : DG (σ k) = ρ (DG k) := by
    have h₁ := fderiv_apply_map_of_eventually_eq_real σ ρ hG.differentiableAt
      (by rw [hx₀]; exact hG.differentiableAt) hGσ k
    rwa [hx₀, hG.hasFDerivAt.fderiv] at h₁
  -- real and imaginary parts
  set R : V →L[ℝ] V := (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℝ V + σ) with hR
  set K : V →L[ℝ] V := (-I / 2 : ℂ) • (ContinuousLinearMap.id ℝ V - σ) with hK
  have hRv (v : V) : R v = (2⁻¹ : ℂ) • (v + σ v) := rfl
  have hKv (v : V) : K v = (-I / 2) • (v - σ v) := rfl
  have hRself {v : V} (hv : σ v = v) : R v = v := by
    rw [hRv, hv, ← two_smul ℂ v, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hKself {v : V} (hv : σ v = v) : K v = 0 := by
    rw [hKv, hv, sub_self, smul_zero]
  have hRx₀ : R x₀ = x₀ := hRself hx₀
  -- the real problem
  set φ : V → ℝ := fun Y ↦ (W (R Y)).re with hφdef
  set f : V → T := fun Y ↦ G (R Y) + I • DG (K Y) with hfdef
  have hφ' : HasStrictFDerivAt φ (Complex.reCLM ∘L ((DW.restrictScalars ℝ) ∘L R)) x₀ :=
    Complex.reCLM.hasStrictFDerivAt.comp x₀ (HasStrictFDerivAt.comp (g := W) (f := R) x₀
      (by rw [hRx₀]; exact hW.restrictScalars ℝ) R.hasStrictFDerivAt)
  set f' : V →L[ℝ] T := (DG.restrictScalars ℝ) ∘L R + I • ((DG.restrictScalars ℝ) ∘L K)
    with hf'def
  have hf' : HasStrictFDerivAt f f' x₀ :=
    (HasStrictFDerivAt.comp (g := G) (f := R) x₀ (by rw [hRx₀]; exact hG.restrictScalars ℝ)
      R.hasStrictFDerivAt).add (I • ((DG.restrictScalars ℝ) ∘L K)).hasStrictFDerivAt
  have hf'v (Y : V) : f' Y = DG (R Y) + I • DG (K Y) := rfl
  -- the minimum in coordinates
  have hcont : Tendsto R (𝓝 x₀) (𝓝 x₀) := by
    have h₁ := R.continuous.tendsto x₀
    rwa [hRx₀] at h₁
  have hmin' : IsLocalMinOn φ {Y | f Y = f x₀} x₀ := by
    have hfx₀ : f x₀ = G x₀ := by
      simp only [hfdef, hRx₀, hKself hx₀, map_zero, smul_zero, add_zero]
    have hm := eventually_nhdsWithin_iff.1 hmin
    have hGs₀ : ρ (G x₀) = G x₀ := by
      have h₁ := hGσ.self_of_nhds
      rw [hx₀] at h₁
      exact h₁.symm
    filter_upwards [nhdsWithin_le_nhds (hcont.eventually hGσ),
      nhdsWithin_le_nhds (hcont.eventually hm), self_mem_nhdsWithin] with Y hYs hYm hYf
    have hRs : σ (R Y) = R Y := map_half_smul_add_self hσ hσσ Y
    have hKs : σ (K Y) = K Y := map_neg_I_div_two_smul_sub_self hσ hσσ Y
    have hu : ρ (G (R Y) - G x₀) = G (R Y) - G x₀ := by
      rw [map_sub, ← hYs, hRs, hGs₀]
    have hv : ρ (DG (K Y)) = DG (K Y) := by rw [← sG, hKs]
    have h0 : (G (R Y) - G x₀) + I • DG (K Y) = 0 := by
      have h₁ : f Y = f x₀ := hYf
      rw [hfx₀] at h₁
      simp only [hfdef] at h₁
      rw [sub_add_eq_add_sub, h₁, sub_self]
    have hc := (eq_zero_of_add_I_smul_eq_zero hρ hu hv h0).1
    change (W (R x₀)).re ≤ (W (R Y)).re
    rw [hRx₀]
    exact hYm ⟨hRs, sub_eq_zero.1 hc⟩
  obtain ⟨Λ, Λ₀, hne, hΛ⟩ := IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt
    (Or.inl hmin' : IsLocalExtrOn φ {Y | f Y = f x₀} x₀) hf' hφ'
  -- the derivative of the constraint is onto
  have hreal (w : T) (hw : ρ w = w) : ∃ k, σ k = k ∧ DG k = w := by
    obtain ⟨k, hk⟩ := hsurj w
    refine ⟨R k, map_half_smul_add_self hσ hσσ k, ?_⟩
    rw [hRv, map_smul, map_add, sG, hk, hw, ← two_smul ℂ w, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hons : Function.Surjective f' := by
    intro w
    obtain ⟨k₁, hk₁s, hk₁w⟩ := hreal _ (map_half_smul_add_self hρ hρρ w)
    obtain ⟨k₂, hk₂s, hk₂w⟩ := hreal _ (map_neg_I_div_two_smul_sub_self hρ hρρ w)
    refine ⟨k₁ + I • k₂, ?_⟩
    rw [hf'v, hRv, hKv, half_smul_add_map_add_I_smul hσ hk₁s hk₂s,
      neg_I_div_two_smul_sub_map_add_I_smul hσ hk₁s hk₂s, hk₁w, hk₂w]
    exact half_smul_add_add_I_smul_neg_I_div_two_smul_sub w (ρ w)
  have hΛ₀ : Λ₀ ≠ 0 := by
    rintro rfl
    apply hne
    have hΛ0 : Λ = 0 := by
      refine LinearMap.ext fun w ↦ ?_
      obtain ⟨Y, rfl⟩ := hons w
      simpa using hΛ Y
    simp [hΛ0]
  have hker (Y : V) (hY : f' Y = 0) : (DW (R Y)).re = 0 := by
    have h₁ := hΛ Y
    rw [hY, map_zero, zero_add, smul_eq_mul] at h₁
    exact (mul_eq_zero.1 h₁).resolve_left hΛ₀
  -- real and imaginary parts of a direction
  have hpart (k : V) (hks : σ k = k) (hgk : DG k = 0) : DW k = 0 := by
    have hf'k : f' k = 0 := by
      rw [hf'v, hRself hks, hKself hks, map_zero, smul_zero, add_zero, hgk]
    have hre0 := hker k hf'k
    rw [hRself hks] at hre0
    have hconj : conj (DW k) = DW k := by rw [← sW, hks]
    apply Complex.ext
    · exact hre0
    · have h₁ := congrArg Complex.im hconj
      rw [Complex.conj_im] at h₁
      simp only [Complex.zero_im]
      linarith
  have hs₁ := map_half_smul_add_self hσ hσσ h
  have hs₂ := map_neg_I_div_two_smul_sub_self hσ hσσ h
  have hdec := half_smul_add_add_I_smul_neg_I_div_two_smul_sub h (σ h)
  have hgs : DG ((2⁻¹ : ℂ) • (h + σ h)) + I • DG ((-I / 2) • (h - σ h)) = 0 := by
    rw [← map_smul, ← map_add, hdec, hh]
  have hgs₁ : ρ (DG ((2⁻¹ : ℂ) • (h + σ h))) = DG ((2⁻¹ : ℂ) • (h + σ h)) := by rw [← sG, hs₁]
  have hgs₂ : ρ (DG ((-I / 2) • (h - σ h))) = DG ((-I / 2) • (h - σ h)) := by rw [← sG, hs₂]
  obtain ⟨hg₁, hg₂⟩ := eq_zero_of_add_I_smul_eq_zero hρ hgs₁ hgs₂ hgs
  rw [← hdec, map_add, hpart _ hs₁ hg₁, map_smul, hpart _ hs₂ hg₂, smul_zero, add_zero]

end RealStructure

/-! ### Operators near an invertible operator -/

section Inverse

variable {X 𝕜 E : Type*} [TopologicalSpace X] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {F : X → E →L[𝕜] E} {x₀ : X}

/-- Operators near an invertible operator on a Banach space are invertible. -/
theorem ContinuousAt.eventually_isUnit_clm (hF : ContinuousAt F x₀) (hu : IsUnit (F x₀)) :
    ∀ᶠ x in 𝓝 x₀, IsUnit (F x) :=
  hF.eventually (Units.isOpen.mem_nhds hu)

/-- The inverse of operators on a Banach space is continuous at an invertible operator. -/
theorem ContinuousAt.ringInverse_clm (hF : ContinuousAt F x₀) (hu : IsUnit (F x₀)) :
    ContinuousAt (fun x ↦ Ring.inverse (F x)) x₀ := by
  obtain ⟨u, hu⟩ := hu
  have h := NormedRing.inverse_continuousAt u
  rw [hu] at h
  exact h.comp hF

end Inverse

namespace LatticeGauge

/-! ### The chart of the `SU(n)` background field -/

section Chart

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N]

variable (n L N) in
/-- **A chart of the constrained critical points of the `SU(n)` problem** at the flat field:
`ψ = (Z, λ)` from the traceless coarse fields to the traceless axial fields and the multipliers,
with `ψ 0 = (0, 0)`, analytic at `0`, such that for traceless coarse data `b` near `0` the field
`Z b` satisfies the traceless constraint (`tracelessAxialConstraint`) with value `b` and is
critical for the holomorphic Wilson action on the traceless axial fields
(`tracelessAxialWilson`) on the constraint set, with multiplier `λ b`, and near `(0, 0, 0)` these
are the only constrained critical points. The four clauses of `IsBackgroundFieldChart` on the
traceless fields. -/
def IsSpecialUnitaryBackgroundFieldChart (o : List ι)
    (ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o ×
        StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))) : Prop :=
  ψ 0 = (0, 0) ∧ AnalyticAt ℂ ψ 0 ∧
    (∀ᶠ b in 𝓝 0, tracelessAxialConstraint n L N o (ψ b).1 = b ∧
      fderiv ℂ (tracelessAxialWilson n L N o) (ψ b).1 =
        (ψ b).2 ∘L fderiv ℂ (tracelessAxialConstraint n L N o) (ψ b).1) ∧
    ∀ᶠ p in 𝓝 ((0, (0, 0)) : tracelessFields n (LatticeLink (ι → ZMod N) ι) ×
        (tracelessAxialFields n L N o ×
          StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)))),
      (tracelessAxialConstraint n L N o p.2.1 = p.1 ∧
        fderiv ℂ (tracelessAxialWilson n L N o) p.2.1 =
          p.2.2 ∘L fderiv ℂ (tracelessAxialConstraint n L N o) p.2.1) ↔ ψ p.1 = p.2

/-- **The `SU(n)` problem has a chart of constrained critical points**, for an ordering of all
the directions (`exists_tracelessAxial_constrainedCritical`). -/
theorem exists_isSpecialUnitaryBackgroundFieldChart {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ ψ, IsSpecialUnitaryBackgroundFieldChart n L N o ψ :=
  exists_tracelessAxial_constrainedCritical o ho ho'

open Classical in
variable (n L N) in
/-- **The `SU(n)` background field**: a chart of the constrained critical points of the `SU(n)`
problem (`IsSpecialUnitaryBackgroundFieldChart`), chosen once; `0` if there is none. -/
noncomputable def specialUnitaryBackgroundField (o : List ι) :
    tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o ×
        StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)) :=
  if h : ∃ ψ, IsSpecialUnitaryBackgroundFieldChart n L N o ψ then Classical.choose h else 0

/-- **The `SU(n)` background field is a chart of the constrained critical points**, for an ordering
of all the directions. -/
theorem isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    IsSpecialUnitaryBackgroundFieldChart n L N o (specialUnitaryBackgroundField n L N o) := by
  have h := exists_isSpecialUnitaryBackgroundFieldChart (n := n) (L := L) (N := N) ho ho'
  simp only [specialUnitaryBackgroundField, h, ↓reduceDIte]
  exact Classical.choose_spec h

namespace IsSpecialUnitaryBackgroundFieldChart

variable {o : List ι}
  {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
    tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}

theorem tendsto_fst (h : IsSpecialUnitaryBackgroundFieldChart n L N o ψ) :
    Tendsto (fun b ↦ (ψ b).1) (𝓝 0) (𝓝 0) := by
  have := (continuous_fst.continuousAt (x := ψ 0)).comp h.2.1.continuousAt
  simpa [ContinuousAt, Function.comp_def, h.1] using this

theorem tendsto_snd (h : IsSpecialUnitaryBackgroundFieldChart n L N o ψ) :
    Tendsto (fun b ↦ (ψ b).2) (𝓝 0) (𝓝 0) := by
  have := (continuous_snd.continuousAt (x := ψ 0)).comp h.2.1.continuousAt
  simpa [ContinuousAt, Function.comp_def, h.1] using this

theorem tendsto_coe_fst (h : IsSpecialUnitaryBackgroundFieldChart n L N o ψ) :
    Tendsto (fun b ↦ ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) (𝓝 0)
      (𝓝 0) := by
  simpa [Function.comp_def] using
    ((tracelessAxialFields n L N o).subtypeL.continuous.tendsto 0).comp h.tendsto_fst

/-- **Hermitian traceless data give a Hermitian background field with real multiplier**
(`eventually_tracelessAxialStar_backgroundField`). -/
theorem eventually_tracelessAxialStar (h : IsSpecialUnitaryBackgroundFieldChart n L N o ψ) :
    ∀ᶠ b in 𝓝 0, tracelessStar n _ b = b →
      tracelessAxialStar n L N o (ψ b).1 = (ψ b).1 ∧ tracelessConjDual n _ (ψ b).2 = (ψ b).2 :=
  eventually_tracelessAxialStar_backgroundField o h.1 h.2.1.continuousAt h.2.2.1 h.2.2.2

/-- Near `0` the constraint of the background field is `-i log M(exp (i Z b)) = b` itself
(`eventually_coarseLogC_mem_tracelessFields`). -/
theorem eventually_coarseLogC_eq (h : IsSpecialUnitaryBackgroundFieldChart n L N o ψ) :
    ∀ᶠ b in 𝓝 0,
      coarseLogC L N ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = b := by
  filter_upwards [h.2.2.1, h.tendsto_coe_fst.eventually eventually_coarseLogC_mem_tracelessFields]
    with b hb hmem
  have h' := hb.1
  rw [tracelessAxialConstraint_apply,
    tracelessProj_of_mem (hmem (coe_mem_tracelessFields o (ψ b).1))] at h'
  exact congrArg Subtype.val h'

end IsSpecialUnitaryBackgroundFieldChart

end Chart

/-! ### The multiplier of the `SU(n)` problem near the flat field -/

section Multiplier

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] (o : List ι)

variable (n L N) in
/-- **The traceless face field** as a complex continuous linear map into the traceless axial
fields (`faceFieldC_mem_tracelessFields`), a right inverse of the linearised traceless
constraint at the flat field (`tracelessConstraintFace_zero`). -/
noncomputable def tracelessFaceFieldCLM :
    tracelessFields n (LatticeLink (ι → ZMod N) ι) →L[ℂ] tracelessAxialFields n L N o :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ ⟨faceFieldC L N (B : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ),
        (mem_tracelessAxialFields o).2 ⟨faceFieldC_mem_axialFields o _,
          faceFieldC_mem_tracelessFields B.2⟩⟩
      map_add' := fun B B' ↦ Subtype.ext (faceFieldC_add
        (B : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) B')
      map_smul' := fun c B ↦ Subtype.ext (faceFieldC_smul c
        (B : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) }

@[simp]
theorem coe_tracelessFaceFieldCLM (B : tracelessFields n (LatticeLink (ι → ZMod N) ι)) :
    ((tracelessFaceFieldCLM n L N o B : tracelessAxialFields n L N o) :
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
      faceFieldC L N (B : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) :=
  rfl

variable (n L N) in
/-- The derivative of the traceless constraint composed with the traceless face field. -/
noncomputable def tracelessConstraintFace (Z : tracelessAxialFields n L N o) :
    tracelessFields n (LatticeLink (ι → ZMod N) ι) →L[ℂ]
      tracelessFields n (LatticeLink (ι → ZMod N) ι) :=
  fderiv ℂ (tracelessAxialConstraint n L N o) Z ∘L tracelessFaceFieldCLM n L N o

theorem tracelessConstraintFace_zero : tracelessConstraintFace n L N o 0 = 1 := by
  ext1 B
  rw [tracelessConstraintFace, ContinuousLinearMap.comp_apply,
    fderiv_tracelessAxialConstraint_zero_apply, coe_tracelessFaceFieldCLM,
    linearAverageC_faceFieldC, tracelessProj_coe]
  rfl

theorem continuousAt_tracelessConstraintFace :
    ContinuousAt (tracelessConstraintFace n L N o) 0 :=
  (analyticAt_tracelessAxialConstraint_zero (n := n) (L := L) (N := N)
    o).fderiv.continuousAt.clm_comp continuousAt_const

theorem isUnit_tracelessConstraintFace_zero : IsUnit (tracelessConstraintFace n L N o 0) := by
  rw [tracelessConstraintFace_zero]
  exact isUnit_one

theorem eventually_isUnit_tracelessConstraintFace :
    ∀ᶠ Z in 𝓝 (0 : tracelessAxialFields n L N o), IsUnit (tracelessConstraintFace n L N o Z) :=
  (continuousAt_tracelessConstraintFace o).eventually_isUnit_clm
    (isUnit_tracelessConstraintFace_zero o)

variable (n L N) in
/-- **The multiplier of the `SU(n)` problem** at a traceless axial field `Z`:
`f′(Z) ∘ face ∘ (g′(Z) ∘ face)⁻¹`, the Lagrange multiplier of a constrained critical point near the
flat field (`eq_tracelessMultiplier_comp_of_isUnit`). -/
noncomputable def tracelessMultiplier (Z : tracelessAxialFields n L N o) :
    StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)) :=
  fderiv ℂ (tracelessAxialWilson n L N o) Z ∘L tracelessFaceFieldCLM n L N o ∘L
    Ring.inverse (tracelessConstraintFace n L N o Z)

/-- **A functional vanishing on the kernel of the traceless constraint factors through it**, with
the multiplier, when `g′(Z) ∘ face` is invertible. -/
theorem eq_tracelessMultiplier_comp_of_isUnit {Z : tracelessAxialFields n L N o}
    (hu : IsUnit (tracelessConstraintFace n L N o Z))
    (hker : ∀ k, fderiv ℂ (tracelessAxialConstraint n L N o) Z k = 0 →
      fderiv ℂ (tracelessAxialWilson n L N o) Z k = 0) :
    fderiv ℂ (tracelessAxialWilson n L N o) Z =
      tracelessMultiplier n L N o Z ∘L fderiv ℂ (tracelessAxialConstraint n L N o) Z := by
  ext1 k
  set D := fderiv ℂ (tracelessAxialConstraint n L N o) Z
  set k' := tracelessFaceFieldCLM n L N o (Ring.inverse (tracelessConstraintFace n L N o Z) (D k))
  have hk' : D k' = D k := by
    have h := congrArg (fun T ↦ T (D k)) (Ring.mul_inverse_cancel _ hu)
    simpa [tracelessConstraintFace, k', D] using h
  have h₀ := hker (k - k') (by rw [map_sub, hk', sub_self])
  rw [map_sub, sub_eq_zero] at h₀
  rw [h₀]
  rfl

/-- **The multiplier of the `SU(n)` problem tends to `0` at the flat field.** -/
theorem tendsto_tracelessMultiplier :
    Tendsto (tracelessMultiplier n L N o) (𝓝 0) (𝓝 0) := by
  have hW : ContinuousAt (fderiv ℂ (tracelessAxialWilson n L N o)) 0 :=
    (analyticAt_tracelessAxialWilson (n := n) (L := L) (N := N) o 0).fderiv.continuousAt
  have hI : ContinuousAt (fun Z ↦ Ring.inverse (tracelessConstraintFace n L N o Z)) 0 :=
    (continuousAt_tracelessConstraintFace o).ringInverse_clm
      (isUnit_tracelessConstraintFace_zero o)
  have h : ContinuousAt (tracelessMultiplier n L N o) 0 :=
    hW.clm_comp ((continuousAt_const (y := tracelessFaceFieldCLM n L N o)).clm_comp hI)
  have h0 : tracelessMultiplier n L N o 0 = 0 := by
    simp [tracelessMultiplier, fderiv_tracelessAxialWilson_zero]
  rw [ContinuousAt, h0] at h
  exact h

end Multiplier

/-! ### Constrained local minima near the flat field are the `SU(n)` background field -/

section LocalMin

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}

/-- **A constrained local minimum near the flat field is the `SU(n)` background field.** For a
chart `ψ` of the constrained critical points of the `SU(n)` problem: every Hermitian traceless
axial field `Z` near `0` at which the real Wilson action is locally minimal among the Hermitian
traceless axial fields with the same traceless constraint value is `(ψ b).1`, `b` its constraint
value, with the multiplier `tracelessMultiplier n L N o Z`. The first-order condition is the real
Lagrange condition `IsLocalMinOn.apply_eq_zero_of_hasStrictFDerivAt_of_conj` for the adjoint
(`tracelessAxialStar`, `tracelessStar`). -/
theorem IsSpecialUnitaryBackgroundFieldChart.eventually_eq_of_isLocalMin
    {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
    (hψ : IsSpecialUnitaryBackgroundFieldChart n L N o ψ) :
    ∀ᶠ Z : tracelessAxialFields n L N o in 𝓝 0, tracelessAxialStar n L N o Z = Z →
      IsLocalMinOn (fun W ↦ (tracelessAxialWilson n L N o W).re)
        {W | tracelessAxialStar n L N o W = W ∧
          tracelessAxialConstraint n L N o W = tracelessAxialConstraint n L N o Z} Z →
      ψ (tracelessAxialConstraint n L N o Z) = (Z, tracelessMultiplier n L N o Z) := by
  have hsym := (eventually_tracelessAxialConstraint_tracelessAxialStar (n := n) (L := L) (N := N)
    o).eventually_nhds
  have han := (analyticAt_tracelessAxialConstraint_zero (n := n) (L := L) (N := N)
    o).eventually_analyticAt
  have hS : Tendsto (fun Z ↦ (tracelessAxialConstraint n L N o Z,
      (Z, tracelessMultiplier n L N o Z))) (𝓝 0) (𝓝 (0, (0, 0))) := by
    have h₁ : Tendsto (tracelessAxialConstraint n L N o) (𝓝 0) (𝓝 0) := by
      simpa using (analyticAt_tracelessAxialConstraint_zero (n := n) (L := L) (N := N)
        o).continuousAt.tendsto
    exact h₁.prodMk_nhds (tendsto_id.prodMk_nhds (tendsto_tracelessMultiplier o))
  filter_upwards [hsym, han,
    eventually_isUnit_tracelessConstraintFace (n := n) (L := L) (N := N) o,
    hS.eventually hψ.2.2.2] with Z hZs hZa hZu hZψ hσ hmin
  refine hZψ.1 ⟨rfl, eq_tracelessMultiplier_comp_of_isUnit o hZu fun k hk ↦ ?_⟩
  refine hmin.apply_eq_zero_of_hasStrictFDerivAt_of_conj (σ := tracelessAxialStar n L N o)
    (ρ := tracelessStar n _) (fun c v ↦ Subtype.ext (fieldStar_smul c _))
    (tracelessAxialStar_tracelessAxialStar o) tracelessStar_smul tracelessStar_tracelessStar
    (analyticAt_tracelessAxialWilson o Z).hasStrictFDerivAt hZa.hasStrictFDerivAt
    (Eventually.of_forall (tracelessAxialWilson_tracelessAxialStar o)) hZs (fun B ↦ ?_) hσ hk
  refine ⟨tracelessFaceFieldCLM n L N o (Ring.inverse (tracelessConstraintFace n L N o Z) B), ?_⟩
  have h := congrArg (fun T ↦ T B) (Ring.mul_inverse_cancel _ hZu)
  simpa [tracelessConstraintFace] using h

/-- `IsSpecialUnitaryBackgroundFieldChart.eventually_eq_of_isLocalMin` in the variables of all the
fields. -/
theorem IsSpecialUnitaryBackgroundFieldChart.eventually_eq_of_isLocalMin_coe
    {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
    (hψ : IsSpecialUnitaryBackgroundFieldChart n L N o ψ) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ hZ : Z ∈ tracelessAxialFields n L N o, tracelessAxialStar n L N o ⟨Z, hZ⟩ = ⟨Z, hZ⟩ →
        IsLocalMinOn (fun W ↦ (tracelessAxialWilson n L N o W).re)
          {W | tracelessAxialStar n L N o W = W ∧
            tracelessAxialConstraint n L N o W = tracelessAxialConstraint n L N o ⟨Z, hZ⟩}
          ⟨Z, hZ⟩ →
        ψ (tracelessAxialConstraint n L N o ⟨Z, hZ⟩) =
          (⟨Z, hZ⟩, tracelessMultiplier n L N o ⟨Z, hZ⟩) := by
  have h := (eventually_nhds_subtype_iff (tracelessAxialFields n L N o : Set _) 0
    (fun Z ↦ ∀ hZ : Z ∈ tracelessAxialFields n L N o,
      tracelessAxialStar n L N o ⟨Z, hZ⟩ = ⟨Z, hZ⟩ →
      IsLocalMinOn (fun W ↦ (tracelessAxialWilson n L N o W).re)
        {W | tracelessAxialStar n L N o W = W ∧
          tracelessAxialConstraint n L N o W = tracelessAxialConstraint n L N o ⟨Z, hZ⟩}
        ⟨Z, hZ⟩ →
      ψ (tracelessAxialConstraint n L N o ⟨Z, hZ⟩) =
        (⟨Z, hZ⟩, tracelessMultiplier n L N o ⟨Z, hZ⟩))).1
    (hψ.eventually_eq_of_isLocalMin.mono fun Z hZ
      (_ : (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∈ tracelessAxialFields n L N o) ↦
        hZ)
  have h' := eventually_nhdsWithin_iff.1 h
  rw [ZeroMemClass.coe_zero] at h'
  exact h'.mono fun Z hZ hZ' ↦ hZ hZ' hZ'

end LocalMin

/-! ### Special unitary fields and their competitors -/

section Competitors

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}

omit [Fintype ι] in
/-- The plaquette holonomies of a special unitary field are those of its image in `U(n)`. -/
theorem coe_plaquetteHolonomy_toUnitaryField
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    ((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) =
      ((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) := by
  rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
    pathHolonomy_toUnitaryField]
  rfl

omit [Fintype ι] in
/-- The plaquette holonomies of a special unitary field keep their distance to `1` under
`SU(n)`-valued gauge transformations. -/
theorem norm_coe_plaquetteHolonomy_gaugeTransform_sub_one
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ := by
  rw [← coe_plaquetteHolonomy_toUnitaryField, ← coe_plaquetteHolonomy_toUnitaryField,
    toUnitaryField_gaugeTransform, norm_plaquetteHolonomy_gaugeTransform_sub_one]

omit [Fintype ι] [LinearOrder ι] in
/-- The image in `U(n)` of special unitary fields is injective. -/
theorem toUnitaryField_injective :
    Function.Injective (toUnitaryField (ι := ι) (n := n) (L := L) (N := N)) := fun _ _ h ↦
  funext fun l ↦ Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective (congrFun h l)

omit [Fintype ι] in
/-- A transport of a special unitary field equal to `1` stays `1` in `U(n)`. -/
theorem pathHolonomy_toUnitaryField_eq_one
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {x : ι → ZMod (L * N)} {w : List (ι × Bool)} (h : pathHolonomy (Pi.single · 1) U x w = 1) :
    pathHolonomy (Pi.single · 1) (toUnitaryField U) x w = 1 := by
  rw [pathHolonomy_toUnitaryField, h, map_one]

variable [NeZero L] [NeZero N]

/-- **The Wilson action of special unitary fields is gauge invariant** under `SU(n)`-valued gauge
transformations. -/
theorem plaquetteAction_toUnitaryField_gaugeTransform
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
        Finset.univ (toUnitaryField
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) =
      plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
        Finset.univ (toUnitaryField U) := by
  rw [toUnitaryField_gaugeTransform]
  exact plaquetteAction_gaugeTransform traceCLM_mul_comm _ _

omit [Fintype ι] in
/-- The special unitary field of a traceless Hermitian axial field is in the block axial
gauge. -/
theorem pathHolonomy_specialUnitaryField_torusAxial [Finite ι] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ}
    (hZ : Z ∈ axialFields (Matrix n n ℂ) L N o) (hZs : fieldStar Z = Z)
    (htr : Z ∈ tracelessFields n _) (x : ι → ZMod (L * N)) :
    pathHolonomy (Pi.single · 1) (specialUnitaryField Z hZs htr)
      (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)) = 1 :=
  Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective (by
    rw [← pathHolonomy_toUnitaryField, toUnitaryField_specialUnitaryField, map_one]
    exact pathHolonomy_unitaryField_torusAxial ho ho' hZ hZs x)

variable (n L N) in
/-- **The `SU(n)` competitors**: the special unitary fields in the block axial gauge with every
plaquette holonomy within `ε` of `1` and block average `V` under the carrier's block-averaging
map of `SU(n)` (`torusSpecialUnitaryBlockAverageMap`). -/
def specialUnitaryAxialCompetitors (o : List ι) (ε : ℝ)
    (V : LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) :
    Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :=
  {U | (∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1) ∧
    (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ ε) ∧
    torusSpecialUnitaryBlockAverageMap L N U = V}

/-- **The `SU(n)` competitors form a compact set**, for `((d + 1) L)² · 2 ε < 1`: a closed subset
of the compact space of special unitary fields, the block average being continuous on small
plaquettes. -/
theorem isCompact_specialUnitaryAxialCompetitors {o : List ι} {ε : ℝ} (hε : 0 < ε)
    (hεL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ε) < 1)
    (V : LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) :
    IsCompact (specialUnitaryAxialCompetitors n L N o ε V) := by
  set C₁ : Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :=
    {U | ∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1}
  set C₂ : Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :=
    {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ ε}
  have hC₁ : IsClosed C₁ := by
    simp only [C₁, Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq (continuous_pathHolonomy _ _) continuous_const
  have hC₂ : IsClosed C₂ := by
    simp only [C₂, Set.ofPred_forall]
    refine isClosed_iInter fun p ↦ isClosed_le (Continuous.norm (Continuous.sub ?_
      continuous_const)) continuous_const
    simp only [plaquetteHolonomy_eq_pathHolonomy]
    exact continuous_subtype_val.comp (continuous_pathHolonomy _ _)
  have hdom : C₂ ⊆ torusSpecialUnitaryBlockAverageDomain L N := fun U hU ↦
    smallPlaquetteSet_subset_torusBlockAverageDomain (by positivity) hεL fun p ↦ by
      rw [coe_plaquetteHolonomy_toUnitaryField]
      exact (hU p).trans_lt (by linarith)
  have hC₃ : IsClosed (C₂ ∩ torusSpecialUnitaryBlockAverageMap L N ⁻¹' {V}) :=
    (continuousOn_torusSpecialUnitaryBlockAverageMap.mono hdom).preimage_isClosed_of_isClosed hC₂
      isClosed_singleton
  have hK : specialUnitaryAxialCompetitors n L N o ε V =
      C₁ ∩ (C₂ ∩ torusSpecialUnitaryBlockAverageMap L N ⁻¹' {V}) := by
    ext U
    simp [specialUnitaryAxialCompetitors, C₁, C₂]
  rw [hK]
  exact (hC₁.inter hC₃).isCompact

end Competitors

/-! ### The `SU(n)` background field is the minimiser -/

section Global

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}

/-- The Wilson action of special unitary fields is continuous. -/
theorem continuous_plaquetteAction_toUnitaryField :
    Continuous fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
      plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
        Finset.univ (toUnitaryField U) :=
  (continuous_plaquetteAction _).comp continuous_toUnitaryField

/-- The Wilson action of the special unitary field `exp (i Z)` of a traceless Hermitian field is
the real part of the holomorphic Wilson action of `Z`. -/
theorem plaquetteAction_toUnitaryField_specialUnitaryField
    (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
    (htr : Z ∈ tracelessFields n _) :
    plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
        Finset.univ (toUnitaryField (specialUnitaryField Z hZ htr)) =
      (wilsonActionC (Pi.single · 1) (traceCLM n) Z).re :=
  plaquetteAction_unitaryField
    (map_star_of_forall_mul_star_nonneg (traceCLM n) traceCLM_mul_star_nonneg) Z hZ

/-- **A minimiser among the `SU(n)` competitors is a constrained local minimum in exponential
coordinates.** Let `Z` be a Hermitian traceless axial field whose special unitary field
`exp (i Z)` minimises the Wilson action among the `SU(n)` competitors with plaquettes within `ε`
of `1` and block average `V`, every plaquette of `exp (i Z)` being strictly within `ε` of `1`.
Suppose that near `Z` the constraint maps traceless fields to traceless fields, and the special
unitary fields of the Hermitian traceless fields with the constraint value of `Z` have block
average `V`. Then at `Z` the real Wilson action is locally minimal among the Hermitian traceless
axial fields with the same traceless constraint value. -/
theorem isLocalMinOn_tracelessAxialWilson_of_isMinOn (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε : ℝ} {V : LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    {Z : tracelessAxialFields n L N o}
    (hZs : fieldStar (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = Z)
    (hmin : IsMinOn (fun U ↦ plaquetteAction (Pi.single · 1)
        (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField U))
      (specialUnitaryAxialCompetitors n L N o ε V)
      (specialUnitaryField _ hZs (coe_mem_tracelessFields o Z)))
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (specialUnitaryField _ hZs (coe_mem_tracelessFields o Z)) p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ε)
    (htr : ∀ᶠ W in 𝓝 (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      W ∈ tracelessFields n _ → coarseLogC L N W ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hM : ∀ᶠ W in 𝓝 (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hW : fieldStar W = W) (hWtr : W ∈ tracelessFields n _),
        coarseLogC L N W = coarseLogC L N (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
          torusSpecialUnitaryBlockAverageMap L N (specialUnitaryField W hW hWtr) = V) :
    IsLocalMinOn (fun W ↦ (tracelessAxialWilson n L N o W).re)
      {W | tracelessAxialStar n L N o W = W ∧
        tracelessAxialConstraint n L N o W = tracelessAxialConstraint n L N o Z} Z := by
  have hpl : ∀ᶠ W in 𝓝 (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField W) p : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ) - 1‖ < ε := by
    refine Filter.eventually_all.2 fun p ↦ ?_
    have hcont : ContinuousAt (fun W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
        ‖((plaquetteHolonomy (Pi.single · 1) (expField W) p : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ) - 1‖) Z := by
      simp only [plaquetteHolonomy_eq_pathHolonomy]
      exact ((analyticAt_pathHolonomy_expField _ _ _ _).continuousAt.sub
        continuousAt_const).norm
    have hval : ‖((plaquetteHolonomy (Pi.single · 1)
        (expField (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) p : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ) - 1‖ < ε := by
      rw [← coe_plaquetteHolonomy_unitaryField _ hZs,
        ← toUnitaryField_specialUnitaryField _ hZs (coe_mem_tracelessFields o Z),
        coe_plaquetteHolonomy_toUnitaryField]
      exact hp p
    exact hcont.eventually (gt_mem_nhds hval)
  have hval : Tendsto (fun W : tracelessAxialFields n L N o ↦
      (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) (𝓝 Z) (𝓝 Z) :=
    continuous_subtype_val.tendsto _
  have hZtr := htr.self_of_nhds (coe_mem_tracelessFields o Z)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [hval.eventually htr, hval.eventually hM, hval.eventually hpl] with
    W hWt hWM hWp hWmem
  obtain ⟨hWσ, hWG⟩ := hWmem
  have hWs : fieldStar (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = W :=
    congrArg Subtype.val hWσ
  have hWtr := coe_mem_tracelessFields o W
  have hWc : coarseLogC L N (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
      coarseLogC L N (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) := by
    have h := congrArg Subtype.val hWG
    rw [tracelessAxialConstraint_apply, tracelessAxialConstraint_apply,
      tracelessProj_of_mem (hWt hWtr), tracelessProj_of_mem hZtr] at h
    exact h
  have hUW : specialUnitaryField (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) hWs hWtr ∈
      specialUnitaryAxialCompetitors n L N o ε V := by
    refine ⟨pathHolonomy_specialUnitaryField_torusAxial ho ho' (coe_mem_axialFields o W) hWs
      hWtr, fun p ↦ ?_, hWM hWs hWtr hWc⟩
    rw [← coe_plaquetteHolonomy_toUnitaryField, toUnitaryField_specialUnitaryField,
      coe_plaquetteHolonomy_unitaryField]
    exact (hWp p).le
  have h := isMinOn_iff.1 hmin _ hUW
  beta_reduce at h
  rw [plaquetteAction_toUnitaryField_specialUnitaryField,
    plaquetteAction_toUnitaryField_specialUnitaryField] at h
  exact h

/-- **A unitary field of special unitary matrices near `1` is `exp (i Z)` for its argument `Z`**
(`Unitary.argSelfAdjoint`, `unitaryField_argSelfAdjoint`): a Hermitian field, traceless
(`Matrix.exists_trace_argSelfAdjoint_eq_zero`), with `‖Z l‖ ≤ π / 2 ‖U l - 1‖`, vanishing on the
links where `U` is `1`. -/
theorem exists_unitaryField_eq_of_mem_specialUnitaryGroup :
    ∃ r > 0, ∀ {Y : Type*} (U : Y → unitary (Matrix n n ℂ)),
      (∀ l, (U l : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ) →
      (∀ l, ‖(U l : Matrix n n ℂ) - 1‖ < r) →
      ∃ (Z : Y → Matrix n n ℂ) (hZ : fieldStar Z = Z), Z ∈ tracelessFields n Y ∧
        unitaryField Z hZ = U ∧ (∀ l, ‖Z l‖ ≤ Real.pi / 2 * ‖(U l : Matrix n n ℂ) - 1‖) ∧
        ∀ l, U l = 1 → Z l = 0 := by
  obtain ⟨r, hr0, hr⟩ := Matrix.exists_trace_argSelfAdjoint_eq_zero (n := n)
  refine ⟨min r 2, lt_min hr0 two_pos, fun {Y} U hSU hU ↦ ?_⟩
  refine ⟨fun l ↦ (Unitary.argSelfAdjoint (U l) : Matrix n n ℂ),
    funext fun l ↦ selfAdjoint.mem_iff.1 (Unitary.argSelfAdjoint (U l)).2,
    fun l ↦ hr _ (hSU l) ((hU l).trans_le (min_le_left _ _)),
    unitaryField_argSelfAdjoint fun l ↦ (hU l).trans_le (min_le_right _ _), fun l ↦ ?_,
    fun l hl ↦ ?_⟩
  · have h := Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one (U l)
    rw [AddSubgroup.coe_norm] at h
    exact h
  · simp only [hl, argSelfAdjoint_one, ZeroMemClass.coe_zero]

/-- **On small plaquettes the `SU(n)` block average determines the `U(n)` one**: for some
`s > 0`, a special unitary field with plaquettes within `s` of `1` and `SU(n)` block average
`exp (i b)` has `U(n)` block average `exp (i b)`
(`eventually_toUnitary_torusSpecialUnitaryBlockAverageMap`). -/
theorem exists_torusBlockAverageMap_toUnitaryField_eq :
    ∃ s > 0, ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ < s) →
      ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n _),
        torusSpecialUnitaryBlockAverageMap L N U = specialUnitaryField b hb hbtr →
          torusBlockAverageMap L N (toUnitaryField U) = unitaryField b hb := by
  obtain ⟨s, hs, hs0⟩ := ((eventually_toUnitary_torusSpecialUnitaryBlockAverageMap (ι := ι)
    (n := n) (L := L) (N := N)).and self_mem_nhdsWithin).exists
  refine ⟨s, hs0, fun U hU b hb hbtr hUb ↦ funext fun c ↦ ?_⟩
  have hUs : toUnitaryField U ∈
      smallPlaquetteSet (A := Matrix n n ℂ) (Pi.single · (1 : ZMod (L * N))) s := fun p ↦ by
    rw [coe_plaquetteHolonomy_toUnitaryField]
    exact hU p
  rw [← hs U hUs c, hUb]
  exact toUnitary_specialUnitaryField b hb hbtr c

/-- **A special unitary field of small Wilson action has small plaquettes**: for some `c > 0`,
`∑_p Re Tr (1 - U(∂p)) < c s²` forces every plaquette within `s` of `1`
(`mul_norm_sq_le_plaquetteAction`). -/
theorem exists_pos_norm_plaquetteHolonomy_sub_one_lt :
    ∃ c > 0, ∀ {s : ℝ}, 0 < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
            Finset.univ (toUnitaryField U) < c * s ^ 2 →
          ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ < s := by
  have hτstar := map_star_of_forall_mul_star_nonneg (traceCLM n) traceCLM_mul_star_nonneg
  have hpos' : ∀ a : Matrix n n ℂ, 0 ≤ (traceCLM n (a * star a)).re := fun a ↦
    (Complex.nonneg_iff.1 (traceCLM_mul_star_nonneg a)).1
  obtain ⟨c, hc0, hc⟩ := exists_pos_mul_norm_sq_le_re_map_mul_star (traceCLM n)
    traceCLM_mul_star_nonneg eq_zero_of_traceCLM_mul_star
  refine ⟨c / 2, half_pos hc0, fun {s} hs U hU p ↦ ?_⟩
  have h := (mul_norm_sq_le_plaquetteAction (traceCLM n) hτstar hpos' hc (toUnitaryField U)
    p).trans_lt hU
  rw [coe_plaquetteHolonomy_toUnitaryField] at h
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hs.le two_ne_zero).1
    (lt_of_mul_lt_mul_left h (half_pos hc0).le)

open scoped Real in
/-- **A minimiser among the `SU(n)` competitors is the background field.** For a chart `ψ` of the
constrained critical points of the `SU(n)` problem and `0 < ε` there is `ν > 0` such that for
Hermitian traceless coarse data `b` with `‖b‖ < ν`, every minimiser `U` of the Wilson action among
the `SU(n)` competitors (plaquettes within `ε`, block average `exp (i b)`) whose plaquettes are
within `ν` of `1` is `exp (i Z b)`, `Z b = (ψ b).1` (and `Z b` is Hermitian). The proof: by the
nonlinear axial-gauge estimate (`norm_sub_one_le_of_torusAxial`, the `SU(n)` block average being
the `U(n)` one on small plaquettes) the links of `U` are near `1`, so `U = exp (i Z)` with `Z` a
Hermitian traceless axial field (`exists_specialUnitaryField_eq`) of constraint value `b`,
locally minimal on its constraint set (`isLocalMinOn_tracelessAxialWilson_of_isMinOn`), hence the
chart value (`IsSpecialUnitaryBackgroundFieldChart.eventually_eq_of_isLocalMin_coe`). -/
theorem IsSpecialUnitaryBackgroundFieldChart.exists_eq_of_isMinOn
    {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
    (hψ : IsSpecialUnitaryBackgroundFieldChart n L N o ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∀ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι))
      (hb : fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b),
      ‖(b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)‖ < ν →
      ∀ U ∈ specialUnitaryAxialCompetitors n L N o ε (specialUnitaryField _ hb b.2),
        IsMinOn (fun U ↦ plaquetteAction (Pi.single · 1)
            (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField U))
          (specialUnitaryAxialCompetitors n L N o ε (specialUnitaryField _ hb b.2)) U →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ < ν) →
        ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1,
          U = specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1) := by
  set C := (π / 2 + 2) * (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  -- the neighbourhood of the flat field where the identifications hold
  have hP := (eventually_coarseLogC_eq_arg (A := Matrix n n ℂ) (ι := ι) (L := L) (N := N)).and
    ((eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField (n := n) (ι := ι)
      (L := L) (N := N)).and
      ((eventually_coarseLogC_mem_tracelessFields (n := n) (ι := ι) (L := L) (N := N)).and
        hψ.eventually_eq_of_isLocalMin_coe))
  obtain ⟨η, hη0, hηP⟩ := Metric.eventually_nhds_iff.1 hP
  obtain ⟨s₁, hs₁0, hs₁⟩ := exists_torusBlockAverageMap_toUnitaryField_eq (ι := ι) (n := n)
    (L := L) (N := N)
  obtain ⟨r, hr0, hr⟩ := exists_unitaryField_eq_of_mem_specialUnitaryGroup (n := n)
  set lam := min (η / π) r with hlam
  have hlam0 : 0 < lam := lt_min (div_pos hη0 Real.pi_pos) hr0
  set ν := min (min (min (lam / 2) π) (min ε (lam / (2 * (C + 1))))) s₁ with hν
  have hν0 : 0 < ν := lt_min (lt_min (lt_min (half_pos hlam0) Real.pi_pos)
    (lt_min hε (div_pos hlam0 (by positivity)))) hs₁0
  have hνlam : ν ≤ lam / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνπ : ν ≤ π := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνε : ν ≤ ε := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hνs₁ : ν ≤ s₁ := min_le_right _ _
  have hCν : C * ν < lam / 2 := by
    have h₁ : ν ≤ lam / (2 * (C + 1)) :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc C * ν ≤ C * (lam / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h₁ hC0
      _ < lam / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith
  refine ⟨ν, hν0, fun b hb hbν U hU hmin hUp ↦ ?_⟩
  obtain ⟨hUax, -, hUM⟩ := id hU
  have hUavg : torusBlockAverageMap L N (toUnitaryField U) =
      unitaryField (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) hb :=
    hs₁ U (fun p ↦ (hUp p).trans_le hνs₁) b hb b.2 hUM
  have hUax' (x : ι → ZMod (L * N)) : pathHolonomy (Pi.single · 1) (toUnitaryField U)
      (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)) =
        1 :=
    pathHolonomy_toUnitaryField_eq_one (hUax x)
  have hM (c' : LatticeLink (ι → ZMod N) ι) :
      ‖((torusBlockAverageMap L N (toUnitaryField U) c' : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ ‖(b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)‖ := by
    rw [hUavg]
    exact (Unitary.norm_expUnitary_sub_one_le _).trans
      (norm_le_pi_norm (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) c')
  have hlink (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖((toUnitaryField U l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < lam := by
    have h := norm_sub_one_le_of_torusAxial ho ho' hUax' (fun p ↦ by
      rw [coe_plaquetteHolonomy_toUnitaryField]; exact (hUp p).le) hν0.le hM l
    have h' : (π / 2 + 2) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ν) = C * ν := by
      rw [hC]; ring
    rw [h'] at h
    linarith
  obtain ⟨Z, hZs, hZtr, hUZ, hZn', hZ1⟩ := hr (toUnitaryField U) (fun l ↦ (U l).2)
    fun l ↦ (hlink l).trans_le (min_le_right _ _)
  have hUZ' : specialUnitaryField Z hZs hZtr = U :=
    toUnitaryField_injective (by rw [toUnitaryField_specialUnitaryField]; exact hUZ)
  have hZn : ‖Z‖ < η := by
    rw [pi_norm_lt_iff hη0]
    intro l
    have h₁ : π / 2 * lam ≤ η / 2 := by
      calc π / 2 * lam ≤ π / 2 * (η / π) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = η / 2 := by field_simp
    have h₂ : ‖Z l‖ ≤ π / 2 * lam :=
      (hZn' l).trans (mul_le_mul_of_nonneg_left (hlink l).le (by positivity))
    linarith
  have hZax : Z ∈ axialFields (Matrix n n ℂ) L N o := fun l hl ↦ by
    obtain ⟨x, hx⟩ := hl
    exact hZ1 l (eq_one_of_torusAxialLink ho ho' hUax' hx)
  have hZV : Z ∈ tracelessAxialFields n L N o := (mem_tracelessAxialFields o).2 ⟨hZax, hZtr⟩
  have hPZ := hηP (show dist Z 0 < η by simpa using hZn)
  have hcoarse : coarseLogC L N Z = b := by
    funext c'
    obtain ⟨h1, -⟩ := hPZ.1 hZs c'
    rw [h1, hUZ, hUavg]
    have hbn : ‖(⟨(b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) c', congrFun hb c'⟩ :
        selfAdjoint (Matrix n n ℂ))‖ < π :=
      (norm_le_pi_norm (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) c').trans_lt
        (hbν.trans_le hνπ)
    exact congrArg Subtype.val (argSelfAdjoint_expUnitary hbn)
  have hball : Metric.ball (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) η ∈ 𝓝 Z :=
    Metric.isOpen_ball.mem_nhds (show Z ∈ Metric.ball 0 η by simpa using hZn)
  have htrZ : ∀ᶠ W in 𝓝 Z, W ∈ tracelessFields n _ →
      coarseLogC L N W ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι) := by
    filter_upwards [hball] with W hW
    exact (hηP (by simpa using hW)).2.2.1
  have hMZ : ∀ᶠ W in 𝓝 Z, ∀ (hW : fieldStar W = W) (hWtr : W ∈ tracelessFields n _),
      coarseLogC L N W = coarseLogC L N Z →
        torusSpecialUnitaryBlockAverageMap L N (specialUnitaryField W hW hWtr) =
          specialUnitaryField _ hb b.2 := by
    filter_upwards [hball] with W hW hWs hWtr hWc
    exact (hηP (by simpa using hW)).2.1 hWs hWtr b hb b.2 (hWc.trans hcoarse)
  have hmin' : IsMinOn (fun U ↦ plaquetteAction (Pi.single · 1)
      (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField U))
      (specialUnitaryAxialCompetitors n L N o ε (specialUnitaryField _ hb b.2))
      (specialUnitaryField Z hZs hZtr) := by
    rw [hUZ']
    exact hmin
  have hp' : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZs hZtr) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ε := by
    rw [hUZ']
    exact fun p ↦ (hUp p).trans_le hνε
  have hloc := isLocalMinOn_tracelessAxialWilson_of_isMinOn (Z := ⟨Z, hZV⟩) ho ho' hZs hmin'
    hp' htrZ hMZ
  have hfst := hPZ.2.2.2 hZV (Subtype.ext hZs) hloc
  have hG : tracelessAxialConstraint n L N o ⟨Z, hZV⟩ = b := by
    rw [tracelessAxialConstraint_apply]
    change tracelessProj n _ (coarseLogC L N Z) = b
    rw [hcoarse, tracelessProj_coe]
  rw [hG] at hfst
  have hZZ : ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = Z := by rw [hfst]
  refine ⟨by rw [hZZ]; exact hZs, ?_⟩
  rw [← hUZ']
  funext l
  apply Subtype.ext
  simp only [coe_specialUnitaryField, hZZ]

/-- **The `SU(n)` background field is the minimiser** (T. Bałaban, CMP 102 (1985), Theorem 1 for
the gauge group `SU(n)`: the critical orbit is a minimum; one averaging step on the torus
`(ℤ/LN)^ι`). For a chart `ψ` of the constrained critical points of the `SU(n)` problem, an
ordering `o` of all the directions and `0 < ε` with `((d + 1) L)² · 2 ε < 1`: for Hermitian
traceless coarse data `b` near `0` the special unitary background field
`U b = exp (i Z b)` lies among the `SU(n)` competitors (block axial gauge, every plaquette within
`ε` of `1`, `SU(n)` block average `V = exp (i b)`, `specialUnitaryAxialCompetitors`) and is the
unique minimiser there of the Wilson action `∑_p Re Tr (1 - U(∂p))`: a minimiser exists by
compactness (`isCompact_specialUnitaryAxialCompetitors`), has action at most that of `U b`,
hence small plaquettes (`exists_pos_norm_plaquetteHolonomy_sub_one_lt`), hence is `U b`
(`IsSpecialUnitaryBackgroundFieldChart.exists_eq_of_isMinOn`). -/
theorem IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn
    {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
    (hψ : IsSpecialUnitaryBackgroundFieldChart n L N o ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε : ℝ} (hε : 0 < ε) (hεL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ε) < 1) :
    ∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0,
      ∀ hb : fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b,
      ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1,
        specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1) ∈
            specialUnitaryAxialCompetitors n L N o ε (specialUnitaryField _ hb b.2) ∧
        ∀ U ∈ specialUnitaryAxialCompetitors n L N o ε (specialUnitaryField _ hb b.2),
          plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField
                (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) ≤
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField U) ∧
          (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField U) =
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField
                (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) →
            U = specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1)) := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_norm_plaquetteHolonomy_sub_one_lt (n := n) (ι := ι) (L := L)
    (N := N)
  obtain ⟨ν, hν0, hkey⟩ := hψ.exists_eq_of_isMinOn ho ho' hε
  have hδ : 0 < min ν ε := lt_min hν0 hε
  have hb₄ : ∀ᶠ b : tracelessFields n (LatticeLink (ι → ZMod N) ι) in 𝓝 0,
      ‖(b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)‖ < ν := by
    have h : Tendsto (fun b : tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
        ‖(b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_subtype_val.norm.tendsto
        (0 : tracelessFields n (LatticeLink (ι → ZMod N) ι))
    exact h.eventually (gt_mem_nhds hν0)
  have hb₅ : ∀ᶠ b in 𝓝 0, (wilsonActionC (Pi.single · 1) (traceCLM n)
      ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)).re < c * min ν ε ^ 2 := by
    have hW := (Complex.continuous_re.continuousAt.comp
      (analyticAt_wilsonActionC (Pi.single · 1) (traceCLM n)
        (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)).continuousAt).tendsto
    have h := hW.comp hψ.tendsto_coe_fst
    simp only [Function.comp_def, wilsonActionC_zero, Complex.zero_re] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hψ.eventually_tracelessAxialStar, hψ.eventually_coarseLogC_eq, hb₄, hb₅,
    hψ.tendsto_coe_fst.eventually
      (eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField (n := n) (ι := ι)
        (L := L) (N := N))] with b hb₁ hb₂ hb₄ hb₅ hbM hb
  obtain ⟨hZb, -⟩ := hb₁ (Subtype.ext hb)
  have hZbs : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1 :=
    congrArg Subtype.val hZb
  refine ⟨hZbs, ?_⟩
  have hSb : plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
      Finset.univ (toUnitaryField
        (specialUnitaryField _ hZbs (coe_mem_tracelessFields o (ψ b).1))) < c * min ν ε ^ 2 := by
    rw [plaquetteAction_toUnitaryField_specialUnitaryField]
    exact hb₅
  have hUbK : specialUnitaryField _ hZbs (coe_mem_tracelessFields o (ψ b).1) ∈
      specialUnitaryAxialCompetitors n L N o ε (specialUnitaryField _ hb b.2) :=
    ⟨pathHolonomy_specialUnitaryField_torusAxial ho ho' (coe_mem_axialFields o (ψ b).1) hZbs
        (coe_mem_tracelessFields o (ψ b).1),
      fun p ↦ (hc hδ _ hSb p).le.trans (min_le_right _ _),
      hbM hZbs (coe_mem_tracelessFields o (ψ b).1) b hb b.2 hb₂⟩
  have hsmall : ∀ U ∈ specialUnitaryAxialCompetitors n L N o ε (specialUnitaryField _ hb b.2),
      IsMinOn (fun U ↦ plaquetteAction (Pi.single · 1)
          (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField U))
        (specialUnitaryAxialCompetitors n L N o ε (specialUnitaryField _ hb b.2)) U →
      U = specialUnitaryField _ hZbs (coe_mem_tracelessFields o (ψ b).1) := by
    intro U hU hmin
    have hSU := (isMinOn_iff.1 hmin _ hUbK).trans_lt hSb
    obtain ⟨_, hU'⟩ := hkey b hb hb₄ U hU hmin fun p ↦ (hc hδ U hSU p).trans_le (min_le_left _ _)
    exact hU'
  obtain ⟨U₀, hU₀K, hU₀⟩ := (isCompact_specialUnitaryAxialCompetitors hε hεL _).exists_isMinOn
    ⟨_, hUbK⟩ continuous_plaquetteAction_toUnitaryField.continuousOn
  have hU₀b := hsmall U₀ hU₀K hU₀
  refine ⟨hUbK, fun U hU ↦ ⟨?_, fun hSeq ↦ hsmall U hU ?_⟩⟩
  · rw [← hU₀b]
    exact isMinOn_iff.1 hU₀ U hU
  · refine isMinOn_iff.2 fun V hV ↦ ?_
    have h := isMinOn_iff.1 hU₀ V hV
    rw [hU₀b] at h
    exact hSeq.trans_le h

open scoped ComplexOrder in
/-- **The `SU(n)` background field is the minimiser up to gauge** (CMP 102, Theorem 1 for
`SU(n)`: the unique regular critical orbit is a minimum). For Hermitian traceless coarse data `b`
near `0`, among all special unitary fields with every plaquette within `ε` of `1` and `SU(n)`
block average `V = exp (i b)`, the special unitary background field `U b` minimises the Wilson
action, and every minimiser is a gauge transform of `U b` by an `SU(n)`-valued transformation
equal to `1` at the block centres. Every field is brought to the block axial gauge by such a
transformation (`exists_torusBlockAxialGauge`), which preserves the plaquettes, the `SU(n)`
block average (`torusSpecialUnitaryBlockAverageMap_gaugeTransform`) and the action. -/
theorem IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform
    {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
    (hψ : IsSpecialUnitaryBackgroundFieldChart n L N o ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε : ℝ} (hε : 0 < ε) (hεL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ε) < 1) :
    ∀ᶠ (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) in 𝓝 0,
      ∀ hb : fieldStar (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = b,
      ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1,
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ ε) →
          torusSpecialUnitaryBlockAverageMap L N U = specialUnitaryField _ hb b.2 →
          plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField
                (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) ≤
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField U) ∧
          (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField U) =
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
              Finset.univ (toUnitaryField
                (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) →
            ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
              (∀ z, u (torusBlockCenter L N z) = 1) ∧
              U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (specialUnitaryField _ hZ (coe_mem_tracelessFields o (ψ b).1))) := by
  filter_upwards [hψ.eventually_isMinOn ho ho' hε hεL] with b hb' hb
  obtain ⟨hZ, -, hmin⟩ := hb' hb
  refine ⟨hZ, fun U hUp hUM ↦ ?_⟩
  obtain ⟨u, hu₁, hu⟩ := exists_torusBlockAxialGauge ho ho' U
  set U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hU'
  have hM : torusSpecialUnitaryBlockAverageMap L N U' = specialUnitaryField _ hb b.2 := by
    rw [hU', torusSpecialUnitaryBlockAverageMap_gaugeTransform, hUM]
    funext c
    simp [gaugeTransform_apply, hu₁]
  have hK : U' ∈ specialUnitaryAxialCompetitors n L N o ε (specialUnitaryField _ hb b.2) :=
    ⟨hu, fun p ↦ by rw [norm_coe_plaquetteHolonomy_gaugeTransform_sub_one]; exact hUp p, hM⟩
  have hS := plaquetteAction_toUnitaryField_gaugeTransform u U
  obtain ⟨h₁, h₂⟩ := hmin U' hK
  refine ⟨hS ▸ h₁, fun hSeq ↦ ⟨u⁻¹, fun z ↦ by simp [hu₁], ?_⟩⟩
  rw [← h₂ (hS.trans hSeq), hU', gaugeTransform_inv_gaugeTransform]

end Global

end LatticeGauge
