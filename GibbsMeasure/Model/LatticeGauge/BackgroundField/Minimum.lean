/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Map
public import GibbsMeasure.Model.LatticeGauge.AxialEstimate
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.Compact
public import Mathlib.Analysis.Calculus.LagrangeMultipliers
public import GibbsMeasure.Mathlib.Topology.Algebra.Star.SelfAdjoint

/-!
# The background field is the minimiser

T. Bałaban, CMP 102 (1985), Theorem 1: the regular critical orbit of the Wilson action on
`{U | M(U) = V}` is a minimum. On the torus `(ℤ/LN)^ι`, one averaging step, for a faithful
positive trace `τ` on a finite-dimensional C⋆-algebra `A` and an ordering `o` of all directions:

**Theorem** (`IsBackgroundFieldChart.eventually_isMinOn`). Fix `0 < ε` with
`((d + 1) L)² · 2 ε < 1`. For Hermitian coarse data `b` near `0`, `V = exp (i b)`, the unitary
background field `U b = exp (i Z b)` lies among the competitors (`axialCompetitors`: block axial
gauge, every plaquette holonomy within `ε` of `1`, block average (0.4) equal to `V`) and is their
unique minimiser for the Wilson action `∑_p Re τ (1 - U(∂p))` (2B's `plaquetteAction`).
Without the gauge condition (`IsBackgroundFieldChart.eventually_isMinOn_gaugeTransform`): among
all unitary fields with plaquettes within `ε` of `1` and block average `V`, `U b` minimises the
action, and every minimiser is a gauge transform of `U b` by a transformation equal to `1` at
the block centres: the unique critical orbit.

**Proof.**
* *Compactness.* The unitary group of `A` is compact (`isCompact_unitary`), the competitors are
  closed in the compact space of fields (`isCompact_axialCompetitors`, the block average being
  continuous on small plaquettes), so a minimiser exists.
* *Small action, small fields.* A faithful positive trace dominates the square of the norm in
  finite dimension (`exists_pos_mul_norm_sq_le_re_map_mul_star`), so
  `c / 2 ‖U(∂p) - 1‖² ≤ ∑ Re τ (1 - U(∂p))` (`mul_norm_sq_le_plaquetteAction`): a minimiser has
  action at most that of `U b`, hence small plaquettes, hence, by the nonlinear axial-gauge
  estimate (`norm_sub_one_le_of_torusAxial`), all links near `1`; it is the unitary field of its
  argument (`unitaryField_argSelfAdjoint`), a small Hermitian axial field.
* *First-order condition.* A Hermitian axial field minimising the real action locally on its
  constraint set is a complex constrained critical point: the Lagrange multiplier theorem in real
  coordinates (`axialExt`, `reFieldCLM`, `imFieldCLM`) and the splitting of complex directions
  into Hermitian parts (`fderiv_wilsonActionC_eq_zero_of_isLocalMin`); the multiplier is
  `f′(Z) ∘ face ∘ (g′(Z) ∘ face)⁻¹` (`multiplier`, `eq_multiplier_comp_of_isUnit`), which tends to
  `0` at the flat field (`tendsto_multiplier`).
* *Uniqueness.* The minimiser, with its multiplier, is then in the neighbourhood of `(0, 0, 0)`
  where the chart is the only constrained critical point
  (`IsBackgroundFieldChart.eventually_eq_of_isLocalMin`), so it is the background field.

**Differences from the quoted statement.** One averaging step; the competitors have plaquettes
within a fixed `ε` (Bałaban's regular configurations, with `ε` independent of `b`) but the
neighbourhood of `b` is the volume-dependent one of the implicit function theorem.
-/

@[expose] public section

open Complex Filter Topology NormedSpace ComplexConjugate

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### Real and imaginary parts of a field -/

section ReIm

variable {Y : Type*}

theorem fieldStar_reField (k : Y → A) :
    fieldStar ((2⁻¹ : ℂ) • (k + fieldStar k)) = (2⁻¹ : ℂ) • (k + fieldStar k) := by
  rw [fieldStar_smul, map_add, fieldStar_fieldStar, add_comm, map_inv₀, map_ofNat]

theorem fieldStar_imField (k : Y → A) :
    fieldStar ((-I / 2) • (k - fieldStar k)) = (-I / 2) • (k - fieldStar k) := by
  rw [fieldStar_smul, map_sub, fieldStar_fieldStar, map_div₀, map_neg, conj_I, map_ofNat,
    ← neg_sub, smul_neg, ← neg_smul, neg_div, neg_neg]

/-- A field is its real part plus `i` times its imaginary part, both Hermitian. -/
theorem eq_reField_add_I_smul_imField (k : Y → A) :
    k = (2⁻¹ : ℂ) • (k + fieldStar k) + I • ((-I / 2) • (k - fieldStar k)) := by
  rw [smul_smul, show I * (-I / 2) = (2⁻¹ : ℂ) by rw [mul_div_assoc', mul_neg, I_mul_I]; ring,
    ← smul_add, add_add_sub_cancel, ← two_smul ℂ k, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

/-- If `u + i v = 0` with `u`, `v` Hermitian, then `u = v = 0`. -/
theorem eq_zero_of_add_I_smul_eq_zero {u v : Y → A} (hu : fieldStar u = u)
    (hv : fieldStar v = v) (h : u + I • v = 0) : u = 0 ∧ v = 0 := by
  have h' : u - I • v = 0 := by
    have := congrArg fieldStar h
    rwa [map_add, fieldStar_smul, hu, hv, conj_I, neg_smul, ← sub_eq_add_neg, map_zero] at this
  have hu0 : u = 0 := by
    have h2 : (2 : ℂ) • u = 0 := by
      rw [two_smul]
      calc u + u = (u + I • v) + (u - I • v) := by abel
        _ = 0 := by rw [h, h', add_zero]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨hu0, ?_⟩
  rw [hu0, zero_add] at h
  exact (smul_eq_zero.1 h).resolve_left I_ne_zero

end ReIm

/-! ### The axial fields in coordinates -/

section OffAxial

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] (o : List ι)

variable (L N) in
/-- The links off the axial trees of the blocks. -/
abbrev offAxialLinks : Type _ :=
  {l : LatticeLink (ι → ZMod (L * N)) ι // l ∉ axialLinks L N o}

noncomputable instance : Fintype (offAxialLinks L N o) := Fintype.ofFinite _

open Classical in
variable (A L N) in
/-- **The axial fields in coordinates**: a field on the links off the axial trees, extended by
`0` on the trees. -/
noncomputable def axialExt :
    (offAxialLinks L N o → A) →L[ℝ] (LatticeLink (ι → ZMod (L * N)) ι → A) where
  toFun Y l := if h : l ∈ axialLinks L N o then 0 else Y ⟨l, h⟩
  map_add' Y Y' := by
    funext l
    by_cases h : l ∈ axialLinks L N o <;> simp [h]
  map_smul' r Y := by
    funext l
    by_cases h : l ∈ axialLinks L N o <;> simp [h]
  cont := continuous_pi fun l ↦ by
    by_cases h : l ∈ axialLinks L N o
    · simp only [h, ↓reduceDIte]
      exact continuous_const
    · simp only [h, ↓reduceDIte]
      exact continuous_apply _

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem axialExt_apply_of_mem (Y : offAxialLinks L N o → A)
    {l : LatticeLink (ι → ZMod (L * N)) ι} (h : l ∈ axialLinks L N o) :
    axialExt A L N o Y l = 0 := by
  classical
  simp [axialExt, h]

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem axialExt_apply_of_notMem (Y : offAxialLinks L N o → A)
    {l : LatticeLink (ι → ZMod (L * N)) ι} (h : l ∉ axialLinks L N o) :
    axialExt A L N o Y l = Y ⟨l, h⟩ := by
  classical
  simp [axialExt, h]

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem axialExt_mem_axialFields (Y : offAxialLinks L N o → A) :
    axialExt A L N o Y ∈ axialFields A L N o :=
  fun _ hl ↦ axialExt_apply_of_mem o Y hl

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem axialExt_fieldStar (Y : offAxialLinks L N o → A) :
    axialExt A L N o (fieldStar Y) = fieldStar (axialExt A L N o Y) := by
  funext l
  rw [fieldStar_apply]
  by_cases h : l ∈ axialLinks L N o
  · rw [axialExt_apply_of_mem o _ h, axialExt_apply_of_mem o _ h, star_zero]
  · rw [axialExt_apply_of_notMem o _ h, axialExt_apply_of_notMem o _ h, fieldStar_apply]

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem axialExt_smul (c : ℂ) (Y : offAxialLinks L N o → A) :
    axialExt A L N o (c • Y) = c • axialExt A L N o Y := by
  funext l
  by_cases h : l ∈ axialLinks L N o
  · simp [axialExt_apply_of_mem o _ h]
  · simp [axialExt_apply_of_notMem o _ h]

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- The coordinates of an axial field. -/
theorem axialExt_restrict {h : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hh : h ∈ axialFields A L N o) : axialExt A L N o (fun l ↦ h l.1) = h := by
  funext l
  by_cases hl : l ∈ axialLinks L N o
  · rw [axialExt_apply_of_mem o _ hl, hh l hl]
  · rw [axialExt_apply_of_notMem o _ hl]

end OffAxial

/-! ### Real and imaginary parts as real linear maps -/

section ReImCLM

variable {Y : Type*}

/-- The real part `(Y + Y⋆) / 2` of a field, a real continuous linear map. -/
noncomputable def reFieldCLM : (Y → A) →L[ℝ] (Y → A) where
  toFun k := (2⁻¹ : ℂ) • (k + fieldStar k)
  map_add' k k' := by
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' r k := by
    simp only [RingHom.id_apply]
    rw [map_smul, ← smul_add, smul_comm]
  cont := (continuous_id.add fieldStar.continuous).const_smul (2⁻¹ : ℂ)

/-- The imaginary part `(Y - Y⋆) / (2 i)` of a field, a real continuous linear map. -/
noncomputable def imFieldCLM : (Y → A) →L[ℝ] (Y → A) where
  toFun k := (-I / 2) • (k - fieldStar k)
  map_add' k k' := by
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' r k := by
    simp only [RingHom.id_apply]
    rw [map_smul, ← smul_sub, smul_comm]
  cont := (continuous_id.sub fieldStar.continuous).const_smul (-I / 2 : ℂ)

theorem reFieldCLM_apply (k : Y → A) : reFieldCLM k = (2⁻¹ : ℂ) • (k + fieldStar k) :=
  rfl

theorem imFieldCLM_apply (k : Y → A) : imFieldCLM k = (-I / 2) • (k - fieldStar k) :=
  rfl

theorem reFieldCLM_of_fieldStar {k : Y → A} (hk : fieldStar k = k) : reFieldCLM k = k := by
  rw [reFieldCLM_apply, hk, ← two_smul ℂ k, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem imFieldCLM_of_fieldStar {k : Y → A} (hk : fieldStar k = k) : imFieldCLM k = 0 := by
  rw [imFieldCLM_apply, hk, sub_self, smul_zero]

theorem fieldStar_add_I_smul {u v : Y → A} (hu : fieldStar u = u) (hv : fieldStar v = v) :
    fieldStar (u + I • v) = u - I • v := by
  rw [map_add, fieldStar_smul, hu, hv, conj_I, neg_smul, ← sub_eq_add_neg]

theorem reFieldCLM_add_I_smul {u v : Y → A} (hu : fieldStar u = u) (hv : fieldStar v = v) :
    reFieldCLM (u + I • v) = u := by
  rw [reFieldCLM_apply, fieldStar_add_I_smul hu hv, add_add_sub_cancel, ← two_smul ℂ u,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem imFieldCLM_add_I_smul {u v : Y → A} (hu : fieldStar u = u) (hv : fieldStar v = v) :
    imFieldCLM (u + I • v) = v := by
  rw [imFieldCLM_apply, fieldStar_add_I_smul hu hv, add_sub_sub_cancel, ← two_smul ℂ (I • v),
    smul_smul, smul_smul]
  have : -I / 2 * 2 * I = 1 := by
    rw [div_mul_cancel₀ _ two_ne_zero, neg_mul, I_mul_I, neg_neg]
  rw [this, one_smul]

end ReImCLM

/-! ### The first-order condition at a constrained real minimum -/

section FirstOrder

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
  (τ : A →L[ℂ] ℂ)

/-- **The first-order condition at a constrained real minimum.** Let `Z₀` be a Hermitian axial
field at which the real Wilson action is locally minimal among the Hermitian axial fields with
the same constraint value, the constraint being analytic at `Z₀`, equivariant under the adjoint
near `Z₀`, with a derivative onto from the axial fields. Then the complex derivative of the
holomorphic Wilson action at `Z₀` vanishes on the axial fields in the kernel of the derivative of
the constraint. The proof applies the Lagrange multiplier theorem
(`IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt`) in the real coordinates `Y` of the axial
fields, to the action of the real part of `Y` under the constraint
`-i log M(exp (i Re Y)) + i D(Im Y)` (`D` the derivative of the constraint at `Z₀`), whose
derivative is onto, and then splits complex directions into real and imaginary parts. -/
theorem fderiv_wilsonActionC_eq_zero_of_isLocalMin (hτstar : ∀ a, τ (star a) = conj (τ a))
    {Z₀ : LatticeLink (ι → ZMod (L * N)) ι → A} (hZ₀ : Z₀ ∈ axialFields A L N o)
    (hσ : fieldStar Z₀ = Z₀)
    (hsym : ∀ᶠ W in 𝓝 Z₀, coarseLogC L N (fieldStar W) = fieldStar (coarseLogC L N W))
    (han : AnalyticAt ℂ (coarseLogC L N) Z₀)
    (hsurj : ∀ B, ∃ h ∈ axialFields A L N o, fderiv ℂ (coarseLogC L N) Z₀ h = B)
    (hmin : ∀ᶠ Z in 𝓝 Z₀, Z ∈ axialFields A L N o → fieldStar Z = Z →
      coarseLogC L N Z = coarseLogC L N Z₀ →
        (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 Z₀).re ≤
            (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 Z).re)
    {h : LatticeLink (ι → ZMod (L * N)) ι → A} (hh : h ∈ axialFields A L N o)
    (hg : fderiv ℂ (coarseLogC L N) Z₀ h = 0) :
    fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) Z₀ h = 0 := by
  set E := axialExt A L N o with hE
  set Dg := fderiv ℂ (coarseLogC L N) Z₀ with hDg
  set DW := fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) Z₀ with hDW
  set R := reFieldCLM (A := A) (Y := offAxialLinks L N o) with hR
  set K := imFieldCLM (A := A) (Y := offAxialLinks L N o) with hK
  set Y₀ : offAxialLinks L N o → A := fun l ↦ Z₀ l.1 with hY₀
  have hEY₀ : E Y₀ = Z₀ := axialExt_restrict o hZ₀
  have hY₀s : fieldStar Y₀ = Y₀ := by
    funext l
    exact congrFun hσ l.1
  have hRY₀ : R Y₀ = Y₀ := reFieldCLM_of_fieldStar hY₀s
  have hKY₀ : K Y₀ = 0 := imFieldCLM_of_fieldStar hY₀s
  have hWan : AnalyticAt ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) Z₀ :=
    analyticAt_wilsonActionC (Γ := unitary A) _ τ 1 _
  have sW (k : LatticeLink (ι → ZMod (L * N)) ι → A) : DW (fieldStar k) = conj (DW k) := by
    have h₁ := fderiv_apply_map_of_eventually_eq_real fieldStar
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) hWan.differentiableAt
      (by rw [hσ]; exact hWan.differentiableAt)
      (Eventually.of_forall fun W ↦ by
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
        exact wilsonActionC_star _ τ hτstar W) k
    rw [hσ] at h₁
    simpa using h₁
  have sg (k : LatticeLink (ι → ZMod (L * N)) ι → A) : Dg (fieldStar k) = fieldStar (Dg k) := by
    have h₁ : fderiv ℂ (coarseLogC L N) (fieldStar Z₀) (fieldStar k) =
        fieldStar (fderiv ℂ (coarseLogC L N) Z₀ k) :=
      fderiv_apply_map_of_eventually_eq_real fieldStar fieldStar han.differentiableAt
        (by rw [hσ]; exact han.differentiableAt) (hsym.mono fun W hW ↦ by exact hW) k
    rwa [hσ] at h₁
  -- the real problem in coordinates
  set φ : (offAxialLinks L N o → A) → ℝ :=
    fun Y ↦ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 (E (R Y))).re with hφdef
  set f : (offAxialLinks L N o → A) → (LatticeLink (ι → ZMod N) ι → A) :=
    fun Y ↦ coarseLogC L N (E (R Y)) + I • Dg (E (K Y)) with hfdef
  have hW' : HasStrictFDerivAt (wilsonActionC (Γ := unitary A)
      (Pi.single · 1) τ 1) (DW.restrictScalars ℝ) Z₀ :=
    hWan.hasStrictFDerivAt.restrictScalars ℝ
  have hg' : HasStrictFDerivAt (coarseLogC L N) (Dg.restrictScalars ℝ) Z₀ :=
    han.hasStrictFDerivAt.restrictScalars ℝ
  have hER : HasStrictFDerivAt (fun Y ↦ E (R Y)) (E ∘L R) Y₀ := (E ∘L R).hasStrictFDerivAt
  have hERY₀ : E (R Y₀) = Z₀ := by rw [hRY₀, hEY₀]
  have hφ' : HasStrictFDerivAt φ (Complex.reCLM ∘L ((DW.restrictScalars ℝ) ∘L (E ∘L R))) Y₀ := by
    have h₁ : HasStrictFDerivAt (fun Y ↦ wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
        (E (R Y)))
        ((DW.restrictScalars ℝ) ∘L (E ∘L R)) Y₀ :=
      HasStrictFDerivAt.comp (g := wilsonActionC (Γ := unitary A)
          (Pi.single · 1) τ 1) (f := fun Y ↦ E (R Y)) Y₀
        (by rw [hERY₀]; exact hW') hER
    exact Complex.reCLM.hasStrictFDerivAt.comp Y₀ h₁
  set f' : (offAxialLinks L N o → A) →L[ℝ] (LatticeLink (ι → ZMod N) ι → A) :=
    (Dg.restrictScalars ℝ) ∘L (E ∘L R) + I • ((Dg.restrictScalars ℝ) ∘L (E ∘L K)) with hf'def
  have hf' : HasStrictFDerivAt f f' Y₀ := by
    have h₁ : HasStrictFDerivAt (fun Y ↦ coarseLogC L N (E (R Y)))
        ((Dg.restrictScalars ℝ) ∘L (E ∘L R)) Y₀ :=
      HasStrictFDerivAt.comp (g := coarseLogC L N) (f := fun Y ↦ E (R Y)) Y₀
        (by rw [hERY₀]; exact hg') hER
    have h₂ : HasStrictFDerivAt (fun Y ↦ I • Dg (E (K Y)))
        (I • ((Dg.restrictScalars ℝ) ∘L (E ∘L K))) Y₀ :=
      (I • ((Dg.restrictScalars ℝ) ∘L (E ∘L K))).hasStrictFDerivAt
    exact h₁.add h₂
  have hf'_apply (Y : offAxialLinks L N o → A) : f' Y = Dg (E (R Y)) + I • Dg (E (K Y)) := rfl
  have hstarE (Y : offAxialLinks L N o → A) (hY : fieldStar Y = Y) : fieldStar (E Y) = E Y := by
    rw [← axialExt_fieldStar, hY]
  -- the minimum in coordinates
  have hcont : Tendsto (fun Y ↦ E (R Y)) (𝓝 Y₀) (𝓝 Z₀) := by
    have := ((E ∘L R).continuous.tendsto Y₀)
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_def, Function.comp_apply,
      hERY₀] using this
  have hsym₀ : coarseLogC L N Z₀ = fieldStar (coarseLogC L N Z₀) := by
    have := hsym.self_of_nhds
    rwa [hσ] at this
  have hmin' : IsLocalMinOn φ {Y | f Y = f Y₀} Y₀ := by
    have hfY₀ : f Y₀ = coarseLogC L N Z₀ := by
      simp only [hfdef, hKY₀, map_zero, smul_zero, add_zero, hERY₀]
    filter_upwards [nhdsWithin_le_nhds (hcont.eventually hsym),
      nhdsWithin_le_nhds (hcont.eventually hmin), self_mem_nhdsWithin] with Y hYs hYm hYf
    have hRs : fieldStar (R Y) = R Y := fieldStar_reField Y
    have hKs : fieldStar (K Y) = K Y := fieldStar_imField Y
    have hZs : fieldStar (E (R Y)) = E (R Y) := hstarE _ hRs
    have hu : fieldStar (coarseLogC L N (E (R Y)) - coarseLogC L N Z₀) =
        coarseLogC L N (E (R Y)) - coarseLogC L N Z₀ := by
      rw [map_sub, ← hYs, hZs, ← hsym₀]
    have hv : fieldStar (Dg (E (K Y))) = Dg (E (K Y)) := by rw [← sg, hstarE _ hKs]
    have h0 : (coarseLogC L N (E (R Y)) - coarseLogC L N Z₀) + I • Dg (E (K Y)) = 0 := by
      have : f Y = f Y₀ := hYf
      rw [hfY₀] at this
      simp only [hfdef] at this
      rw [sub_add_eq_add_sub, this, sub_self]
    have hc := (eq_zero_of_add_I_smul_eq_zero hu hv h0).1
    have hφY₀ : φ Y₀ =
        (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 Z₀).re := by simp only [hφdef, hERY₀]
    rw [hφY₀]
    exact hYm (axialExt_mem_axialFields o _) hZs (sub_eq_zero.1 hc)
  obtain ⟨Λ, Λ₀, hne, hΛ⟩ := IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt
    (Or.inl hmin' : IsLocalExtrOn φ {Y | f Y = f Y₀} Y₀) hf' hφ'
  -- the derivative of the constraint is onto
  have hre (k : LatticeLink (ι → ZMod (L * N)) ι → A) (hk : k ∈ axialFields A L N o) :
      (2⁻¹ : ℂ) • (k + fieldStar k) ∈ axialFields A L N o :=
    (axialFields A L N o).smul_mem _ ((axialFields A L N o).add_mem hk (star_mem_axialFields o hk))
  have him (k : LatticeLink (ι → ZMod (L * N)) ι → A) (hk : k ∈ axialFields A L N o) :
      (-I / 2) • (k - fieldStar k) ∈ axialFields A L N o :=
    (axialFields A L N o).smul_mem _ ((axialFields A L N o).sub_mem hk (star_mem_axialFields o hk))
  have hDre (k : LatticeLink (ι → ZMod (L * N)) ι → A) (hk : fieldStar (Dg k) = Dg k) :
      Dg ((2⁻¹ : ℂ) • (k + fieldStar k)) = Dg k := by
    rw [map_smul, map_add, sg, hk, ← two_smul ℂ (Dg k), smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  have hherm (w : LatticeLink (ι → ZMod N) ι → A) (hw : fieldStar w = w) :
      ∃ k ∈ axialFields A L N o, fieldStar k = k ∧ Dg k = w := by
    obtain ⟨k, hk, hkw⟩ := hsurj w
    refine ⟨_, hre k hk, fieldStar_reField k, ?_⟩
    rw [hDre k (by rw [hkw, hw]), hkw]
  have hons : Function.Surjective f' := by
    intro w
    obtain ⟨k₁, hk₁, hk₁s, hk₁w⟩ := hherm _ (fieldStar_reField w)
    obtain ⟨k₂, hk₂, hk₂s, hk₂w⟩ := hherm _ (fieldStar_imField w)
    set Y₁ : offAxialLinks L N o → A := fun l ↦ k₁ l.1
    set Y₂ : offAxialLinks L N o → A := fun l ↦ k₂ l.1
    have hY₁s : fieldStar Y₁ = Y₁ := by
      funext l
      exact congrFun hk₁s l.1
    have hY₂s : fieldStar Y₂ = Y₂ := by
      funext l
      exact congrFun hk₂s l.1
    refine ⟨Y₁ + I • Y₂, ?_⟩
    rw [hf'_apply, reFieldCLM_add_I_smul hY₁s hY₂s, imFieldCLM_add_I_smul hY₁s hY₂s,
      axialExt_restrict o hk₁, axialExt_restrict o hk₂, hk₁w, hk₂w]
    exact (eq_reField_add_I_smul_imField w).symm
  have hΛ₀ : Λ₀ ≠ 0 := by
    rintro rfl
    apply hne
    have hΛ0 : Λ = 0 := by
      refine LinearMap.ext fun w ↦ ?_
      obtain ⟨Y, rfl⟩ := hons w
      simpa using hΛ Y
    simp [hΛ0]
  have hker (Y : offAxialLinks L N o → A) (hY : f' Y = 0) :
      (DW (E (R Y))).re = 0 := by
    have h₁ := hΛ Y
    rw [hY, map_zero, zero_add, smul_eq_mul] at h₁
    exact (mul_eq_zero.1 h₁).resolve_left hΛ₀
  -- real and imaginary parts of a direction
  set h₁ := (2⁻¹ : ℂ) • (h + fieldStar h)
  set h₂ := (-I / 2) • (h - fieldStar h)
  have hdec := eq_reField_add_I_smul_imField h
  have hs₁ : fieldStar h₁ = h₁ := fieldStar_reField h
  have hs₂ : fieldStar h₂ = h₂ := fieldStar_imField h
  have hgs : Dg h₁ + I • Dg h₂ = 0 := by
    rw [← map_smul, ← map_add, ← hdec, hg]
  have hgs₁ : fieldStar (Dg h₁) = Dg h₁ := by rw [← sg, hs₁]
  have hgs₂ : fieldStar (Dg h₂) = Dg h₂ := by rw [← sg, hs₂]
  obtain ⟨hg₁, hg₂⟩ := eq_zero_of_add_I_smul_eq_zero hgs₁ hgs₂ hgs
  have hpart (k : LatticeLink (ι → ZMod (L * N)) ι → A) (hk : k ∈ axialFields A L N o)
      (hks : fieldStar k = k) (hgk : Dg k = 0) : DW k = 0 := by
    set Yk : offAxialLinks L N o → A := fun l ↦ k l.1
    have hYks : fieldStar Yk = Yk := by
      funext l
      exact congrFun hks l.1
    have hEk : E Yk = k := axialExt_restrict o hk
    have hf'k : f' Yk = 0 := by
      rw [hf'_apply, reFieldCLM_of_fieldStar hYks, imFieldCLM_of_fieldStar hYks, map_zero,
        map_zero, smul_zero, add_zero, hEk, hgk]
    have hre0 := hker Yk hf'k
    rw [reFieldCLM_of_fieldStar hYks, hEk] at hre0
    have hreal : conj (DW k) = DW k := by rw [← sW, hks]
    apply Complex.ext
    · exact hre0
    · have := congrArg Complex.im hreal
      rw [Complex.conj_im] at this
      simp only [Complex.zero_im]
      linarith
  have hW₁ := hpart h₁ (hre h hh) hs₁ hg₁
  have hW₂ := hpart h₂ (him h hh) hs₂ hg₂
  have hsplit : DW h = DW h₁ + I • DW h₂ := by rw [← map_smul, ← map_add, ← hdec]
  rw [hsplit, hW₁, hW₂, smul_zero, add_zero]

end FirstOrder

/-! ### The multiplier near the flat field -/

section Multiplier

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
  (τ : A →L[ℂ] ℂ)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem faceFieldC_add (B B' : LatticeLink (ι → ZMod N) ι → A) :
    faceFieldC L N (B + B') = faceFieldC L N B + faceFieldC L N B' := by
  funext l
  simp only [faceFieldC, Pi.add_apply]
  split_ifs <;> simp

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem faceFieldC_smul (c : ℂ) (B : LatticeLink (ι → ZMod N) ι → A) :
    faceFieldC L N (c • B) = c • faceFieldC L N B := by
  funext l
  simp only [faceFieldC, Pi.smul_apply]
  split_ifs <;> simp

variable (A L N o) in
/-- **The face field** as a complex continuous linear map into the axial fields, a right inverse
of the linearised block average (`linearAverageC_faceFieldC`). -/
noncomputable def faceFieldCLM [FiniteDimensional ℂ A] :
    (LatticeLink (ι → ZMod N) ι → A) →L[ℂ] axialFields A L N o :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ ⟨faceFieldC L N B, faceFieldC_mem_axialFields o B⟩
      map_add' := fun B B' ↦ Subtype.ext (faceFieldC_add B B')
      map_smul' := fun c B ↦ Subtype.ext (faceFieldC_smul c B) }

@[simp]
theorem coe_faceFieldCLM [FiniteDimensional ℂ A] (B : LatticeLink (ι → ZMod N) ι → A) :
    ((faceFieldCLM A L N o B : axialFields A L N o) : LatticeLink (ι → ZMod (L * N)) ι → A) =
      faceFieldC L N B :=
  rfl

variable [FiniteDimensional ℂ A]

variable (A L N o) in
/-- The derivative of the constraint composed with the face field, the identity at the flat
field (`constraintFace_zero`). -/
noncomputable def constraintFace (Z : axialFields A L N o) :
    (LatticeLink (ι → ZMod N) ι → A) →L[ℂ] (LatticeLink (ι → ZMod N) ι → A) :=
  fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) Z ∘L faceFieldCLM A L N o

theorem constraintFace_zero : constraintFace A L N o 0 = 1 := by
  ext1 B
  rw [constraintFace, ContinuousLinearMap.comp_apply, fderiv_axialConstraint_zero_apply _
    analyticAt_coarseLogC_zero hasDerivAt_coarseLogC_smul_zero, coe_faceFieldCLM,
    linearAverageC_faceFieldC]
  rfl

theorem continuousAt_constraintFace : ContinuousAt (constraintFace A L N o) 0 :=
  (analyticAt_axialConstraint_zero o analyticAt_coarseLogC_zero).fderiv.continuousAt.clm_comp
    continuousAt_const

theorem eventually_isUnit_constraintFace :
    ∀ᶠ Z in 𝓝 (0 : axialFields A L N o), IsUnit (constraintFace A L N o Z) := by
  have h := continuousAt_constraintFace (A := A) (L := L) (N := N) (o := o)
  rw [ContinuousAt, constraintFace_zero] at h
  exact h.eventually (Units.isOpen.mem_nhds isUnit_one)

variable (A L N o) in
/-- **The multiplier** of the axial field `Z`: `f′(Z) ∘ face ∘ (g′(Z) ∘ face)⁻¹`, the Lagrange
multiplier of a constrained critical point near the flat field
(`eq_multiplier_comp_of_isUnit`). -/
noncomputable def multiplier (Z : axialFields A L N o) :
    StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A) :=
  fderiv ℂ (axialWilson A L N o τ) Z ∘L faceFieldCLM A L N o ∘L
    Ring.inverse (constraintFace A L N o Z)

/-- **A functional vanishing on the kernel of the constraint factors through it**, with the
multiplier, when `g′(Z) ∘ face` is invertible. -/
theorem eq_multiplier_comp_of_isUnit {Z : axialFields A L N o}
    (hu : IsUnit (constraintFace A L N o Z))
    (hker : ∀ k, fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) Z k = 0 →
      fderiv ℂ (axialWilson A L N o τ) Z k = 0) :
    fderiv ℂ (axialWilson A L N o τ) Z =
      multiplier A L N o τ Z ∘L fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) Z := by
  ext1 k
  set D := fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) Z
  set k' := faceFieldCLM A L N o (Ring.inverse (constraintFace A L N o Z) (D k))
  have hk' : D k' = D k := by
    have h := congrArg (fun T ↦ T (D k)) (Ring.mul_inverse_cancel _ hu)
    simpa [constraintFace, k', D] using h
  have h₀ := hker (k - k') (by rw [map_sub, hk', sub_self])
  rw [map_sub, sub_eq_zero] at h₀
  rw [h₀]
  rfl

/-- **The multiplier tends to `0` at the flat field.** -/
theorem tendsto_multiplier :
    Tendsto (multiplier A L N o τ) (𝓝 0) (𝓝 0) := by
  have hW : ContinuousAt (fderiv ℂ (axialWilson A L N o τ)) 0 :=
    (analyticAt_axialWilson (L := L) (N := N) o τ 0).fderiv.continuousAt
  have hI : ContinuousAt (fun Z ↦ Ring.inverse (constraintFace A L N o Z)) 0 := by
    have h := NormedRing.inverse_continuousAt (1 : ((LatticeLink (ι → ZMod N) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod N) ι → A))ˣ)
    rw [Units.val_one, ← constraintFace_zero (A := A) (L := L) (N := N) (o := o)] at h
    exact h.comp continuousAt_constraintFace
  have h : ContinuousAt (multiplier A L N o τ) 0 :=
    hW.clm_comp ((continuousAt_const (y := faceFieldCLM A L N o)).clm_comp hI)
  have h0 : multiplier A L N o τ 0 = 0 := by
    simp [multiplier, fderiv_axialWilson_zero]
  rw [ContinuousAt, h0] at h
  exact h

omit [FiniteDimensional ℂ A] in
/-- The derivative of the constraint on the axial fields is that of the constraint on all
fields, restricted. -/
theorem fderiv_axialConstraint_apply {Z : axialFields A L N o}
    (hZ : DifferentiableAt ℂ (coarseLogC L N) (Z : LatticeLink (ι → ZMod (L * N)) ι → A))
    (k : axialFields A L N o) :
    fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) Z k =
      fderiv ℂ (coarseLogC L N) (Z : LatticeLink (ι → ZMod (L * N)) ι → A) k := by
  have h : HasFDerivAt (axialConstraint A L N o (coarseLogC L N))
      (fderiv ℂ (coarseLogC L N) (Z : LatticeLink (ι → ZMod (L * N)) ι → A) ∘L
        (axialFields A L N o).subtypeL) Z :=
    hZ.hasFDerivAt.comp Z (axialFields A L N o).subtypeL.hasFDerivAt
  rw [h.fderiv]
  rfl

omit [FiniteDimensional ℂ A] in
/-- The derivative of the Wilson action on the axial fields is that on all fields, restricted. -/
theorem fderiv_axialWilson_apply (Z : axialFields A L N o) (k : axialFields A L N o) :
    fderiv ℂ (axialWilson A L N o τ) Z k =
      fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)
        (Z : LatticeLink (ι → ZMod (L * N)) ι → A) k := by
  have h : HasFDerivAt (axialWilson A L N o τ)
      (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)
          (Z : LatticeLink (ι → ZMod (L * N)) ι → A) ∘L
        (axialFields A L N o).subtypeL) Z :=
    (analyticAt_wilsonActionC (Γ := unitary A) _ τ 1 _).differentiableAt.hasFDerivAt.comp Z
      (axialFields A L N o).subtypeL.hasFDerivAt
  rw [h.fderiv]
  rfl

end Multiplier

/-! ### Constrained local minima near the flat field are the background field -/

section LocalMin

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
  {τ : A →L[ℂ] ℂ} [FiniteDimensional ℂ A]

/-- **A constrained local minimum near the flat field is the background field.** For a chart
`ψ` of the constrained critical points and a trace with `τ (a⋆) = conj (τ a)`: every Hermitian
axial field `Z` near `0` at which the real Wilson action is locally minimal among the Hermitian
axial fields with the same constraint value is `(ψ b).1`, `b` its constraint value, with the
multiplier `multiplier A L N o τ Z`. -/
theorem IsBackgroundFieldChart.eventually_eq_of_isLocalMin
    {ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (hτstar : ∀ a, τ (star a) = conj (τ a)) :
    ∀ᶠ Z : axialFields A L N o in 𝓝 0, axialStar o Z = Z →
      (∀ᶠ W in 𝓝 (Z : LatticeLink (ι → ZMod (L * N)) ι → A), W ∈ axialFields A L N o →
        fieldStar W = W →
          coarseLogC L N W = coarseLogC L N (Z : LatticeLink (ι → ZMod (L * N)) ι → A) →
          (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
              (Z : LatticeLink (ι → ZMod (L * N)) ι → A)).re ≤
            (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 W).re) →
      ψ (axialConstraint A L N o (coarseLogC L N) Z) = (Z, multiplier A L N o τ Z) := by
  have hval : Tendsto (fun Z : axialFields A L N o ↦ (Z : LatticeLink (ι → ZMod (L * N)) ι → A))
      (𝓝 0) (𝓝 0) := by
    simpa using (axialFields A L N o).subtypeL.continuous.tendsto 0
  have hsym : ∀ᶠ Z : axialFields A L N o in 𝓝 0,
      ∀ᶠ W in 𝓝 (Z : LatticeLink (ι → ZMod (L * N)) ι → A),
        coarseLogC L N (fieldStar W) = fieldStar (coarseLogC L N W) :=
    hval.eventually ((eventually_coarseLogC_star (A := A) (L := L) (N := N)).eventually_nhds.mono
      fun _ h ↦ h.mono fun _ hW ↦ by exact hW)
  have han : ∀ᶠ Z : axialFields A L N o in 𝓝 0,
      AnalyticAt ℂ (coarseLogC L N) (Z : LatticeLink (ι → ZMod (L * N)) ι → A) :=
    hval.eventually
      (analyticAt_coarseLogC_zero (A := A) (ι := ι) (L := L) (N := N)).eventually_analyticAt
  have hS : Tendsto (fun Z : axialFields A L N o ↦
      (axialConstraint A L N o (coarseLogC L N) Z, (Z, multiplier A L N o τ Z))) (𝓝 0)
        (𝓝 (0, (0, 0))) := by
    have h₁ : Tendsto (axialConstraint A L N o (coarseLogC L N)) (𝓝 0) (𝓝 0) := by
      simpa using
        (analyticAt_axialConstraint_zero o analyticAt_coarseLogC_zero).continuousAt.tendsto
    exact h₁.prodMk_nhds (tendsto_id.prodMk_nhds (tendsto_multiplier τ))
  filter_upwards [hsym, han, eventually_isUnit_constraintFace, hS.eventually hψ.2.2.2] with
    Z hZs hZa hZu hZψ hσ hmin
  refine hZψ.1 ⟨rfl, eq_multiplier_comp_of_isUnit τ hZu fun k hk ↦ ?_⟩
  rw [fderiv_axialWilson_apply]
  rw [fderiv_axialConstraint_apply hZa.differentiableAt] at hk
  refine fderiv_wilsonActionC_eq_zero_of_isLocalMin τ hτstar Z.2 (by exact congrArg Subtype.val hσ)
    hZs hZa (fun B ↦ ?_) hmin k.2 hk
  refine ⟨(faceFieldCLM A L N o (Ring.inverse (constraintFace A L N o Z) B) :
    LatticeLink (ι → ZMod (L * N)) ι → A), (faceFieldCLM A L N o _).2, ?_⟩
  rw [← fderiv_axialConstraint_apply hZa.differentiableAt]
  have h := congrArg (fun T ↦ T B) (Ring.mul_inverse_cancel _ hZu)
  simpa [constraintFace] using h

end LocalMin

/-! ### Wilson energy and unitary fields -/

section Energy

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The Wilson energy of a unitary: `Re τ (1 - u) = Re τ ((1 - u) (1 - u)⋆) / 2`. -/
theorem re_map_one_sub_unitary (τ : A →L[ℂ] ℂ) (hτstar : ∀ a, τ (star a) = conj (τ a))
    (u : unitary A) :
    (τ (1 - (u : A))).re = (τ ((1 - (u : A)) * star (1 - (u : A)))).re / 2 := by
  have h : (1 - (u : A)) * star (1 - (u : A)) = (1 + 1 : A) - (u : A) - star (u : A) := by
    simp only [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one,
      Unitary.mul_star_self_of_mem u.2]
    abel
  rw [h]
  simp only [map_sub, map_add, hτstar, Complex.sub_re, Complex.add_re, Complex.conj_re]
  ring

/-- **The plaquette action dominates the plaquettes**: if `c ‖a‖² ≤ Re τ (a a⋆)`, every
plaquette holonomy `u` of a unitary field has `c / 2 ‖u - 1‖² ≤ ∑_p Re τ (1 - U(∂p))`. -/
theorem mul_norm_sq_le_plaquetteAction (τ : A →L[ℂ] ℂ) (hτstar : ∀ a, τ (star a) = conj (τ a))
    (hpos : ∀ a : A, 0 ≤ (τ (a * star a)).re) {c : ℝ}
    (hc : ∀ a : A, c * ‖a‖ ^ 2 ≤ (τ (a * star a)).re)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    c / 2 * ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ^ 2 ≤
      plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ U := by
  have hterm (q : LatticePlaquette (ι → ZMod (L * N)) ι) :
      (Complex.reCLM ∘L τ.restrictScalars ℝ)
        (1 - ((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A)) =
      (τ ((1 - ((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A)) *
        star (1 - ((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A)))).re / 2 := by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply]
    exact re_map_one_sub_unitary τ hτstar _
  rw [plaquetteAction]
  calc c / 2 * ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ^ 2
      ≤ (Complex.reCLM ∘L τ.restrictScalars ℝ)
          (1 - ((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A)) := by
        rw [hterm, ← norm_neg, neg_sub]
        linarith [hc (1 - ((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A))]
    _ ≤ _ := Finset.single_le_sum (f := fun q ↦ (Complex.reCLM ∘L τ.restrictScalars ℝ)
          (1 - ((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A)))
          (fun q _ ↦ by rw [hterm]; exact div_nonneg (hpos _) zero_le_two)
          (Finset.mem_univ p)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem argSelfAdjoint_one : Unitary.argSelfAdjoint (1 : unitary A) = 0 := by
  have h := argSelfAdjoint_expUnitary (x := (0 : selfAdjoint A)) (by simpa using Real.pi_pos)
  rwa [selfAdjoint.expUnitary_zero] at h

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- A unitary field close to `1` is the unitary field of its argument. -/
theorem unitaryField_argSelfAdjoint {Y : Type*} {U : Y → unitary A}
    (hU : ∀ l, ‖((U l : unitary A) : A) - 1‖ < 2) :
    unitaryField (fun l ↦ (Unitary.argSelfAdjoint (U l) : A))
      (funext fun l ↦ (Unitary.argSelfAdjoint (U l)).2) = U := by
  funext l
  exact expUnitary_argSelfAdjoint (hU l)

omit [Fintype ι] in
/-- The unitary field of an axial field is in the block axial gauge. -/
theorem pathHolonomy_unitaryField_torusAxial [Finite ι] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o)
    {Z : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hZ : Z ∈ axialFields A L N o) (hZs : fieldStar Z = Z) (x : ι → ZMod (L * N)) :
    pathHolonomy (Pi.single · 1) (unitaryField Z hZs)
      (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)) = 1 :=
  pathHolonomy_torusAxial_eq_one ho ho' (fun _ l hl ↦ by
    apply Subtype.ext
    rw [coe_unitaryField, hZ l ⟨_, hl⟩, smul_zero, NormedSpace.exp_zero]
    rfl) x

end Energy

/-! ### The competitors -/

section Competitors

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (A L N o) in
/-- **The competitors**: the unitary fields in the block axial gauge with every plaquette
holonomy within `ε` of `1` and block average (0.4) `V`. -/
def axialCompetitors (ε : ℝ) (V : LatticeLink (ι → ZMod N) ι → unitary A) :
    Set (LatticeLink (ι → ZMod (L * N)) ι → unitary A) :=
  {U | (∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1) ∧
    (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε) ∧
    torusBlockAverageMap L N U = V}

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem continuous_coe_plaquetteHolonomy (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    Continuous fun U : LatticeLink (ι → ZMod (L * N)) ι → unitary A ↦
      ((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) := by
  simp only [plaquetteHolonomy_eq_pathHolonomy]
  exact continuous_subtype_val.comp (continuous_pathHolonomy _ _)

theorem continuous_plaquetteAction (τ : A →L[ℝ] ℝ) :
    Continuous fun U : LatticeLink (ι → ZMod (L * N)) ι → unitary A ↦
      plaquetteAction (Pi.single · 1) τ Finset.univ U :=
  continuous_finsetSum _ fun p _ ↦
    τ.continuous.comp (continuous_const.sub (continuous_coe_plaquetteHolonomy p))

omit [NeZero L] [NeZero N] in
/-- **The competitors form a compact set** in a finite-dimensional C⋆-algebra, for
`((d + 1) L)² · 2 ε < 1`. -/
theorem isCompact_axialCompetitors [FiniteDimensional ℂ A] {ε : ℝ} (hε : 0 < ε)
    (hεL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ε) < 1)
    (V : LatticeLink (ι → ZMod N) ι → unitary A) :
    IsCompact (axialCompetitors A L N o ε V) := by
  set C₁ : Set (LatticeLink (ι → ZMod (L * N)) ι → unitary A) :=
    {U | ∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1}
  set C₂ : Set (LatticeLink (ι → ZMod (L * N)) ι → unitary A) :=
    {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε}
  have hC₁ : IsClosed C₁ := by
    simp only [C₁, Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq (continuous_pathHolonomy _ _) continuous_const
  have hC₂ : IsClosed C₂ := by
    simp only [C₂, Set.ofPred_forall]
    exact isClosed_iInter fun p ↦
      isClosed_le ((continuous_coe_plaquetteHolonomy p).sub continuous_const).norm
        continuous_const
  have hdom : C₂ ⊆ torusBlockAverageDomain L N := by
    refine fun U hU ↦ smallPlaquetteSet_subset_torusBlockAverageDomain (by positivity) hεL
      fun p ↦ ?_
    exact (hU p).trans_lt (by linarith)
  have hC₃ : IsClosed (C₂ ∩ torusBlockAverageMap L N ⁻¹' {V}) :=
    (continuousOn_torusBlockAverageMap.mono hdom).preimage_isClosed_of_isClosed hC₂
      isClosed_singleton
  have hK : axialCompetitors A L N o ε V = C₁ ∩ (C₂ ∩ torusBlockAverageMap L N ⁻¹' {V}) := by
    ext U
    simp [axialCompetitors, C₁, C₂]
  rw [hK]
  exact (hC₁.inter hC₃).isCompact

end Competitors

/-! ### The background field is the minimiser -/

section Global

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
  {τ : A →L[ℂ] ℂ}

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem coe_plaquetteHolonomy_unitaryField (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    (hZ : fieldStar Z = Z) (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    ((plaquetteHolonomy (Pi.single · 1) (unitaryField Z hZ) p : unitary A) : A) =
      ((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) := by
  rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
    coe_pathHolonomy_unitaryField]

theorem wilsonActionC_zero (τ : A →L[ℂ] ℂ) :
    wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 (0 : LatticeLink (ι → ZMod (L * N)) ι → A) =
        0 := by
  simp only [wilsonActionC_one, expField_zero, plaquetteHolonomy_eq_pathHolonomy, pathHolonomy_one,
    Units.val_one, inv_one]
  simp

/-- The real Wilson action of a Hermitian field is the plaquette action of its unitary field. -/
theorem plaquetteAction_unitaryField (hτstar : ∀ a, τ (star a) = conj (τ a))
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (hZ : fieldStar Z = Z) :
    plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ
      (unitaryField Z hZ) = (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 Z).re := by
  rw [wilsonActionC_eq_plaquetteAction _ τ hτstar Z hZ, Complex.ofReal_re]

open scoped ComplexOrder Real in
/-- **The background field is the minimiser** (T. Bałaban, CMP 102 (1985), Theorem 1: the
critical orbit is a minimum; one averaging step on the torus `(ℤ/LN)^ι`). For a chart `ψ` of the
constrained critical points, a faithful positive trace `τ` on a finite-dimensional C⋆-algebra,
an ordering `o` of all the directions and `0 < ε` with `((d + 1) L)² · 2 ε < 1`: for Hermitian
coarse data `b` near `0` the unitary background field `U b = exp (i Z b)` lies among the
competitors (block axial gauge, every plaquette within `ε` of `1`, block average (0.4)
`V = exp (i b)`, `axialCompetitors`) and is the unique minimiser there of the Wilson action
`∑_p Re τ (1 - U(∂p))`. The proof: the competitors are compact (`isCompact_axialCompetitors`);
a minimiser has small action, hence small plaquettes (`mul_norm_sq_le_plaquetteAction`), hence all
links near `1` (`norm_sub_one_le_of_torusAxial`); it is then the unitary field of a small
Hermitian axial field minimising the action locally on its constraint set, which is the background
field (`IsBackgroundFieldChart.eventually_eq_of_isLocalMin`). -/
theorem IsBackgroundFieldChart.eventually_isMinOn [FiniteDimensional ℂ A]
    {ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    {ε : ℝ} (hε : 0 < ε) (hεL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ε) < 1) :
    ∀ᶠ b in 𝓝 0, ∀ hb : fieldStar b = b,
      ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ b).1,
        unitaryField _ hZ ∈ axialCompetitors A L N o ε (unitaryField b hb) ∧
        ∀ U ∈ axialCompetitors A L N o ε (unitaryField b hb),
          plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ
              (unitaryField _ hZ) ≤
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ U ∧
          (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ U =
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ)
                Finset.univ (unitaryField _ hZ) → U = unitaryField _ hZ) := by
  have hτstar := map_star_of_forall_mul_star_nonneg τ hpos
  have hpos' : ∀ a : A, 0 ≤ (τ (a * star a)).re := fun a ↦ (Complex.nonneg_iff.1 (hpos a)).1
  obtain ⟨c, hc0, hc⟩ := exists_pos_mul_norm_sq_le_re_map_mul_star τ hpos hfaith
  set S := fun U : LatticeLink (ι → ZMod (L * N)) ι → unitary A ↦
    plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ U
    with hSdef
  set C := (π / 2 + 2) * (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  -- the neighbourhood of the flat field where the identifications hold
  set P : (LatticeLink (ι → ZMod (L * N)) ι → A) → Prop := fun Z ↦
    (∀ hZ : fieldStar Z = Z, ∀ c,
      coarseLogC L N Z c =
        (Unitary.argSelfAdjoint (torusBlockAverageMap L N (unitaryField Z hZ) c) : A) ∧
      ‖(torusBlockAverageMap L N (unitaryField Z hZ) c : A) - 1‖ < 2) ∧
    (∀ hZ : fieldStar Z = Z, ∀ b (hb : fieldStar b = b), coarseLogC L N Z = b →
      torusBlockAverageMap L N (unitaryField Z hZ) = unitaryField b hb) ∧
    (∀ hZ : Z ∈ axialFields A L N o, axialStar o ⟨Z, hZ⟩ = ⟨Z, hZ⟩ →
      (∀ᶠ W in 𝓝 Z, W ∈ axialFields A L N o → fieldStar W = W →
        coarseLogC L N W = coarseLogC L N Z →
          (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 Z).re ≤
              (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 W).re) →
      ψ (axialConstraint A L N o (coarseLogC L N) ⟨Z, hZ⟩) =
        (⟨Z, hZ⟩, multiplier A L N o τ ⟨Z, hZ⟩)) with hPdef
  have hP : ∀ᶠ Z in 𝓝 0, P Z := by
    have h3 := hψ.eventually_eq_of_isLocalMin hτstar
    have h3' : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        Z ∈ axialFields A L N o → ∀ hZ : Z ∈ axialFields A L N o,
          axialStar o ⟨Z, hZ⟩ = ⟨Z, hZ⟩ →
          (∀ᶠ W in 𝓝 Z, W ∈ axialFields A L N o → fieldStar W = W →
            coarseLogC L N W = coarseLogC L N Z →
              (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 Z).re ≤
                  (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 W).re) →
          ψ (axialConstraint A L N o (coarseLogC L N) ⟨Z, hZ⟩) =
            (⟨Z, hZ⟩, multiplier A L N o τ ⟨Z, hZ⟩) := by
      have h := (eventually_nhds_subtype_iff (axialFields A L N o : Set _) 0
        (fun Z ↦ ∀ hZ : Z ∈ axialFields A L N o, axialStar o ⟨Z, hZ⟩ = ⟨Z, hZ⟩ →
          (∀ᶠ W in 𝓝 Z, W ∈ axialFields A L N o → fieldStar W = W →
            coarseLogC L N W = coarseLogC L N Z →
              (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 Z).re ≤
                  (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 W).re) →
          ψ (axialConstraint A L N o (coarseLogC L N) ⟨Z, hZ⟩) =
            (⟨Z, hZ⟩, multiplier A L N o τ ⟨Z, hZ⟩))).1
        (h3.mono fun Z hZ
          (_ : (Z : LatticeLink (ι → ZMod (L * N)) ι → A) ∈ axialFields A L N o) ↦ hZ)
      simpa using eventually_nhdsWithin_iff.1 h
    filter_upwards [eventually_coarseLogC_eq_arg (A := A) (L := L) (N := N),
      eventually_torusBlockAverageMap_unitaryField (A := A) (L := L) (N := N), h3'] with
      Z h₁ h₂ h₃
    exact ⟨fun hZ c ↦ h₁ hZ c, h₂, fun hZ ↦ h₃ hZ hZ⟩
  obtain ⟨η, hη0, hηP⟩ := Metric.eventually_nhds_iff.1 hP
  set lam := min 1 (η / π) with hlam
  have hlam0 : 0 < lam := lt_min one_pos (div_pos hη0 Real.pi_pos)
  set s := min (ε / 2) (lam / (2 * (C + 1))) with hs
  have hs0 : 0 < s := lt_min (half_pos hε) (div_pos hlam0 (by positivity))
  have hsε : s < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hCs : C * s < lam / 2 := by
    have h₁ : s ≤ lam / (2 * (C + 1)) := min_le_right _ _
    calc C * s ≤ C * (lam / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h₁ hC0
      _ < lam / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith
  -- the conditions on the coarse data
  have hb₃ : ∀ᶠ b in 𝓝 0, ‖((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)‖ < η := by
    have h := hψ.tendsto_fst.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds hη0)
  have hb₄ : ∀ᶠ b : LatticeLink (ι → ZMod N) ι → A in 𝓝 0, ‖b‖ < min (lam / 2) π := by
    have h : Tendsto (fun b : LatticeLink (ι → ZMod N) ι → A ↦ ‖b‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : LatticeLink (ι → ZMod N) ι → A))
    exact h.eventually (gt_mem_nhds (lt_min (half_pos hlam0) Real.pi_pos))
  have hb₅ : ∀ᶠ b in 𝓝 0,
      (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
          ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)).re <
        c * s ^ 2 / 2 := by
    have hW := (Complex.continuous_re.continuousAt.comp
      (analyticAt_wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
        (0 : LatticeLink (ι → ZMod (L * N)) ι → A)).continuousAt).tendsto
    have hZ : Tendsto (fun b ↦ ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0)
        (𝓝 0) := by
      simpa [Function.comp_def] using
        ((axialFields A L N o).subtypeL.continuous.tendsto 0).comp hψ.tendsto_fst
    have h := hW.comp hZ
    simp only [Function.comp_def, wilsonActionC_zero, Complex.zero_re] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hψ.eventually_axialStar hτstar analyticAt_coarseLogC_zero
    eventually_coarseLogC_star, hψ.2.2.1, hb₃, hb₄, hb₅] with
    b hb₁ hb₂ hb₃ hb₄ hb₅ hb
  obtain ⟨hZb, -⟩ := hb₁ hb
  have hZbs : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ b).1 :=
    congrArg Subtype.val hZb
  refine ⟨hZbs, ?_⟩
  set Zb := ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) with hZbdef
  set K := axialCompetitors A L N o ε (unitaryField b hb) with hK
  have hSU (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (hZ : fieldStar Z = Z) :
      S (unitaryField Z hZ) = (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 Z).re :=
    plaquetteAction_unitaryField hτstar Z hZ
  have hplaq (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (hU : S U < c * s ^ 2 / 2)
      (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ < s := by
    have h := (mul_norm_sq_le_plaquetteAction τ hτstar hpos' hc U p).trans_lt hU
    have h' : ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ^ 2 < s ^ 2 := by
      nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hs0.le two_ne_zero).1 h'
  have hUbK : unitaryField Zb hZbs ∈ K := by
    refine ⟨pathHolonomy_unitaryField_torusAxial ho ho' (ψ b).1.2 hZbs,
      fun p ↦ (hplaq _ (by rw [hSU]; exact hb₅) p).le.trans hsε.le, ?_⟩
    exact (hηP (by simpa using hb₃)).2.1 hZbs b hb hb₂.1
  -- every minimiser is the background field
  have hkey : ∀ U ∈ K, IsMinOn S K U → U = unitaryField Zb hZbs := by
    intro U hU hmin
    obtain ⟨hUax, hUp, hUM⟩ := hU
    have hSUs : S U < c * s ^ 2 / 2 :=
      (isMinOn_iff.1 hmin _ hUbK).trans_lt (by rw [hSU]; exact hb₅)
    have hUp' := hplaq U hSUs
    have hM (c' : LatticeLink (ι → ZMod N) ι) :
        ‖((torusBlockAverageMap L N U c' : unitary A) : A) - 1‖ ≤ ‖b‖ := by
      rw [hUM]
      exact (Unitary.norm_expUnitary_sub_one_le _).trans (norm_le_pi_norm b c')
    have hlink (l : LatticeLink (ι → ZMod (L * N)) ι) : ‖((U l : unitary A) : A) - 1‖ < lam := by
      have h := norm_sub_one_le_of_torusAxial ho ho' hUax (fun p ↦ (hUp' p).le) hs0.le hM l
      have hb' : ‖b‖ < lam / 2 := hb₄.trans_le (min_le_left _ _)
      calc ‖((U l : unitary A) : A) - 1‖
          ≤ ‖b‖ + (π / 2 + 2) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * s) := h
        _ = ‖b‖ + C * s := by rw [hC]; ring
        _ < lam := by linarith
    set Z : LatticeLink (ι → ZMod (L * N)) ι → A := fun l ↦ (Unitary.argSelfAdjoint (U l) : A)
      with hZdef
    have hZs : fieldStar Z = Z := funext fun l ↦ (Unitary.argSelfAdjoint (U l)).2
    have hUZ : unitaryField Z hZs = U :=
      unitaryField_argSelfAdjoint fun l ↦ (hlink l).trans_le ((min_le_left _ _).trans one_le_two)
    have hZn : ‖Z‖ < η := by
      rw [pi_norm_lt_iff hη0]
      intro l
      calc ‖Z l‖ = ‖Unitary.argSelfAdjoint (U l)‖ := rfl
        _ ≤ π / 2 * ‖((U l : unitary A) : A) - 1‖ :=
            Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _
        _ ≤ π / 2 * lam := by gcongr; exact (hlink l).le
        _ ≤ π / 2 * (η / π) := by gcongr; exact min_le_right _ _
        _ < η := by
            rw [mul_div_assoc', div_lt_iff₀ Real.pi_pos]
            nlinarith [Real.pi_pos]
    have hZax : Z ∈ axialFields A L N o := fun l hl ↦ by
      obtain ⟨x, hx⟩ := hl
      have h1 : U l = 1 := eq_one_of_torusAxialLink ho ho' hUax hx
      simp only [hZdef, h1, argSelfAdjoint_one, ZeroMemClass.coe_zero]
    have hPZ : P Z := hηP (by simpa using hZn)
    have hcoarse : coarseLogC L N Z = b := by
      funext c'
      obtain ⟨h1, -⟩ := hPZ.1 hZs c'
      rw [h1, hUZ, hUM]
      have hbn : ‖(⟨b c', congrFun hb c'⟩ : selfAdjoint A)‖ < π :=
        (norm_le_pi_norm b c').trans_lt (hb₄.trans_le (min_le_right _ _))
      exact congrArg Subtype.val (argSelfAdjoint_expUnitary hbn)
    have hloc : ∀ᶠ W in 𝓝 Z, W ∈ axialFields A L N o → fieldStar W = W →
        coarseLogC L N W = coarseLogC L N Z →
          (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 Z).re ≤
              (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 W).re := by
      have hball : ∀ᶠ W in 𝓝 Z, P W := by
        have h := Metric.isOpen_ball.mem_nhds (show Z ∈ Metric.ball 0 η by simpa using hZn)
        filter_upwards [h] with W hW
        exact hηP (by simpa using hW)
      have hpl : ∀ᶠ W in 𝓝 Z, ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (expField W) p : Aˣ) : A) - 1‖ < ε := by
        refine Filter.eventually_all.2 fun p ↦ ?_
        have hcont : ContinuousAt (fun W : LatticeLink (ι → ZMod (L * N)) ι → A ↦
            ‖((plaquetteHolonomy (Pi.single · 1) (expField W) p : Aˣ) : A) - 1‖) Z := by
          simp only [plaquetteHolonomy_eq_pathHolonomy]
          exact ((analyticAt_pathHolonomy_expField _ _ _ Z).continuousAt.sub
            continuousAt_const).norm
        have hval : ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ < ε := by
          rw [← coe_plaquetteHolonomy_unitaryField Z hZs, hUZ]
          exact (hUp' p).trans hsε
        exact hcont.eventually (gt_mem_nhds hval)
      filter_upwards [hball, hpl] with W hW hWp hWax hWs hWc
      have hUW : unitaryField W hWs ∈ K := by
        refine ⟨pathHolonomy_unitaryField_torusAxial ho ho' hWax hWs, fun p ↦ ?_,
          hW.2.1 hWs b hb (hWc.trans hcoarse)⟩
        rw [coe_plaquetteHolonomy_unitaryField]
        exact (hWp p).le
      have h := isMinOn_iff.1 hmin _ hUW
      rw [← hUZ, hSU, hSU] at h
      exact h
    have hfst := hPZ.2.2 hZax (Subtype.ext hZs) hloc
    have hb' : axialConstraint A L N o (coarseLogC L N) ⟨Z, hZax⟩ = b := hcoarse
    rw [hb'] at hfst
    have hZZ : Zb = Z := by rw [hZbdef, hfst]
    rw [← hUZ]
    funext l
    apply Subtype.ext
    simp only [coe_unitaryField, hZZ]
  obtain ⟨U₀, hU₀K, hU₀⟩ := (isCompact_axialCompetitors hε hεL _).exists_isMinOn
    ⟨_, hUbK⟩ (continuous_plaquetteAction _).continuousOn
  have hU₀b := hkey U₀ hU₀K hU₀
  refine ⟨hUbK, fun U hU ↦ ⟨?_, fun hSeq ↦ hkey U hU ?_⟩⟩
  · rw [← hU₀b]
    exact isMinOn_iff.1 hU₀ U hU
  · refine isMinOn_iff.2 fun V hV ↦ ?_
    have h := isMinOn_iff.1 hU₀ V hV
    rw [hU₀b] at h
    calc S U = S (unitaryField Zb hZbs) := hSeq
      _ ≤ S V := h

/-- **The plaquette action is gauge invariant**, for a trace. -/
theorem plaquetteAction_gaugeTransform (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (u : (ι → ZMod (L * N)) → unitary A) (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) :
    plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ U := by
  simp only [plaquetteAction, plaquetteHolonomy_gaugeTransform]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, Submonoid.coe_mul]
  congr 1
  rw [map_sub, map_sub, mul_assoc, hτ, mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
    OneMemClass.coe_one, mul_one]

open scoped ComplexOrder in
/-- **The background field is the minimiser up to gauge** (CMP 102, Theorem 1: the unique
regular critical orbit is a minimum). For Hermitian coarse data `b` near `0`, among all unitary
fields with every plaquette within `ε` of `1` and block average (0.4) `V = exp (i b)`, the
background field `U b` minimises the Wilson action, and every minimiser is a gauge transform of
`U b` by a transformation equal to `1` at the block centres. Every field is brought to the block
axial gauge by such a transformation (`exists_torusBlockAxialGauge`), which preserves the
plaquettes, the block average and the action. -/
theorem IsBackgroundFieldChart.eventually_isMinOn_gaugeTransform [FiniteDimensional ℂ A]
    {ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    {ε : ℝ} (hε : 0 < ε) (hεL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ε) < 1) :
    ∀ᶠ b in 𝓝 0, ∀ hb : fieldStar b = b,
      ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ b).1,
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → unitary A,
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε) →
          torusBlockAverageMap L N U = unitaryField b hb →
          plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ
              (unitaryField _ hZ) ≤
            plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ U ∧
          (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ U =
              plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ)
                Finset.univ (unitaryField _ hZ) →
            ∃ u : (ι → ZMod (L * N)) → unitary A, (∀ z, u (torusBlockCenter L N z) = 1) ∧
              U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (unitaryField _ hZ)) := by
  filter_upwards [hψ.eventually_isMinOn ho ho' hpos hfaith hε hεL] with b hb' hb
  obtain ⟨hZ, -, hmin⟩ := hb' hb
  refine ⟨hZ, fun U hUp hUM ↦ ?_⟩
  obtain ⟨u, hu₁, hu⟩ := exists_torusBlockAxialGauge ho ho' U
  set U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hU'
  have hM : torusBlockAverageMap L N U' = unitaryField b hb := by
    rw [hU', torusBlockAverageMap_gaugeTransform, hUM]
    funext c
    simp [gaugeTransform_apply, hu₁]
  have hK : U' ∈ axialCompetitors A L N o ε (unitaryField b hb) :=
    ⟨hu, fun p ↦ by rw [norm_plaquetteHolonomy_gaugeTransform_sub_one]; exact hUp p, hM⟩
  have hS := plaquetteAction_gaugeTransform hτ u U
  obtain ⟨h₁, h₂⟩ := hmin U' hK
  refine ⟨hS ▸ h₁, fun hSeq ↦ ⟨u⁻¹, fun z ↦ by simp [hu₁], ?_⟩⟩
  rw [← h₂ (hS.trans hSeq), hU', gaugeTransform_inv_gaugeTransform]

end Global

end LatticeGauge
