/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Map
public import GibbsMeasure.Model.LatticeGauge.VacuumPolarization

/-!
# Translation covariance of the background field

The coarse translations `z ↦ z + s` of the torus `(ℤ/N)^ι` act on the fine torus `(ℤ/LN)^ι` as
the translations by `L s` (`fineShift`), which map blocks to blocks
(`torusBlockCenter_add_fineShift`) and keep the offsets in the blocks
(`torusBlockOffset_add_fineShift`).

**Fields.** `fieldShift t U (l) = U(l + t)` translates a field on the links. The transports are
covariant, `U ∘ (· + t)` along `w` from `x` being `U` along `w` from `x + t`
(`pathHolonomy_fieldShift`). Hence the analytic double-contour average
(`blockAverageC_fieldShift`) and the constraint (`coarseLogC_fieldShift`:
`-i log M(exp (i Z(· + L s))) = (-i log M(exp (i Z)))(· + s)`) are covariant, and the holomorphic
Wilson action is invariant (`wilsonActionC_fieldShift`). The axial trees of the blocks are
invariant (`torusAxialLink_add_fineShift`), so the translations act on the axial fields
(`axialShift`).

**Theorem** (`IsBackgroundFieldChart.eventually_axialShift`). A chart `ψ = (Z, λ)` of the
background field is covariant near `0`:
`ψ (b(· + s)) = (Z(b)(· + L s), λ(b) ∘ (· - s))`. The proof is by uniqueness of the constrained
critical points, as for constant gauge transformations
(`eventually_axialConj_backgroundField`).

**The polarisation tensor** (CMP 109 (1.21), second line, for translations;
`IsBackgroundFieldChart.polarization_shift`). For a functional `E` of the fine field invariant
near `0` under the translations by `L s`, the polarisation tensor of `b ↦ E (Z b)` depends only on
the differences of the coarse links: `Π(c - s, a; c′ - s, b) = Π(c, a; c′, b)`. With the colour
factor of `GibbsMeasure.Model.LatticeGauge.VacuumPolarization`, for `G ⊆ U(n)`:
`Π(x, μ, a; x′, ν, b) = π_{μν}(x - x′) tr (a b)` on traceless `b`
(`IsBackgroundFieldChart.exists_polarization_eq_mul_trace_sub`).

The rotations and reflections of (1.21) are `BackgroundField/Hypercubic.lean`: the axial gauge of
the chart depends on the ordering `o` of the directions, so the chart is covariant only up to
gauge, through the unique critical orbit (the blocks are centred, so the averaging is covariant
for odd `L` or permutations of the axes). The `ℤ^d` limit and the second moment (1.22) that
define `β` need the localised representation (1.7) of the effective action, an inductive
assumption of CMP 109 (Theorem 3).
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {X ι A : Type*}

/-! ### Translating fields on the links -/

section Shift

variable [AddCommGroup X]

/-- The translate `U (l + t)` of a field on the links. -/
def fieldShift {G : Type*} (t : X) (U : LatticeLink X ι → G) : LatticeLink X ι → G :=
  fun l ↦ U ⟨l.site + t, l.dir⟩

@[simp]
theorem fieldShift_apply {G : Type*} (t : X) (U : LatticeLink X ι → G) (l : LatticeLink X ι) :
    fieldShift t U l = U ⟨l.site + t, l.dir⟩ :=
  rfl

theorem fieldShift_fieldShift {G : Type*} (t t' : X) (U : LatticeLink X ι → G) :
    fieldShift t (fieldShift t' U) = fieldShift (t + t') U := by
  funext l
  simp [add_assoc]

theorem fieldShift_zero {G : Type*} (U : LatticeLink X ι → G) : fieldShift (0 : X) U = U := by
  funext l
  simp

/-- The translation `l ↦ l + t` of the links. -/
def linkTranslate (t : X) : LatticeLink X ι ≃ LatticeLink X ι where
  toFun l := ⟨l.site + t, l.dir⟩
  invFun l := ⟨l.site - t, l.dir⟩
  left_inv l := by simp
  right_inv l := by simp

theorem fieldShift_eq_comp {G : Type*} (t : X) (U : LatticeLink X ι → G) :
    fieldShift t U = U ∘ linkTranslate t :=
  rfl

variable (e : ι → X)

/-- **Transports are translation covariant.** -/
theorem pathHolonomy_fieldShift {G : Type*} [Group G] (t : X) (U : LatticeLink X ι → G)
    (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (fieldShift t U) x w = pathHolonomy e U (x + t) w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathHolonomy, pathHolonomy, ih]
    obtain ⟨μ, _ | _⟩ := s
    · have h₁ : x - e μ + t = x + t - e μ := by abel
      have h₂ : stepTarget e x (μ, false) + t = stepTarget e (x + t) (μ, false) := by
        simp only [stepTarget, Bool.false_eq_true, ite_false]; abel
      simp only [stepTransport, Bool.false_eq_true, ite_false, fieldShift_apply, h₁, h₂]
    · have h₂ : stepTarget e x (μ, true) + t = stepTarget e (x + t) (μ, true) := by
        simp only [stepTarget, ite_true]; abel
      simp only [stepTransport, ite_true, fieldShift_apply, h₂]

variable [CStarAlgebra A]

theorem expField_fieldShift (t : X) (Z : LatticeLink X ι → A) :
    expField (fieldShift t Z) = fieldShift t (expField Z) :=
  rfl

variable [Fintype ι] [DecidableEq ι]

theorem averageLogC_fieldShift (L : ℕ) (t : X) (Z : LatticeLink X ι → A) (y : X) (μ : ι) :
    averageLogC e L (fieldShift t Z) y μ = averageLogC e L Z (y + t) μ := by
  simp only [averageLogC, expField_fieldShift, pathHolonomy_fieldShift]

theorem blockAverageC_fieldShift (L : ℕ) (t : X) (Z : LatticeLink X ι → A) (y : X) (μ : ι) :
    blockAverageC e L (fieldShift t Z) y μ = blockAverageC e L Z (y + t) μ := by
  simp only [blockAverageC, averageLogC_fieldShift, expField_fieldShift, pathHolonomy_fieldShift]

end Shift

section Wilson

variable [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)

/-- The translation of the plaquettes. -/
def plaquetteTranslate (t : X) : LatticePlaquette X ι ≃ LatticePlaquette X ι where
  toFun p := ⟨p.site + t, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  invFun p := ⟨p.site - t, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

omit [Fintype X] [Fintype ι] in
theorem plaquetteHolonomy_fieldShift {G : Type*} [Group G] (t : X) (U : LatticeLink X ι → G)
    (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (fieldShift t U) p = plaquetteHolonomy e U (plaquetteTranslate t p) := by
  have h₁ : p.site + e p.dir1 + t = p.site + t + e p.dir1 := by abel
  have h₂ : p.site + e p.dir2 + t = p.site + t + e p.dir2 := by abel
  simp [plaquetteHolonomy, squareHolonomy, plaquetteTranslate, h₁, h₂]

/-- **The holomorphic Wilson action is translation invariant.** -/
theorem wilsonActionC_fieldShift (τ : A →L[ℂ] ℂ) (t : X) (Z : LatticeLink X ι → A) :
    wilsonActionC e τ (1 : LatticeLink X ι → unitary A) (fieldShift t Z) =
        wilsonActionC e τ (1 : LatticeLink X ι → unitary A) Z := by
  simp only [wilsonActionC_one, expField_fieldShift, plaquetteHolonomy_fieldShift]
  exact Fintype.sum_equiv (plaquetteTranslate t) _ _ fun p ↦ rfl

end Wilson

/-! ### Coarse translations on the torus -/

section Torus

variable {L N : ℕ}

variable (L N) in
/-- **The fine translation of a coarse translation**: `L s` on `(ℤ/LN)^ι`. -/
def fineShift (s : ι → ZMod N) : ι → ZMod (L * N) :=
  fun μ ↦ ((L * (s μ).val : ℕ) : ZMod (L * N))

theorem natCast_mul_mod (a : ℕ) :
    ((L * (a % N) : ℕ) : ZMod (L * N)) = ((L * a : ℕ) : ZMod (L * N)) := by
  conv_rhs => rw [← Nat.mod_add_div a N]
  rw [mul_add, Nat.cast_add, ← mul_assoc, Nat.cast_mul (L * N), ZMod.natCast_self, zero_mul,
    add_zero]

theorem fineShift_zero : fineShift L N (0 : ι → ZMod N) = 0 := by
  funext μ
  simp [fineShift]

variable [NeZero N]

theorem fineShift_add (s s' : ι → ZMod N) :
    fineShift L N (s + s') = fineShift L N s + fineShift L N s' := by
  funext μ
  simp only [fineShift, Pi.add_apply, ZMod.val_add]
  rw [natCast_mul_mod, ← Nat.cast_add, mul_add]

theorem fineShift_neg_add (s : ι → ZMod N) : fineShift L N (-s) + fineShift L N s = 0 := by
  rw [← fineShift_add, neg_add_cancel, fineShift_zero]

theorem fineShift_add_neg (s : ι → ZMod N) : fineShift L N s + fineShift L N (-s) = 0 := by
  rw [← fineShift_add, add_neg_cancel, fineShift_zero]

/-- **Coarse translations move the block centres by `L s`.** -/
theorem torusBlockCenter_add_fineShift (z s : ι → ZMod N) :
    torusBlockCenter L N (z + s) = torusBlockCenter L N z + fineShift L N s := by
  funext μ
  simp only [torusBlockCenter, fineShift, Pi.add_apply, ZMod.val_add]
  rw [Nat.cast_add, natCast_mul_mod, ← Nat.cast_add, ← Nat.cast_add]
  congr 1
  ring

variable [NeZero L]

/-- **Coarse translations keep the offsets in the blocks.** -/
theorem torusBlockOffset_add_fineShift (x : ι → ZMod (L * N)) (s : ι → ZMod N) :
    torusBlockOffset L N (x + fineShift L N s) = torusBlockOffset L N x := by
  funext μ
  simp only [torusBlockOffset, fineShift, Pi.add_apply]
  congr 2
  have hLN : 0 < L * N := Nat.mul_pos (NeZero.pos L) (NeZero.pos N)
  have : NeZero (L * N) := ⟨hLN.ne'⟩
  have hlt : L * (s μ).val < L * N := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (NeZero.pos L)
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
    Nat.mod_mod_of_dvd _ (dvd_mul_right L N), Nat.add_mul_mod_self_left]

theorem torusBlockIndex_add_fineShift (x : ι → ZMod (L * N)) (s : ι → ZMod N) :
    torusBlockIndex L N (x + fineShift L N s) = torusBlockIndex L N x + s := by
  funext μ
  simp only [torusBlockIndex, fineShift, Pi.add_apply]
  have hLN : 0 < L * N := Nat.mul_pos (NeZero.pos L) (NeZero.pos N)
  have : NeZero (L * N) := ⟨hLN.ne'⟩
  have hlt : L * (s μ).val < L * N := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (NeZero.pos L)
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (NeZero.pos L), ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]

variable [Fintype ι] [DecidableEq ι] (o : List ι)

omit [Fintype ι] [DecidableEq ι] in
theorem torusAxialLastStep_add_fineShift (x : ι → ZMod (L * N)) (s : ι → ZMod N) :
    torusAxialLastStep (L := L) (N := N) o (x + fineShift L N s) = torusAxialLastStep o x := by
  simp only [torusAxialLastStep, torusBlockOffset_add_fineShift]

omit [Fintype ι] in
/-- **The axial trees are invariant under the coarse translations.** -/
theorem torusAxialLink_add_fineShift (x : ι → ZMod (L * N)) (s : ι → ZMod N) :
    torusAxialLink (L := L) (N := N) o (x + fineShift L N s) =
      (torusAxialLink o x).map fun l ↦ ⟨l.site + fineShift L N s, l.dir⟩ := by
  simp only [torusAxialLink, torusAxialLastStep_add_fineShift, Option.map_map]
  congr 1
  funext st
  simp only [Function.comp_apply]
  split_ifs
  · congr 1
    exact (sub_add_eq_add_sub _ _ _).symm
  · rfl

omit [Fintype ι] in
theorem mem_axialLinks_shift {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : l ∈ axialLinks L N o)
    (s : ι → ZMod N) : (⟨l.site + fineShift L N s, l.dir⟩ : LatticeLink _ ι) ∈
      axialLinks L N o := by
  obtain ⟨x, hx⟩ := hl
  exact ⟨x + fineShift L N s, by rw [torusAxialLink_add_fineShift, hx]; rfl⟩

variable {A : Type*} [CStarAlgebra A]

omit [Fintype ι] in
theorem fieldShift_mem_axialFields {Z : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hZ : Z ∈ axialFields A L N o) (s : ι → ZMod N) :
    fieldShift (fineShift L N s) Z ∈ axialFields A L N o :=
  fun _ hl ↦ hZ _ (mem_axialLinks_shift o hl s)

omit [NeZero L] in
/-- **The constraint is translation covariant**:
`-i log M(exp (i Z(· + L s))) = (-i log M(exp (i Z)))(· + s)`. -/
theorem coarseLogC_fieldShift (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (s : ι → ZMod N) :
    coarseLogC L N (fieldShift (fineShift L N s) Z) = fieldShift s (coarseLogC L N Z) := by
  funext c
  simp only [coarseLogC, fieldShift_apply, blockAverageC_fieldShift,
    torusBlockCenter_add_fineShift]

end Torus

/-! ### Covariance of the background field -/

section Chart

variable {A : Type*} [CStarAlgebra A]

/-- The translation of fields as a complex continuous linear map. -/
def fieldShiftCLM {Y : Type*} [AddCommGroup Y] (t : Y) :
    (LatticeLink Y ι → A) →L[ℂ] (LatticeLink Y ι → A) where
  toFun := fieldShift t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ ↦ continuous_apply _

@[simp]
theorem fieldShiftCLM_apply {Y : Type*} [AddCommGroup Y] (t : Y) (Z : LatticeLink Y ι → A) :
    fieldShiftCLM t Z = fieldShift t Z :=
  rfl

variable [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (o) in
/-- **The coarse translations on the axial fields** (they preserve the axial gauge). -/
noncomputable def axialShift (s : ι → ZMod N) : axialFields A L N o →L[ℂ] axialFields A L N o :=
  (fieldShiftCLM (fineShift L N s) ∘L (axialFields A L N o).subtypeL).codRestrict
    (axialFields A L N o) fun Z ↦ fieldShift_mem_axialFields o Z.2 s

@[simp]
theorem coe_axialShift (s : ι → ZMod N) (Z : axialFields A L N o) :
    ((axialShift o s Z : axialFields A L N o) : LatticeLink (ι → ZMod (L * N)) ι → A) =
      fieldShift (fineShift L N s) (Z : LatticeLink (ι → ZMod (L * N)) ι → A) :=
  rfl

theorem axialShift_neg_axialShift (s : ι → ZMod N) (Z : axialFields A L N o) :
    axialShift o (-s) (axialShift o s Z) = Z := by
  refine Subtype.ext ?_
  rw [coe_axialShift, coe_axialShift, fieldShift_fieldShift, fineShift_neg_add, fieldShift_zero]

theorem axialShift_axialShift_neg (s : ι → ZMod N) (Z : axialFields A L N o) :
    axialShift o s (axialShift o (-s) Z) = Z := by
  refine Subtype.ext ?_
  rw [coe_axialShift, coe_axialShift, fieldShift_fieldShift, fineShift_add_neg, fieldShift_zero]

variable [Fintype ι]

theorem axialConstraint_axialShift (s : ι → ZMod N) (Z : axialFields A L N o) :
    axialConstraint A L N o (coarseLogC L N) (axialShift o s Z) =
      fieldShift s (axialConstraint A L N o (coarseLogC L N) Z) := by
  rw [axialConstraint, axialConstraint, coe_axialShift, coarseLogC_fieldShift]

theorem axialWilson_axialShift (τ : A →L[ℂ] ℂ) (s : ι → ZMod N) (Z : axialFields A L N o) :
    axialWilson A L N o τ (axialShift o s Z) = axialWilson A L N o τ Z := by
  rw [axialWilson, axialWilson, coe_axialShift, wilsonActionC_fieldShift]

variable {τ : A →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → A) →
    axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}

/-- **Translation covariance of the background field**: a chart is covariant under the coarse
translations near `0`, `ψ (b(· + s)) = (Z(b)(· + L s), λ(b) ∘ (· - s))`. -/
theorem IsBackgroundFieldChart.eventually_axialShift (hψ : IsBackgroundFieldChart A L N o τ ψ)
    (s : ι → ZMod N) :
    ∀ᶠ b in 𝓝 0, ψ (fieldShiftCLM s b) =
      (axialShift o s (ψ b).1, (ψ b).2 ∘L fieldShiftCLM (-s)) := by
  obtain ⟨h0, hc, heq, huniq⟩ := hψ
  set S : (LatticeLink (ι → ZMod N) ι → A) → (LatticeLink (ι → ZMod N) ι → A) ×
      (axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)) :=
    fun b ↦ (fieldShiftCLM s b, (axialShift o s (ψ b).1, (ψ b).2 ∘L fieldShiftCLM (-s)))
  have h₁ : Tendsto (fun b ↦ (ψ b).1) (𝓝 0) (𝓝 0) := by
    have := (continuous_fst.continuousAt (x := ψ 0)).comp hc.continuousAt
    simpa [ContinuousAt, Function.comp_def, h0] using this
  have h₂ : Tendsto (fun b ↦ (ψ b).2) (𝓝 0) (𝓝 0) := by
    have := (continuous_snd.continuousAt (x := ψ 0)).comp hc.continuousAt
    simpa [ContinuousAt, Function.comp_def, h0] using this
  have hSt : Tendsto S (𝓝 0) (𝓝 (0, (0, 0))) := by
    have h₀ := (fieldShiftCLM (A := A) (ι := ι) s).continuous.tendsto 0
    have h₃ := ((axialShift (A := A) o s).continuous.tendsto 0).comp h₁
    have h₄ : Tendsto (fun b ↦ (ψ b).2 ∘L fieldShiftCLM (A := A) (ι := ι) (-s))
        (𝓝 0) (𝓝 0) := by
      have hc' : Continuous fun m : StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A) ↦
          m ∘L fieldShiftCLM (-s) :=
        continuous_id.clm_comp continuous_const
      simpa [Function.comp_def] using (hc'.tendsto 0).comp h₂
    simp only [map_zero] at h₀ h₃
    exact h₀.prodMk_nhds (h₃.prodMk_nhds h₄)
  have hga : ∀ᶠ Z in 𝓝 (0 : axialFields A L N o),
      AnalyticAt ℂ (axialConstraint A L N o (coarseLogC L N)) Z :=
    (analyticAt_axialConstraint_zero o analyticAt_coarseLogC_zero).eventually_analyticAt
  have hga' : ∀ᶠ Z in 𝓝 (0 : axialFields A L N o),
      AnalyticAt ℂ (axialConstraint A L N o (coarseLogC L N)) (axialShift o s Z) := by
    have h := (axialShift (A := A) (L := L) (N := N) o s).continuous.tendsto 0
    rw [map_zero] at h
    exact h.eventually hga
  filter_upwards [hSt.eventually huniq, heq, h₁.eventually (hga.and hga')] with b hu hb hgb
  obtain ⟨hgA, hgA'⟩ := hgb
  refine hu.1 ⟨?_, ?_⟩
  · change axialConstraint A L N o (coarseLogC L N) (axialShift o s (ψ b).1) = fieldShiftCLM s b
    rw [axialConstraint_axialShift, hb.1]
    rfl
  · change fderiv ℂ (axialWilson A L N o τ) (axialShift o s (ψ b).1) =
      ((ψ b).2 ∘L fieldShiftCLM (-s)) ∘L
        fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) (axialShift o s (ψ b).1)
    ext1 Y'
    obtain ⟨Y, rfl⟩ : ∃ Y, axialShift o s Y = Y' :=
      ⟨axialShift o (-s) Y', axialShift_axialShift_neg s Y'⟩
    have hf := fderiv_apply_map_of_eventually_eq (axialShift o s) (ContinuousLinearMap.id ℂ ℂ)
      (analyticAt_axialWilson (L := L) (N := N) o τ (ψ b).1).differentiableAt
      (analyticAt_axialWilson (L := L) (N := N) o τ _).differentiableAt
      (Eventually.of_forall fun W ↦ by
        rw [ContinuousLinearMap.id_apply]
        exact axialWilson_axialShift τ s W) Y
    have hgd : fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) (axialShift o s (ψ b).1)
        (axialShift o s Y) =
        fieldShiftCLM s (fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) (ψ b).1 Y) :=
      fderiv_apply_map_of_eventually_eq (axialShift o s) (fieldShiftCLM s) hgA.differentiableAt
        hgA'.differentiableAt (Eventually.of_forall fun W ↦ by
          rw [fieldShiftCLM_apply]
          exact axialConstraint_axialShift s W) Y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hf, hgd]
    simp only [fieldShiftCLM_apply, fieldShift_fieldShift, neg_add_cancel, fieldShift_zero,
      ContinuousLinearMap.id_apply]
    rw [hb.2]
    rfl

/-- **The polarisation tensor through the background field is translation invariant** (CMP 109
(1.21), second line, for translations): if the functional `E` of the fine field is invariant near
`0` under the translation by `L s`, then the polarisation tensor of `b ↦ E (Z b)` satisfies
`Π(c - s, a; c′ - s, b) = Π(c, a; c′, b)`. -/
theorem IsBackgroundFieldChart.polarization_shift (hψ : IsBackgroundFieldChart A L N o τ ψ)
    {E : (LatticeLink (ι → ZMod (L * N)) ι → A) → ℂ} (hE : AnalyticAt ℂ E 0) (s : ι → ZMod N)
    (hEs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      E (fieldShift (fineShift L N s) Z) = E Z)
    (c c' : LatticeLink (ι → ZMod N) ι) (a b : A) :
    polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A))
        ⟨c.site - s, c.dir⟩ a ⟨c'.site - s, c'.dir⟩ b =
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) c a c' b := by
  refine polarization_comp_equiv (hψ.analyticAt_comp hE) (linkTranslate s) ?_ c c' a b
  have hZ : Tendsto (fun b ↦ ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0) (𝓝 0) := by
    have := (continuous_subtype_val.tendsto _).comp hψ.tendsto_fst
    simpa [Function.comp_def] using this
  filter_upwards [hψ.eventually_axialShift s, hZ.eventually hEs] with b h₁ h₂
  change E ((ψ (fieldShiftCLM s b)).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = _
  rw [h₁, coe_axialShift]
  exact h₂

end Chart

/-! ### The vacuum polarisation tensor: colour and translations together -/

section ChartColour

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι} {τ : Matrix n n ℂ →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
    axialFields (Matrix n n ℂ) L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}

/-- **The vacuum polarisation tensor** (CMP 109 (1.21), colour and translations): for `G ⊆ U(n)`,
a trace `τ`, and a functional `E` of the fine field invariant near `0` under the conjugation by
every unitary and under the translations by `L s`, the polarisation tensor of `b ↦ E (Z b)` is
`Π(x, μ, a; x′, ν, b) = π_{μν}(x - x′) tr (a b)` on traceless `b`. -/
theorem IsBackgroundFieldChart.exists_polarization_eq_mul_trace_sub
    (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o τ ψ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ} (hE : AnalyticAt ℂ E 0)
    (hEg : ∀ u : unitary (Matrix n n ℂ), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ), E (fieldConj (Unitary.toUnits u) Z) = E Z)
    (hEs : ∀ s : ι → ZMod N, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      E (fieldShift (fineShift L N s) Z) = E Z) :
    ∃ π : (ι → ZMod N) → ι → ι → ℂ, ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ),
      b.trace = 0 →
        polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
          ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace := by
  have h (y : ι → ZMod N) (μ ν : ι) := hψ.exists_polarization_eq_mul_trace hτ hE hEg ⟨y, μ⟩ ⟨0, ν⟩
  choose π hπ using h
  refine ⟨π, fun x x' μ ν a b hb ↦ ?_⟩
  have hs := hψ.polarization_shift hE x' (hEs x') ⟨x, μ⟩ ⟨x', ν⟩ a b
  rw [← hs, ← hπ (x - x') μ ν a b hb]
  simp only [sub_self]

end ChartColour

end LatticeGauge
