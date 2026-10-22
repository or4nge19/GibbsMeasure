/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LocalConstraint
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.UniformDecay

/-!
# Decay of the background field of a local constraint

T. Bałaban, CMP 102 (1985), Theorem 1, the decay part of the bounds (7)–(10), for an arbitrary
local constraint (`BackgroundField/LocalConstraint.lean`): `G` on the fields of `(ℤ/LN)^ι` with
values on rows `Y` at positions `pos`, blind to the links farther than `rG` from the position of
a row. The one-step instance is `BackgroundField/UniformDecay.lean`; the `(K + 1)`-step instance is
`exists_uniform_towerBackgroundField_decay` (`BackgroundField/TowerDecay.lean`).

**Weights.** `e^{δ d(·, y)}` at the sites of the axial links (`axialWeight`) and at the positions
of the rows (`rowWeight`), on the unknowns (`constraintWeightIn`) and on the equations
(`constraintWeightOut`).

**Locality** (`rowMergeField`: `x` on a set of axial links and rows, `x'` elsewhere). A component
of `G` and its derivative see only the links within `rG` of its position
(`constraint_apply_eq_of_eqOn`, `fderiv_constraint_apply_eq_of_eqOn`,
`fderiv_constraint_apply_apply_eq_of_eqOn`). Hence the constraint part of the remainder `N` on a
row `c` sees only the axial links within `rG` of `pos c` (`constraintRemainder_fst_rowMergeField`;
the linear part `C x` is `G′(0) (E x)`), and the Euler–Lagrange part on an axial link `a` sees only
the axial links within `2 rG + 5` of `a` and the rows within `rG` of `a`
(`constraintRemainder_snd_rowMergeField`): the local Wilson action of `a` sees the links within
`5`, the rows within `rG` of `a` enter the multiplier term
(`rowPairing_comp_fderiv_constraint_apply`), and their components see the links within `rG` of
their positions, within `2 rG` of `a`.

**Weighted bounds.** A sup-norm bound `‖N x - N x'‖ ≤ C_N max (‖x‖, ‖x'‖) ‖x - x'‖` transfers to the
weights at the price of `e^{δ (2 rG + 5)}` (`exp_mul_norm_rowMergeField_sub_le`,
`norm_constraintWeightOut_remainder_sub_le`). If the four kernels of the inverse of the linearised
equations decay at rate `ε`, `|X(i, j)| ≤ K_c e^{-ε d(p i, q j)}`, and the exponential sums at rate
`ε - δ` over the axial links and over the rows are at most `κ_X`, `κ_Y`, then
`‖w (K⁻¹ z)‖ ≤ 2 K_c (κ_X + κ_Y) ‖w' z‖` (`norm_constraintWeightIn_saddleInv_le`); the kernel bounds
are hypotheses of this generic statement and theorems of every instance.

**Theorems.** Two solutions are Lipschitz in the weighted norms when
`C_W C_N ρ e^{δ (2 rG + 5)} ≤ 1 / 2` (`norm_constraintWeightIn_sub_le`, from the stability lemma
`norm_sub_le_of_eq_inv_sub`; for a family of solutions on a ball:
`norm_constraintWeightIn_sub_le_of_forall`), hence so is the derivative of the family at every point
of the ball (`norm_constraintWeightIn_fderiv_le`), which in kernel form is
`‖ξ′(B) (δ_c v) (a)‖ ≤ C e^{-δ d(a, pos c)} ‖v‖` (`norm_apply_single_le_of_constraintWeightIn`).
-/

@[expose] public section

open Filter Topology Metric Matrix

namespace LatticeGauge

/-! ### Weights on the unknowns and on the equations -/

section Weights

variable {ι : Type*} [Fintype ι] {Y : Type*}

/-- The weight `e^{δ d(pos c, y)}` of the rows `c`, at their positions, around a site `y`. -/
noncomputable def rowWeight {M : ℕ} (pos : Y → ι → ZMod M) (δ : ℝ) (y : ι → ZMod M) : Y → ℝ :=
  fun c ↦ Real.exp (δ * torusDist (pos c) y)

theorem rowWeight_apply_self {M : ℕ} (pos : Y → ι → ZMod M) (δ : ℝ) (c : Y) :
    rowWeight pos δ (pos c) c = 1 := by
  simp [rowWeight, torusDist_self]

variable {A : Type*} [CStarAlgebra A] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]
  {o : List ι} [Fintype Y]

variable (A L N o) in
/-- The exponential weights `e^{δ d(·, y)}` on the unknowns `(x, μ)`: at the sites of the axial
links and at the positions of the rows. -/
noncomputable def constraintWeightIn (pos : Y → ι → ZMod (L * N)) (δ : ℝ)
    (y : ι → ZMod (L * N)) :
    ((Abelian.AxialLink L N o → A) × (Y → A)) →L[ℂ] ((Abelian.AxialLink L N o → A) × (Y → A)) :=
  ContinuousLinearMap.prod (weightedCLM (axialWeight L N o δ y) ∘L ContinuousLinearMap.fst ℂ _ _)
    (weightedCLM (rowWeight pos δ y) ∘L ContinuousLinearMap.snd ℂ _ _)

variable (A L N o) in
/-- The exponential weights `e^{δ d(·, y)}` on the equations `(B, ρ)`. -/
noncomputable def constraintWeightOut (pos : Y → ι → ZMod (L * N)) (δ : ℝ)
    (y : ι → ZMod (L * N)) :
    ((Y → A) × (Abelian.AxialLink L N o → A)) →L[ℂ] ((Y → A) × (Abelian.AxialLink L N o → A)) :=
  ContinuousLinearMap.prod (weightedCLM (rowWeight pos δ y) ∘L ContinuousLinearMap.fst ℂ _ _)
    (weightedCLM (axialWeight L N o δ y) ∘L ContinuousLinearMap.snd ℂ _ _)

theorem constraintWeightIn_apply (pos : Y → ι → ZMod (L * N)) (δ : ℝ) (y : ι → ZMod (L * N))
    (x : (Abelian.AxialLink L N o → A) × (Y → A)) :
    constraintWeightIn A L N o pos δ y x =
      (weighted (axialWeight L N o δ y) x.1, weighted (rowWeight pos δ y) x.2) :=
  rfl

theorem constraintWeightOut_apply (pos : Y → ι → ZMod (L * N)) (δ : ℝ) (y : ι → ZMod (L * N))
    (z : (Y → A) × (Abelian.AxialLink L N o → A)) :
    constraintWeightOut A L N o pos δ y z =
      (weighted (rowWeight pos δ y) z.1, weighted (axialWeight L N o δ y) z.2) :=
  rfl

theorem norm_constraintWeightOut_mk_zero (pos : Y → ι → ZMod (L * N)) (δ : ℝ)
    (y : ι → ZMod (L * N)) (B : Y → A) :
    ‖constraintWeightOut A L N o pos δ y (B, 0)‖ = ‖weighted (rowWeight pos δ y) B‖ := by
  rw [constraintWeightOut_apply, Prod.norm_def]
  dsimp only
  rw [weighted_zero, norm_zero, max_eq_left (norm_nonneg _)]

end Weights

/-! ### Locality of a local constraint and of the remainder -/

section Merge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι} {Y : Type*} [Fintype Y]
  {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → (Y → A)} {pos : Y → (ι → ZMod (L * N))} {rG : ℝ}

open Classical in
variable (L N o) in
/-- **The merged unknowns**: `x` on the axial links in `P` and on the rows in `Q`, `x'`
elsewhere. -/
noncomputable def rowMergeField (P : Abelian.AxialLink L N o → Prop) (Q : Y → Prop)
    (x x' : (Abelian.AxialLink L N o → A) × (Y → A)) :
    (Abelian.AxialLink L N o → A) × (Y → A) :=
  (fun a ↦ if P a then x.1 a else x'.1 a, fun c ↦ if Q c then x.2 c else x'.2 c)

theorem norm_rowMergeField_le (P : Abelian.AxialLink L N o → Prop) (Q : Y → Prop)
    (x x' : (Abelian.AxialLink L N o → A) × (Y → A)) :
    ‖rowMergeField L N o P Q x x'‖ ≤ max ‖x‖ ‖x'‖ := by
  classical
  have h0 : 0 ≤ max ‖x‖ ‖x'‖ := (norm_nonneg x).trans (le_max_left _ _)
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun a ↦ ?_)
    ((pi_norm_le_iff_of_nonneg h0).2 fun c ↦ ?_) <;>
  simp only [rowMergeField] <;> split_ifs
  · exact ((norm_le_pi_norm x.1 a).trans (norm_fst_le x)).trans (le_max_left _ _)
  · exact ((norm_le_pi_norm x'.1 a).trans (norm_fst_le x')).trans (le_max_right _ _)
  · exact ((norm_le_pi_norm x.2 c).trans (norm_snd_le x)).trans (le_max_left _ _)
  · exact ((norm_le_pi_norm x'.2 c).trans (norm_snd_le x')).trans (le_max_right _ _)

omit [Fintype Y] in
theorem axialEmbed_rowMergeField_apply {P : Abelian.AxialLink L N o → Prop} (Q : Y → Prop)
    (x x' : (Abelian.AxialLink L N o → A) × (Y → A))
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : ∀ h : l ∉ Abelian.treeLinks L N o, P ⟨l, h⟩) :
    axialEmbed A L N o (rowMergeField L N o P Q x x').1 l = axialEmbed A L N o x.1 l := by
  classical
  by_cases h : l ∈ Abelian.treeLinks L N o
  · rw [axialEmbed_apply_of_mem _ h, axialEmbed_apply_of_mem _ h]
  · rw [show l = (⟨l, h⟩ : Abelian.AxialLink L N o).1 from rfl, axialEmbed_apply_val,
      axialEmbed_apply_val]
    simp [rowMergeField, hl h]

variable (hGloc : ∀ Z c l a, rG < torusDist l.site (pos c) → G (Z + Pi.single l a) c = G Z c)
include hGloc

omit [Fintype Y] in
/-- A component of a local constraint sees only the links within `rG` of its position. -/
theorem constraint_apply_eq_of_eqOn (c : Y)
    {Z Z' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (h : ∀ l, torusDist l.site (pos c) ≤ rG → Z l = Z' l) : G Z c = G Z' c :=
  eq_of_forall_add_single (g := fun Z ↦ G Z c) (S := {l | torusDist l.site (pos c) ≤ rG})
    (fun Z _ a hl ↦ hGloc Z c _ a (not_le.1 hl)) h

omit [Fintype Y] in
/-- So does its derivative. -/
theorem fderiv_constraint_apply_eq_of_eqOn (c : Y)
    {Z Z' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (h : ∀ l, torusDist l.site (pos c) ≤ rG → Z l = Z' l) :
    fderiv ℂ (fun Z ↦ G Z c) Z = fderiv ℂ (fun Z ↦ G Z c) Z' :=
  eq_of_forall_add_single (g := fderiv ℂ (fun Z ↦ G Z c))
    (S := {l | torusDist l.site (pos c) ≤ rG})
    (fun _ _ a hl ↦ fderiv_add_eq_of_forall (fun W ↦ hGloc W c _ a (not_le.1 hl)) _) h

omit [Fintype Y] in
/-- The derivative of a component at a point of differentiability, applied to a field, sees only
the links within `rG` of its position. -/
theorem fderiv_constraint_apply_apply_eq_of_eqOn (c : Y)
    {W : LatticeLink (ι → ZMod (L * N)) ι → A} (hW : DifferentiableAt ℂ (fun Z ↦ G Z c) W)
    {h h' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hh : ∀ l, torusDist l.site (pos c) ≤ rG → h l = h' l) :
    fderiv ℂ (fun Z ↦ G Z c) W h = fderiv ℂ (fun Z ↦ G Z c) W h' :=
  eq_of_forall_add_single (g := fderiv ℂ (fun Z ↦ G Z c) W)
    (S := {l | torusDist l.site (pos c) ≤ rG})
    (fun k l a hl ↦ by
      have h0 := fderiv_comp_single_eq_zero hW (fun b ↦ hGloc W c l b (not_le.1 hl))
      rw [map_add, show fderiv ℂ (fun Z ↦ G Z c) W (Pi.single l a) = 0 from
        congrArg (fun φ ↦ φ a) h0, add_zero]) hh

variable [FiniteDimensional ℂ A] {C : Matrix Y (Abelian.AxialLink L N o) ℝ} {τ : A →L[ℂ] ℂ}
  {R : ℝ} (hR : 0 < R)
  (hC : ∀ c, AnalyticOnNhd ℂ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ G Z c) (ball 0 R))
  (hGl : ∀ y, fderiv ℂ G 0 (axialEmbed A L N o y) = matrixAct C y)
include hR hC

include hGl in
/-- **Locality of the constraint part of the remainder**: on the row `c` it sees only the axial
links within `rG` of the position of `c`. -/
theorem constraintRemainder_fst_rowMergeField {P : Abelian.AxialLink L N o → Prop}
    (Q : Y → Prop) (x x' : (Abelian.AxialLink L N o → A) × (Y → A)) (c : Y)
    (hP : ∀ a : Abelian.AxialLink L N o, torusDist a.1.site (pos c) ≤ rG → P a) :
    (constraintRemainder A L N o G C τ (rowMergeField L N o P Q x x')).1 c =
      (constraintRemainder A L N o G C τ x).1 c := by
  have hE : ∀ l, torusDist l.site (pos c) ≤ rG →
      axialEmbed A L N o (rowMergeField L N o P Q x x').1 l = axialEmbed A L N o x.1 l :=
    fun l hl ↦ axialEmbed_rowMergeField_apply Q x x' fun h ↦ hP ⟨l, h⟩ hl
  have h0 : (0 : LatticeLink (ι → ZMod (L * N)) ι → A) ∈ ball 0 R := mem_ball_self hR
  have hlin (y : Abelian.AxialLink L N o → A) :
      matrixAct C y c = fderiv ℂ (fun Z ↦ G Z c) 0 (axialEmbed A L N o y) := by
    rw [← fderiv_constraint_apply_apply hC h0, hGl]
  simp only [constraintRemainder, Pi.sub_apply]
  rw [hlin, hlin, constraint_apply_eq_of_eqOn hGloc c hE,
    fderiv_constraint_apply_apply_eq_of_eqOn hGloc c (hC c 0 h0).differentiableAt hE]

/-- **Locality of the Euler–Lagrange part of the remainder**: on the axial link `a` it sees only
the axial links within `2 rG + 5` of `a` and the rows within `rG` of `a`: the local Wilson action
of `a` sees the links within `5`, the rows within `rG` of `a` enter the multiplier term, and their
components see the links within `rG` of their positions. -/
theorem constraintRemainder_snd_rowMergeField (hrG : 0 ≤ rG) {P : Abelian.AxialLink L N o → Prop}
    {Q : Y → Prop} {x x' : (Abelian.AxialLink L N o → A) × (Y → A)}
    (hx : ‖x‖ ≤ R / 4) (hx' : ‖x'‖ ≤ R / 4) (a : Abelian.AxialLink L N o)
    (hP : ∀ a' : Abelian.AxialLink L N o, torusDist a'.1.site a.1.site ≤ 2 * rG + 5 → P a')
    (hQ : ∀ c : Y, torusDist a.1.site (pos c) ≤ rG → Q c) :
    (constraintRemainder A L N o G C τ (rowMergeField L N o P Q x x')).2 a =
      (constraintRemainder A L N o G C τ x).2 a := by
  set l := a.1
  have hE : ∀ l', torusDist l'.site l.site ≤ 2 * rG + 5 →
      axialEmbed A L N o (rowMergeField L N o P Q x x').1 l' = axialEmbed A L N o x.1 l' :=
    fun l' hl' ↦ axialEmbed_rowMergeField_apply Q x x' fun h ↦ hP ⟨l', h⟩ hl'
  have hm : ‖rowMergeField L N o P Q x x'‖ ≤ R / 4 :=
    (norm_rowMergeField_le P Q x x').trans (max_le hx hx')
  have hZ : ‖axialEmbed A L N o x.1‖ ≤ R / 4 :=
    ((norm_axialEmbed_le _).trans (norm_fst_le x)).trans hx
  have hZ' : ‖axialEmbed A L N o (rowMergeField L N o P Q x x').1‖ ≤ R / 4 :=
    ((norm_axialEmbed_le _).trans (norm_fst_le _)).trans hm
  simp only [constraintRemainder]
  congr 1
  simp only [ContinuousLinearMap.sub_comp, fderiv_wilsonActionC_comp_single,
    fderiv_fderiv_wilsonActionC_apply_comp_single]
  have h₅ : ∀ l', torusDist l'.site l.site ≤ 5 →
      axialEmbed A L N o (rowMergeField L N o P Q x x').1 l' = axialEmbed A L N o x.1 l' :=
    fun l' hl' ↦ hE l' (by linarith)
  rw [fderiv_localWilson_eq_of_eqOn τ l h₅, fderiv_fderiv_localWilson_apply_eq_of_eqOn τ l 0 h₅]
  congr 1
  ext1 v
  rw [← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.sub_comp,
    rowPairing_comp_fderiv_constraint_apply hC hGloc hR hZ',
    rowPairing_comp_fderiv_constraint_apply hC hGloc hR hZ]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  have hμ : (rowMergeField L N o P Q x x').2 c = x.2 c := by
    classical
    simp [rowMergeField, hQ c hc]
  have hD : fderiv ℂ (fun Z ↦ G Z c) (axialEmbed A L N o (rowMergeField L N o P Q x x').1) =
      fderiv ℂ (fun Z ↦ G Z c) (axialEmbed A L N o x.1) :=
    fderiv_constraint_apply_eq_of_eqOn hGloc c fun l' hl' ↦ hE l' (by
      have := torusDist_triangle l'.site (pos c) l.site
      rw [torusDist_comm (pos c)] at this
      linarith)
  rw [hμ, hD]

end Merge

/-! ### The remainder in weighted norms -/

section WeightedRemainder

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι} {Y : Type*} [Fintype Y]

/-- **Merging in weighted norms**: the unknowns equal to `x` within `r` of the site `s` and to
`x'` elsewhere differ from `x'` by at most `e^{δ r} e^{-δ d(s, y)}` times the weighted norm of
`x - x'`. -/
theorem exp_mul_norm_rowMergeField_sub_le (pos : Y → ι → ZMod (L * N)) {δ : ℝ} (hδ : 0 ≤ δ)
    (y s : ι → ZMod (L * N)) (r : ℝ) (x x' : (Abelian.AxialLink L N o → A) × (Y → A)) :
    Real.exp (δ * torusDist s y) * ‖rowMergeField L N o (fun a ↦ torusDist a.1.site s ≤ r)
      (fun c ↦ torusDist s (pos c) ≤ r) x x' - x'‖ ≤
        Real.exp (δ * r) * ‖constraintWeightIn A L N o pos δ y (x - x')‖ := by
  classical
  set W := ‖constraintWeightIn A L N o pos δ y (x - x')‖
  have hW0 : 0 ≤ W := norm_nonneg _
  have hW₁ : ‖weighted (axialWeight L N o δ y) (x - x').1‖ ≤ W :=
    norm_fst_le (constraintWeightIn A L N o pos δ y (x - x'))
  have hW₂ : ‖weighted (rowWeight pos δ y) (x - x').2‖ ≤ W :=
    norm_snd_le (constraintWeightIn A L N o pos δ y (x - x'))
  have key : ‖rowMergeField L N o (fun a ↦ torusDist a.1.site s ≤ r)
      (fun c ↦ torusDist s (pos c) ≤ r) x x' - x'‖ ≤
        Real.exp (δ * r - δ * torusDist s y) * W := by
    have h0 : 0 ≤ Real.exp (δ * r - δ * torusDist s y) * W := by positivity
    rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun a ↦ ?_)
      ((pi_norm_le_iff_of_nonneg h0).2 fun c ↦ ?_)
    · simp only [Prod.fst_sub, Pi.sub_apply, rowMergeField]
      split_ifs with ha
      · have h := norm_le_exp_neg_mul_of_norm_weighted_le
          (f := fun a : Abelian.AxialLink L N o ↦ torusDist a.1.site y) hW₁ a
        refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hW0)
        have := torusDist_triangle s a.1.site y
        rw [torusDist_comm s a.1.site] at this
        nlinarith
      · rw [sub_self, norm_zero]
        exact h0
    · simp only [Prod.snd_sub, Pi.sub_apply, rowMergeField]
      split_ifs with hc
      · have h := norm_le_exp_neg_mul_of_norm_weighted_le
          (f := fun c : Y ↦ torusDist (pos c) y) hW₂ c
        refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hW0)
        have := torusDist_triangle s (pos c) y
        nlinarith
      · rw [sub_self, norm_zero]
        exact h0
  calc Real.exp (δ * torusDist s y) * ‖rowMergeField L N o (fun a ↦ torusDist a.1.site s ≤ r)
        (fun c ↦ torusDist s (pos c) ≤ r) x x' - x'‖
      ≤ Real.exp (δ * torusDist s y) * (Real.exp (δ * r - δ * torusDist s y) * W) := by gcongr
    _ = Real.exp (δ * r) * W := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf

variable [FiniteDimensional ℂ A] {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → (Y → A)}
  {C : Matrix Y (Abelian.AxialLink L N o) ℝ} {pos : Y → (ι → ZMod (L * N))} {rG : ℝ}
  {τ : A →L[ℂ] ℂ}

/-- **The quadratic Lipschitz bound of the remainder in weighted norms**: by locality
(`constraintRemainder_fst_rowMergeField`, `constraintRemainder_snd_rowMergeField`), each
component of `N x - N x'` is that of `N x̃ - N x'` for unknowns `x̃` equal to `x` within
`2 rG + 5` of the component and to `x'` elsewhere, so a sup-norm bound
`‖N x - N x'‖ ≤ C_N max (‖x‖, ‖x'‖) ‖x - x'‖` on the ball of radius `ρ₀ ≤ R / 4` transfers to
the weights `e^{δ d(·, y)}` at the price of `e^{δ (2 rG + 5)}`. -/
theorem norm_constraintWeightOut_remainder_sub_le {R CN δ ρ₀ : ℝ} (hR : 0 < R)
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ G Z c) (ball 0 R))
    (hGl : ∀ y, fderiv ℂ G 0 (axialEmbed A L N o y) = matrixAct C y)
    (hGloc : ∀ Z c l a, rG < torusDist l.site (pos c) → G (Z + Pi.single l a) c = G Z c)
    (hrG : 0 ≤ rG) (hδ : 0 ≤ δ) (hCN : 0 ≤ CN) (hρ₀ : ρ₀ ≤ R / 4)
    (hlip : ∀ x x' : (Abelian.AxialLink L N o → A) × (Y → A), ‖x‖ ≤ ρ₀ → ‖x'‖ ≤ ρ₀ →
      ‖constraintRemainder A L N o G C τ x - constraintRemainder A L N o G C τ x'‖ ≤
        CN * max ‖x‖ ‖x'‖ * ‖x - x'‖)
    (y : ι → ZMod (L * N)) {x x' : (Abelian.AxialLink L N o → A) × (Y → A)}
    (hx : ‖x‖ ≤ ρ₀) (hx' : ‖x'‖ ≤ ρ₀) :
    ‖constraintWeightOut A L N o pos δ y
        (constraintRemainder A L N o G C τ x - constraintRemainder A L N o G C τ x')‖ ≤
      CN * max ‖x‖ ‖x'‖ * Real.exp (δ * (2 * rG + 5)) *
        ‖constraintWeightIn A L N o pos δ y (x - x')‖ := by
  set ρ := max ‖x‖ ‖x'‖
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans (le_max_left _ _)
  set W := ‖constraintWeightIn A L N o pos δ y (x - x')‖
  have hW0 : 0 ≤ W := norm_nonneg _
  have hRHS : 0 ≤ CN * ρ * Real.exp (δ * (2 * rG + 5)) * W := by positivity
  have hcomp (s : ι → ZMod (L * N)) (r : ℝ) (hr : r ≤ 2 * rG + 5) :
      Real.exp (δ * torusDist s y) * ‖constraintRemainder A L N o G C τ
          (rowMergeField L N o (fun a ↦ torusDist a.1.site s ≤ r)
            (fun c ↦ torusDist s (pos c) ≤ r) x x') -
        constraintRemainder A L N o G C τ x'‖ ≤ CN * ρ * Real.exp (δ * (2 * rG + 5)) * W := by
    set x₁ := rowMergeField L N o (fun a ↦ torusDist a.1.site s ≤ r)
      (fun c ↦ torusDist s (pos c) ≤ r) x x'
    have hx₁ : ‖x₁‖ ≤ ρ := norm_rowMergeField_le _ _ x x'
    have hl := hlip x₁ x' (hx₁.trans (max_le hx hx')) hx'
    have hmax : max ‖x₁‖ ‖x'‖ ≤ ρ := max_le hx₁ (le_max_right _ _)
    have hm := exp_mul_norm_rowMergeField_sub_le (A := A) (o := o) pos hδ y s r x x'
    calc Real.exp (δ * torusDist s y) * ‖constraintRemainder A L N o G C τ x₁ -
          constraintRemainder A L N o G C τ x'‖
        ≤ Real.exp (δ * torusDist s y) * (CN * ρ * ‖x₁ - x'‖) := by
          gcongr
          exact hl.trans (by gcongr)
      _ = CN * ρ * (Real.exp (δ * torusDist s y) * ‖x₁ - x'‖) := by ring
      _ ≤ CN * ρ * (Real.exp (δ * r) * W) := by gcongr
      _ ≤ CN * ρ * Real.exp (δ * (2 * rG + 5)) * W := by
          rw [← mul_assoc]
          gcongr
  rw [constraintWeightOut_apply, Prod.norm_def]
  dsimp only
  refine max_le ((pi_norm_le_iff_of_nonneg hRHS).2 fun c ↦ ?_)
    ((pi_norm_le_iff_of_nonneg hRHS).2 fun a ↦ ?_)
  · have hpos : 0 < rowWeight pos δ y c := Real.exp_pos _
    rw [weighted_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    have hloc : (constraintRemainder A L N o G C τ x -
        constraintRemainder A L N o G C τ x').1 c =
        (constraintRemainder A L N o G C τ (rowMergeField L N o
          (fun a ↦ torusDist a.1.site (pos c) ≤ rG)
          (fun c' ↦ torusDist (pos c) (pos c') ≤ rG) x x') -
            constraintRemainder A L N o G C τ x').1 c := by
      simp only [Prod.fst_sub, Pi.sub_apply]
      rw [constraintRemainder_fst_rowMergeField hGloc hR hC hGl _ x x' c fun a ha ↦ ha]
    rw [hloc]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ c).trans (norm_fst_le _))
      (Real.exp_pos _).le).trans (hcomp _ rG (by linarith))
  · have hpos : 0 < axialWeight L N o δ y a := Real.exp_pos _
    rw [weighted_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    have hloc : (constraintRemainder A L N o G C τ x -
        constraintRemainder A L N o G C τ x').2 a =
        (constraintRemainder A L N o G C τ (rowMergeField L N o
          (fun a' ↦ torusDist a'.1.site a.1.site ≤ 2 * rG + 5)
          (fun c ↦ torusDist a.1.site (pos c) ≤ 2 * rG + 5) x x') -
            constraintRemainder A L N o G C τ x').2 a := by
      simp only [Prod.snd_sub, Pi.sub_apply]
      rw [constraintRemainder_snd_rowMergeField hGloc hR hC hrG (by linarith) (by linarith) a
        (fun a' ha' ↦ ha') fun c hc ↦ by linarith]
    rw [hloc]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ a).trans (norm_snd_le _))
      (Real.exp_pos _).le).trans (hcomp _ (2 * rG + 5) le_rfl)

end WeightedRemainder

/-! ### The inverse of the linearised equations in weighted norms -/

section WeightedInverse

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι} {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The inverse of the linearised equations in weighted norms**: if the four kernels of the
saddle-point inverse decay at rate `ε` between the sites of the axial links and the positions of
the rows, `|X(i, j)| ≤ K_c e^{-ε d(p i, q j)}`, and the exponential sums at rate `ε - δ` over the
axial links and over the rows are bounded by `κ_X` and `κ_Y`, then
`‖w (K⁻¹ z)‖ ≤ 2 K_c (κ_X + κ_Y) ‖w' z‖` in the weights `e^{δ d(·, y)}`
(`norm_weighted_matrixAct_le`). -/
theorem norm_constraintWeightIn_saddleInv_le (C : Matrix Y (Abelian.AxialLink L N o) ℝ)
    (pos : Y → ι → ZMod (L * N)) {Kc ε δ κX κY : ℝ} (hKc : 0 ≤ Kc) (hδ : 0 ≤ δ)
    (hκX : 0 ≤ κX) (hκY : 0 ≤ κY)
    (hH : ∀ a r, |saddleMinimizer ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C a r| ≤
      Kc * Real.exp (-(ε * torusDist a.1.site (pos r))))
    (hG : ∀ a b, |saddleGreen ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C a b| ≤
      Kc * Real.exp (-(ε * torusDist a.1.site b.1.site)))
    (hΛ : ∀ r r', |saddleMultiplier ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C r r'| ≤
      Kc * Real.exp (-(ε * torusDist (pos r) (pos r'))))
    (hG' : ∀ r a,
      |saddleGreenMultiplier ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C r a| ≤
        Kc * Real.exp (-(ε * torusDist (pos r) a.1.site)))
    (hsX : ∀ s : ι → ZMod (L * N), ∑ b : Abelian.AxialLink L N o,
      Real.exp (-((ε - δ) * torusDist s b.1.site)) ≤ κX)
    (hsY : ∀ s : ι → ZMod (L * N), ∑ r, Real.exp (-((ε - δ) * torusDist s (pos r))) ≤ κY)
    (y : ι → ZMod (L * N)) (z : (Y → A) × (Abelian.AxialLink L N o → A)) :
    ‖constraintWeightIn A L N o pos δ y (constraintSaddleInv A L N o C z)‖ ≤
      2 * (Kc * (κX + κY)) * ‖constraintWeightOut A L N o pos δ y z‖ := by
  set E := (axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o
  have k₁ := norm_weighted_matrixAct_le (X := saddleMinimizer E C)
    (fun a : Abelian.AxialLink L N o ↦ a.1.site) pos y hKc hδ hκY hH
    (fun a ↦ hsY a.1.site) z.1
  have k₂ := norm_weighted_matrixAct_le (X := saddleGreen E C)
    (fun a : Abelian.AxialLink L N o ↦ a.1.site) (fun a : Abelian.AxialLink L N o ↦ a.1.site) y
    hKc hδ hκX hG (fun a ↦ hsX a.1.site) z.2
  have k₃ := norm_weighted_matrixAct_le (X := saddleMultiplier E C) pos pos y hKc hδ hκY hΛ
    (fun r ↦ hsY (pos r)) z.1
  have k₄ := norm_weighted_matrixAct_le (X := saddleGreenMultiplier E C) pos
    (fun a : Abelian.AxialLink L N o ↦ a.1.site) y hKc hδ hκX hG' (fun r ↦ hsX (pos r)) z.2
  change ‖weighted (axialWeight L N o δ y) (matrixAct (saddleMinimizer E C) z.1)‖ ≤
    Kc * κY * ‖weighted (rowWeight pos δ y) z.1‖ at k₁
  change ‖weighted (axialWeight L N o δ y) (matrixAct (saddleGreen E C) z.2)‖ ≤
    Kc * κX * ‖weighted (axialWeight L N o δ y) z.2‖ at k₂
  change ‖weighted (rowWeight pos δ y) (matrixAct (saddleMultiplier E C) z.1)‖ ≤
    Kc * κY * ‖weighted (rowWeight pos δ y) z.1‖ at k₃
  change ‖weighted (rowWeight pos δ y) (matrixAct (saddleGreenMultiplier E C) z.2)‖ ≤
    Kc * κX * ‖weighted (axialWeight L N o δ y) z.2‖ at k₄
  set W := ‖constraintWeightOut A L N o pos δ y z‖
  have hW₁ : ‖weighted (rowWeight pos δ y) z.1‖ ≤ W :=
    norm_fst_le (constraintWeightOut A L N o pos δ y z)
  have hW₂ : ‖weighted (axialWeight L N o δ y) z.2‖ ≤ W :=
    norm_snd_le (constraintWeightOut A L N o pos δ y z)
  have hY0 : 0 ≤ Kc * κY := mul_nonneg hKc hκY
  have hX0 : 0 ≤ Kc * κX := mul_nonneg hKc hκX
  have hW0 : 0 ≤ W := norm_nonneg _
  rw [constraintWeightIn_apply, constraintSaddleInv_apply, Prod.norm_def]
  dsimp only
  refine max_le ?_ ?_
  · rw [weighted_add]
    refine (norm_add_le _ _).trans ?_
    have e₁ := k₁.trans (mul_le_mul_of_nonneg_left hW₁ hY0)
    have e₂ := k₂.trans (mul_le_mul_of_nonneg_left hW₂ hX0)
    nlinarith
  · rw [weighted_add]
    refine (norm_add_le _ _).trans ?_
    have e₁ := k₃.trans (mul_le_mul_of_nonneg_left hW₁ hY0)
    have e₂ := k₄.trans (mul_le_mul_of_nonneg_left hW₂ hX0)
    nlinarith

end WeightedInverse

/-! ### Decay of the solutions and of their derivative -/

section Decay

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι} {Y : Type*} [Fintype Y]

/-- **Stability of the solutions in weighted norms**: two solutions `x`, `x'` of the equations
of a local constraint with data `B`, `B'` satisfy
`‖w (x - x')‖ ≤ 2 C_W ‖w' (B - B')‖` whenever `‖w (K⁻¹ z)‖ ≤ C_W ‖w' z‖` and the weighted
Lipschitz constant `s` of the remainder between them has `C_W s ≤ 1 / 2`
(`norm_sub_le_of_eq_inv_sub`). -/
theorem norm_constraintWeightIn_sub_le [FiniteDimensional ℂ A] [DecidableEq Y]
    {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → (Y → A)}
    {C : Matrix Y (Abelian.AxialLink L N o) ℝ} {τ : A →L[ℂ] ℂ}
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (hGl : ∀ y, fderiv ℂ G 0 (axialEmbed A L N o y) = matrixAct C y)
    (hM : IsUnit (saddleForm ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C).det)
    (hS : IsUnit (saddlePropagator ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C).det)
    (pos : Y → ι → ZMod (L * N)) (δ : ℝ) (y : ι → ZMod (L * N)) {CW s : ℝ} (hCW : 0 ≤ CW)
    (hWK : ∀ z, ‖constraintWeightIn A L N o pos δ y (constraintSaddleInv A L N o C z)‖ ≤
      CW * ‖constraintWeightOut A L N o pos δ y z‖)
    {B B' : Y → A} {x x' : (Abelian.AxialLink L N o → A) × (Y → A)}
    (hx : IsConstraintCriticalEq A L N o G τ B x) (hx' : IsConstraintCriticalEq A L N o G τ B' x')
    (hN : ‖constraintWeightOut A L N o pos δ y
        (constraintRemainder A L N o G C τ x - constraintRemainder A L N o G C τ x')‖ ≤
      s * ‖constraintWeightIn A L N o pos δ y (x - x')‖) (hs : CW * s ≤ 1 / 2) :
    ‖constraintWeightIn A L N o pos δ y (x - x')‖ ≤
      2 * CW * ‖weighted (rowWeight pos δ y) (B - B')‖ := by
  have hfix (B : Y → A) (x : (Abelian.AxialLink L N o → A) × (Y → A))
      (hx : IsConstraintCriticalEq A L N o G τ B x) :
      x = constraintSaddleInv A L N o C ((B, 0) - constraintRemainder A L N o G C τ x) := by
    have h := (constraintSaddleOp_add_constraintRemainder_eq_iff hGl hτ hfaith B x).2 hx
    rw [← h, add_sub_cancel_right, constraintSaddleInv_constraintSaddleOp hM hS]
  have key := norm_sub_le_of_eq_inv_sub
    (Kinv := (constraintSaddleInv A L N o C).toLinearMap.toAddMonoidHom)
    (N := constraintRemainder A L N o G C τ)
    (Φ := (constraintWeightIn A L N o pos δ y).toLinearMap.toAddMonoidHom)
    (Ψ := (constraintWeightOut A L N o pos δ y).toLinearMap.toAddMonoidHom)
    (hfix B x hx) (hfix B' x' hx') hCW hWK hN hs
  refine key.trans (le_of_eq ?_)
  change 2 * CW * ‖constraintWeightOut A L N o pos δ y ((B, 0) - (B', 0))‖ = _
  rw [Prod.mk_sub_mk, sub_zero, norm_constraintWeightOut_mk_zero]

/-- **The solutions of the equations of a local constraint are Lipschitz in weighted norms**:
if the solutions `ξ B` on a ball stay in the ball of radius `ρ ≤ ρ₀` on which the remainder is
quadratically Lipschitz with constant `C_N`, the weighted inverse is bounded by `C_W`, and
`C_W C_N ρ e^{δ (2 rG + 5)} ≤ 1 / 2`, then for every site `y`
`‖w (ξ B - ξ B')‖ ≤ 2 C_W ‖w' (B - B')‖` (`norm_constraintWeightOut_remainder_sub_le`,
`norm_constraintWeightIn_sub_le`). -/
theorem norm_constraintWeightIn_sub_le_of_forall [FiniteDimensional ℂ A] [DecidableEq Y]
    {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → (Y → A)}
    {C : Matrix Y (Abelian.AxialLink L N o) ℝ} {τ : A →L[ℂ] ℂ} {pos : Y → ι → ZMod (L * N)}
    {rG R CN CW δ ρ ρ₀ ε : ℝ}
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (hGl : ∀ y, fderiv ℂ G 0 (axialEmbed A L N o y) = matrixAct C y)
    (hM : IsUnit (saddleForm ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C).det)
    (hS : IsUnit (saddlePropagator ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C).det)
    (hR : 0 < R)
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ G Z c) (ball 0 R))
    (hGloc : ∀ Z c l a, rG < torusDist l.site (pos c) → G (Z + Pi.single l a) c = G Z c)
    (hrG : 0 ≤ rG) (hδ : 0 ≤ δ) (hCN : 0 ≤ CN) (hCW : 0 ≤ CW) (hρ₀ : ρ₀ ≤ R / 4)
    (hlip : ∀ x x' : (Abelian.AxialLink L N o → A) × (Y → A), ‖x‖ ≤ ρ₀ → ‖x'‖ ≤ ρ₀ →
      ‖constraintRemainder A L N o G C τ x - constraintRemainder A L N o G C τ x'‖ ≤
        CN * max ‖x‖ ‖x'‖ * ‖x - x'‖)
    (hWK : ∀ y z, ‖constraintWeightIn A L N o pos δ y (constraintSaddleInv A L N o C z)‖ ≤
      CW * ‖constraintWeightOut A L N o pos δ y z‖)
    (hρ : ρ ≤ ρ₀) (hsmall : CW * (CN * ρ * Real.exp (δ * (2 * rG + 5))) ≤ 1 / 2)
    {ξ : (Y → A) → (Abelian.AxialLink L N o → A) × (Y → A)}
    (hξ : ∀ B ∈ ball (0 : Y → A) ε, IsConstraintCriticalEq A L N o G τ B (ξ B) ∧ ‖ξ B‖ ≤ ρ) :
    ∀ B ∈ ball (0 : Y → A) ε, ∀ B' ∈ ball (0 : Y → A) ε, ∀ y : ι → ZMod (L * N),
      ‖constraintWeightIn A L N o pos δ y (ξ B - ξ B')‖ ≤
        2 * CW * ‖weighted (rowWeight pos δ y) (B - B')‖ := by
  intro B hB B' hB' y
  obtain ⟨h₁, h₂⟩ := hξ B hB
  obtain ⟨h₁', h₂'⟩ := hξ B' hB'
  have hmax : max ‖ξ B‖ ‖ξ B'‖ ≤ ρ := max_le h₂ h₂'
  have hN := norm_constraintWeightOut_remainder_sub_le (pos := pos) hR hC hGl hGloc hrG hδ hCN
    hρ₀ hlip y (h₂.trans hρ) (h₂'.trans hρ)
  have hs : CW * (CN * max ‖ξ B‖ ‖ξ B'‖ * Real.exp (δ * (2 * rG + 5))) ≤ 1 / 2 :=
    le_trans (by gcongr) hsmall
  exact norm_constraintWeightIn_sub_le hτ hfaith hGl hM hS pos δ y hCW (hWK y) h₁ h₁' hN hs

/-- **Weighted bounds on the derivative**: if the solutions are Lipschitz in the weighted norms
on a ball, so is their derivative at every point of the ball. -/
theorem norm_constraintWeightIn_fderiv_le {pos : Y → ι → ZMod (L * N)}
    {ξ : (Y → A) → (Abelian.AxialLink L N o → A) × (Y → A)} {ε C δ : ℝ}
    (y : ι → ZMod (L * N)) (hC : 0 ≤ C) (hξan : AnalyticOnNhd ℂ ξ (ball 0 ε))
    (hw : ∀ B ∈ ball (0 : Y → A) ε, ∀ B' ∈ ball (0 : Y → A) ε,
      ‖constraintWeightIn A L N o pos δ y (ξ B - ξ B')‖ ≤
        C * ‖weighted (rowWeight pos δ y) (B - B')‖)
    {B : Y → A} (hB : B ∈ ball 0 ε) (β : Y → A) :
    ‖constraintWeightIn A L N o pos δ y (fderiv ℂ ξ B β)‖ ≤
      C * ‖weighted (rowWeight pos δ y) β‖ := by
  have hl : HasDerivAt (fun t : ℂ ↦ B + t • β) β 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const β).const_add B
  have hξd : HasFDerivAt ξ (fderiv ℂ ξ B) (B + (0 : ℂ) • β) := by
    rw [zero_smul, add_zero]
    exact (hξan B hB).differentiableAt.hasFDerivAt
  have hg := (constraintWeightIn A L N o pos δ y).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
    (hξd.comp_hasDerivAt (0 : ℂ) hl)
  refine hg.le_of_lip' (mul_nonneg hC (norm_nonneg _)) ?_
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), B + t • β ∈ ball (0 : Y → A) ε :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using isOpen_ball.mem_nhds hB)
  filter_upwards [hev] with t ht
  simp only [Function.comp_apply, zero_smul, add_zero, sub_zero]
  rw [← map_sub]
  refine (hw _ ht B hB).trans (le_of_eq ?_)
  rw [add_sub_cancel_left, ← weightedCLM_apply, map_smul, norm_smul, weightedCLM_apply]
  ring

/-- **Kernel decay read off from the weighted bound**: if the weighted norms of `η β` are at most
`C` times those of `β` for every site, then `‖η (δ_c v) (a)‖ ≤ C e^{-δ d(a, pos c)} ‖v‖` on the
axial links and `‖η (δ_c v) (c')‖ ≤ C e^{-δ d(pos c', pos c)} ‖v‖` on the rows. -/
theorem norm_apply_single_le_of_constraintWeightIn [DecidableEq Y] {pos : Y → ι → ZMod (L * N)}
    {δ C : ℝ} {η : (Y → A) → (Abelian.AxialLink L N o → A) × (Y → A)}
    (hη : ∀ (y : ι → ZMod (L * N)) β,
      ‖constraintWeightIn A L N o pos δ y (η β)‖ ≤ C * ‖weighted (rowWeight pos δ y) β‖)
    (c : Y) (v : A) :
    (∀ a : Abelian.AxialLink L N o, ‖(η (Pi.single c v)).1 a‖ ≤
      Real.exp (-(δ * torusDist a.1.site (pos c))) * (C * ‖v‖)) ∧
    ∀ c' : Y, ‖(η (Pi.single c v)).2 c'‖ ≤
      Real.exp (-(δ * torusDist (pos c') (pos c))) * (C * ‖v‖) := by
  set y := pos c
  have hβ : ‖weighted (rowWeight pos δ y) (Pi.single c v)‖ = ‖v‖ := by
    rw [weighted_single, rowWeight_apply_self, one_smul, Pi.norm_single]
  have h := hη y (Pi.single c v)
  rw [hβ] at h
  refine ⟨fun a ↦ ?_, fun c' ↦ ?_⟩
  · exact norm_le_exp_neg_mul_of_norm_weighted_le
      (f := fun a : Abelian.AxialLink L N o ↦ torusDist a.1.site y)
      ((norm_fst_le (constraintWeightIn A L N o pos δ y (η (Pi.single c v)))).trans h) a
  · exact norm_le_exp_neg_mul_of_norm_weighted_le (f := fun c : Y ↦ torusDist (pos c) y)
      ((norm_snd_le (constraintWeightIn A L N o pos δ y (η (Pi.single c v)))).trans h) c'

end Decay

end LatticeGauge
