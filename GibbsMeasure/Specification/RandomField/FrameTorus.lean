/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.WallGroup
public import GibbsMeasure.Specification.RandomField.PeriodicExtension
public import GibbsMeasure.Specification.RandomField.FoldedArray
public import GibbsMeasure.Specification.ComparisonState

/-!
# Rectangular tori of a frame, their cells and folds

The **rectangular torus** of a frame `n` with height periods `p` is `ℤⁱ ⧸ Γ`,
`Γ = frameLattice n p = {x | p a ∣ n_a · x for every a}` ([M] §6.2: for the coordinate frame the
tori `C(p₁, p₂, p₃)`, for the diagonal frame `D(p₁/2, p₂/2, p₃)`). It **carries** a cell structure
of doubled width `W` when `p a = W c a` (one period consists of `2 c a` layers): then the period
translations are wall elements, normal in the wall group, and the quotient
`torusWallGroup n A W p` of the wall group by the periods acts on the torus fields. It acts
simply transitively on the cells of the torus: `torusCellEquiv` identifies it with the layer
indices modulo the periods, so the torus has `∏ₐ 2 c a` cells.

## Main results

* `frameLattice`, `periodSubgroup`; `periodSubgroup_le_wallGroup` (**carrying**: periods are wall
  elements); `smul_mem_frameLattice`; the normality instance.
* `mapsTo_frameCell_add`: **cutting**, a translation whose doubled heights are multiples of the
  doubled width permutes the open cells.
* `torusMap`, `torusPull`, `periodicExtension_torusPull`, `torusPull_mul`,
  `torusPull_of_mem_periodSubgroup`: the oriented pullback of torus fields by lattice isometries
  preserving `Γ`, compatible with the periodic extension, a right action trivial on the periods.
* `torusWallGroup`, `torusAct`, `torusAct_mul`: the right action of the wall group modulo the
  periods on torus fields.
* `IsWallElement.eq_data`, `layerIndex`: the open cell containing the image of the base cell;
  `torusCellEquiv`, `nat_card_torusWallGroup`, `finite_torusWallGroup`: **the wall group modulo
  the periods acts simply transitively on the cells of the torus**, which are `∏ₐ 2 c a` in
  number.
* `foldMap`, `torusFold`: the folded copies on the infinite lattice (on periodic fields the
  pullback by a representative, `foldMap_mk_periodicExtension`) and the folded array as a torus
  functional (`sum_foldMap_periodicExtension`); `torusFold_torusAct` (invariance),
  `abs_torusFold_le`; `sum_foldMap_foldMap` (the fold hypothesis, on every field),
  `measurePreserving_foldMap` (wall invariance of the periodic extension of an invariant torus
  law); `integral_le_integral_tilted_add_log_div_foldMap`: **[M] Proposition 10.1 with the fold
  hypothesis discharged**.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: §6.2,
  Definitions 6.2–6.4, Proposition 10.1.
-/

@[expose] public section

open Finset Function MeasureTheory CubicalCochain AffineSignedPerm RandomField

namespace CubicalCochain

/-! ### Rectangular tori -/

section Lattice

variable {ι α : Type*} [Fintype ι]

/-- **The period lattice of the rectangular torus** of the frame `n` with height periods `p`: the
lattice points all of whose frame heights `n_a · x` are multiples of `p a`. -/
def frameLattice (n : α → ι → ℤ) (p : α → ℤ) : AddSubgroup (ι → ℤ) where
  carrier := {x | ∀ a, p a ∣ dotInt (n a) x}
  add_mem' {x y} hx hy a := by
    rw [dotInt_add_right]
    exact dvd_add (hx a) (hy a)
  zero_mem' a := by simp [dotInt]
  neg_mem' {x} hx a := by
    rw [show dotInt (n a) (-x) = -dotInt (n a) x by simp [dotInt]]
    exact (hx a).neg_right

theorem mem_frameLattice {n : α → ι → ℤ} {p : α → ℤ} {x : ι → ℤ} :
    x ∈ frameLattice n p ↔ ∀ a, p a ∣ dotInt (n a) x :=
  Iff.rfl

end Lattice

end CubicalCochain

namespace AffineSignedPerm

/-! ### Periods -/

section Periods

variable {ι α : Type*}

/-- The translation `x ↦ x + v`. -/
def translation (v : ι → ℤ) : AffineSignedPerm ι := ofIsometry (Equiv.refl ι) 1 v

@[simp]
theorem translation_right (v : ι → ℤ) : (translation v).right = 1 :=
  rfl

@[simp]
theorem translationPart_translation (v : ι → ℤ) : translationPart (translation v) = v :=
  rfl

@[simp]
theorem dirs_translation (v : ι → ℤ) : dirs (translation v) = Equiv.refl ι :=
  rfl

@[simp]
theorem signs_translation (v : ι → ℤ) : signs (translation v) = 1 :=
  signs_ofIsometry _ _ _

/-- **The period translations** of a lattice `Γ`, as a subgroup. -/
def periodSubgroup (Γ : AddSubgroup (ι → ℤ)) : Subgroup (AffineSignedPerm ι) where
  carrier := {g | g.right = 1 ∧ translationPart g ∈ Γ}
  one_mem' := ⟨rfl, Γ.zero_mem⟩
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨by rw [SemidirectProduct.mul_right, hg1, hh1, one_mul], ?_⟩
    rw [translationPart_mul, hg1, one_smul]
    exact Γ.add_mem hg2 hh2
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    refine ⟨by rw [SemidirectProduct.inv_right, hg1, inv_one], ?_⟩
    rw [translationPart_inv, hg1, inv_one, one_smul]
    exact Γ.neg_mem hg2

theorem mem_periodSubgroup {Γ : AddSubgroup (ι → ℤ)} {g : AffineSignedPerm ι} :
    g ∈ periodSubgroup Γ ↔ g.right = 1 ∧ translationPart g ∈ Γ :=
  Iff.rfl

theorem translation_mem_periodSubgroup {Γ : AddSubgroup (ι → ℤ)} {v : ι → ℤ} (hv : v ∈ Γ) :
    translation v ∈ periodSubgroup Γ :=
  ⟨rfl, hv⟩

theorem eq_translation_of_right_eq_one {g : AffineSignedPerm ι} (hg : g.right = 1) :
    g = translation (translationPart g) :=
  SemidirectProduct.ext rfl hg

/-- **Translations commute with lattice isometries up to the linear part**:
`g τ_v = τ_{r v} g`. -/
theorem mul_translation (g : AffineSignedPerm ι) (v : ι → ℤ) :
    g * translation v = translation (g.right • v) * g := by
  refine ext_smul (R := ℤ) fun x ↦ ?_
  simp only [mul_smul, translation, ofIsometry_smul, isometry_refl_one]
  rw [AffineSignedPerm.smul_def, AffineSignedPerm.smul_def, smul_add]
  abel

end Periods

section Carrying

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}
  {p : α → ℤ}

/-- **Wall elements preserve the period lattice of a rectangular torus of their frame.** -/
theorem smul_mem_frameLattice {g : AffineSignedPerm ι} (hg : g ∈ wallGroup n A W)
    {γ : ι → ℤ} (hγ : γ ∈ frameLattice n p) : g.right • γ ∈ frameLattice n p := by
  obtain ⟨ε, lam, h⟩ := hg
  intro a
  rw [right_smul_eq_signedPerm, (isFrameIsometry_iff_dotInt.1 h.isFrameIsometry) a γ]
  exact (hγ a).mul_left _

/-- **Carrying**: if each height period is a multiple of the doubled width, `p a = W c a`, every
period translation of the torus is a wall element. -/
theorem periodSubgroup_le_wallGroup {c : α → ℤ} (hp : ∀ a, p a = W * c a) :
    periodSubgroup (frameLattice n p) ≤ wallGroup n A W := by
  rintro g ⟨hg1, hg2⟩
  rw [eq_translation_of_right_eq_one hg1]
  have hj : ∀ a, ∃ j, dotInt (n a) (translationPart g) = W * j := fun a ↦ by
    obtain ⟨t, ht⟩ := hg2 a
    exact ⟨c a * t, by rw [ht, hp a]; ring⟩
  choose j hj using hj
  exact ofIsometry_mem_wallGroup (isWallElement_translate (A := A) hj)

/-- The period translations are normal in the wall group. -/
instance normal_periodSubgroup_subgroupOf :
    ((periodSubgroup (frameLattice n p)).subgroupOf (wallGroup n A W)).Normal where
  conj_mem t ht g := by
    rw [Subgroup.mem_subgroupOf] at ht ⊢
    obtain ⟨ht1, ht2⟩ := ht
    have ht' : (t : AffineSignedPerm ι) = translation (translationPart (t : AffineSignedPerm ι)) :=
      eq_translation_of_right_eq_one ht1
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ht', mul_translation, mul_assoc,
      mul_inv_cancel, mul_one]
    exact translation_mem_periodSubgroup (smul_mem_frameLattice g.2 ht2)

end Carrying

end AffineSignedPerm

namespace CubicalCochain

/-! ### Cutting -/

section Cutting

variable {ι α : Type*} [LinearOrder ι] [Fintype ι]

/-- **Cutting**: a translation whose doubled frame heights are multiples `W j` of the doubled
width carries the open cell `κ` into the open cell `κ + j`. -/
theorem mapsTo_frameCell_add {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ} {v : ι → ℤ} {j : α → ℤ}
    (hv : ∀ a, 2 * dotInt (n a) v = W * j a) (κ : α → ℤ) (k : ℕ) :
    Set.MapsTo (cubicalCellEquiv (isometry (Equiv.refl ι) 1 v) (Equiv.refl ι) 1 (unitStep ι) k)
      (frameCell n A W κ k) (frameCell n A W (κ + j) k) := by
  intro c hc a
  refine mapsTo_slabCells (σ := Equiv.refl ι) (s := 1) (v := v) (w := n a) (w' := n a)
    (fun i ↦ by simp) _ _ k ?_
  have hca := hc a
  dsimp only at hca ⊢
  convert hca using 2 <;> simp only [Pi.add_apply] <;> linarith [hv a]

end Cutting

/-! ### Torus maps and torus fields -/

section Torus

variable {ι : Type*} [LinearOrder ι] (Γ : AddSubgroup (ι → ℤ))

/-- The unit steps of the torus `ℤⁱ ⧸ Γ`. -/
def torusStep : ι → (ι → ℤ) ⧸ Γ := fun i ↦ ((Pi.single i 1 : ι → ℤ) : (ι → ℤ) ⧸ Γ)

/-- **The torus map** of an affine signed permutation whose linear part preserves `Γ`. -/
def torusMap (g : AffineSignedPerm ι) (hg : ∀ γ ∈ Γ, g.right • γ ∈ Γ) :
    (ι → ℤ) ⧸ Γ → (ι → ℤ) ⧸ Γ :=
  Quotient.map' (g • ·) fun a b hab ↦ by
    have hab' : -a + b ∈ Γ := QuotientAddGroup.leftRel_apply.1 hab
    refine QuotientAddGroup.leftRel_apply.2 ?_
    have : -(g • a) + g • b = g.right • (-a + b) := by
      simp only [AffineSignedPerm.smul_def, smul_add, smul_neg]
      abel
    rw [this]
    exact hg _ hab'

omit [LinearOrder ι] in
theorem torusMap_mk (g : AffineSignedPerm ι) (hg : ∀ γ ∈ Γ, g.right • γ ∈ Γ) (x : ι → ℤ) :
    torusMap Γ g hg x = ((g • x : ι → ℤ) : (ι → ℤ) ⧸ Γ) :=
  rfl

/-- **The oriented pullback of torus fields** by an affine signed permutation preserving `Γ`. -/
noncomputable def torusPull (g : AffineSignedPerm ι) (hg : ∀ γ ∈ Γ, g.right • γ ∈ Γ) (k : ℕ)
    (u : CubicalCell ((ι → ℤ) ⧸ Γ) ι k → ℝ) : CubicalCell ((ι → ℤ) ⧸ Γ) ι k → ℝ :=
  pullback (R := ℝ) (torusMap Γ g hg) (dirs g) (signs g) (torusStep Γ) k u

omit [LinearOrder ι] in
theorem periodicExtension_injective {X Y : Type*} {p : X → Y} (hp : Surjective p) (k : ℕ) :
    Injective (periodicExtension (ι := ι) p k) := by
  intro u u' h
  funext c
  obtain ⟨x, hx⟩ := hp c.site
  have := congrFun h ⟨x, c.dirs⟩
  simp only [periodicExtension_apply, hx] at this
  exact this

/-- **The torus pullback is the pullback of periodic fields.** -/
theorem periodicExtension_torusPull (g : AffineSignedPerm ι) (hg : ∀ γ ∈ Γ, g.right • γ ∈ Γ)
    (k : ℕ) (u : CubicalCell ((ι → ℤ) ⧸ Γ) ι k → ℝ) :
    periodicExtension (QuotientAddGroup.mk (s := Γ)) k (torusPull Γ g hg k u) =
      fieldPull g k (periodicExtension QuotientAddGroup.mk k u) := by
  have hp : ∀ (x : ι → ℤ) (i : ι), ((x + unitStep ι i : ι → ℤ) : (ι → ℤ) ⧸ Γ) =
      (x : (ι → ℤ) ⧸ Γ) + torusStep Γ i := fun x i ↦ by
    rw [QuotientAddGroup.mk_add]
    rfl
  have hpg : ∀ x : ι → ℤ, ((isometry (dirs g) (signs g) (translationPart g) x : ι → ℤ) :
      (ι → ℤ) ⧸ Γ) = torusMap Γ g hg x := fun x ↦ by
    rw [torusMap_mk, smul_eq_isometry]
  exact (pullback_periodicExtension hp hpg u).symm

theorem torusPull_congr {g g' : AffineSignedPerm ι} (h : g = g') (hg : ∀ γ ∈ Γ, g.right • γ ∈ Γ)
    (hg' : ∀ γ ∈ Γ, g'.right • γ ∈ Γ) (k : ℕ) : torusPull Γ g hg k = torusPull Γ g' hg' k := by
  subst h
  rfl

/-- **The torus pullback is a right action.** -/
theorem torusPull_mul (g h : AffineSignedPerm ι) (hg : ∀ γ ∈ Γ, g.right • γ ∈ Γ)
    (hh : ∀ γ ∈ Γ, h.right • γ ∈ Γ) (hgh : ∀ γ ∈ Γ, (g * h).right • γ ∈ Γ) (k : ℕ)
    (u : CubicalCell ((ι → ℤ) ⧸ Γ) ι k → ℝ) :
    torusPull Γ (g * h) hgh k u = torusPull Γ h hh k (torusPull Γ g hg k u) := by
  refine periodicExtension_injective QuotientAddGroup.mk_surjective k ?_
  rw [periodicExtension_torusPull, periodicExtension_torusPull, periodicExtension_torusPull,
    fieldPull_mul]

/-- The cell map of a translation. -/
theorem cellEquiv_of_right_eq_one {t : AffineSignedPerm ι} (ht : t.right = 1) (k : ℕ)
    (c : CubicalCell (ι → ℤ) ι k) : cellEquiv t k c = ⟨c.site + translationPart t, c.dirs⟩ := by
  rw [eq_translation_of_right_eq_one ht]
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · simp [cellEquiv, cubicalCellEquiv_apply, isometry_refl_one,
      show (1 : ℤˣ) ≠ -1 by decide]
  · simp [cellEquiv, cubicalCellEquiv_apply, Set.powersetCard.val_map]

/-- **The periods act trivially on torus fields.** -/
theorem torusPull_of_mem_periodSubgroup {t : AffineSignedPerm ι} (ht : t ∈ periodSubgroup Γ)
    (hg : ∀ γ ∈ Γ, t.right • γ ∈ Γ) (k : ℕ) (u : CubicalCell ((ι → ℤ) ⧸ Γ) ι k → ℝ) :
    torusPull Γ t hg k u = u := by
  refine periodicExtension_injective QuotientAddGroup.mk_surjective k ?_
  rw [periodicExtension_torusPull]
  funext c
  rw [fieldPull_apply, cellEquiv_of_right_eq_one ht.1, eq_translation_of_right_eq_one ht.1,
    dirs_translation, signs_translation, show (1 : ι → ℤˣ) = fun _ ↦ 1 from rfl,
    orientation_refl_one, one_mul]
  simp only [periodicExtension_apply, translationPart_translation]
  rw [← translationPart_translation (translationPart t), ← eq_translation_of_right_eq_one ht.1,
    QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 ht.2, add_zero]

theorem continuous_torusPull (g : AffineSignedPerm ι) (hg : ∀ γ ∈ Γ, g.right • γ ∈ Γ) (k : ℕ) :
    Continuous (torusPull Γ g hg k) := by
  refine continuous_pi fun c ↦ ?_
  simp only [torusPull, pullback_apply]
  exact continuous_const.mul (continuous_apply _)

theorem measurable_torusPull (g : AffineSignedPerm ι) (hg : ∀ γ ∈ Γ, g.right • γ ∈ Γ) (k : ℕ) :
    Measurable (torusPull Γ g hg k) := by
  refine measurable_pi_iff.2 fun c ↦ ?_
  simp only [torusPull, pullback_apply]
  exact measurable_const.mul (measurable_pi_apply _)

end Torus

end CubicalCochain

namespace AffineSignedPerm

/-! ### The wall group modulo the periods -/

section TorusWallGroup

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] (n : α → ι → ℤ) (A : α → ℤ) (W : ℤ)
  (p : α → ℤ)

/-- **The wall group modulo the periods** of the rectangular torus with height periods `p`. -/
abbrev torusWallGroup :=
  ↥(wallGroup n A W) ⧸ (periodSubgroup (frameLattice n p)).subgroupOf (wallGroup n A W)

variable {n A W p}

/-- **The action of the wall group modulo the periods on torus fields**, a right action. -/
noncomputable def torusAct (k : ℕ) (q : torusWallGroup n A W p)
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ :=
  Quotient.lift (fun g : wallGroup n A W ↦
      torusPull (frameLattice n p) g.1 (fun _ hγ ↦ smul_mem_frameLattice g.2 hγ) k)
    (by
      intro a b hab
      have hab' : a⁻¹ * b ∈ (periodSubgroup (frameLattice n p)).subgroupOf (wallGroup n A W) :=
        QuotientGroup.leftRel_apply.1 hab
      rw [Subgroup.mem_subgroupOf] at hab'
      funext u
      have hb : (b : AffineSignedPerm ι) = a * (a⁻¹ * b : wallGroup n A W) := by simp
      rw [torusPull_congr _ hb _ (fun _ hγ ↦ smul_mem_frameLattice (a * (a⁻¹ * b)).2 hγ),
        torusPull_mul _ a _ (fun _ hγ ↦ smul_mem_frameLattice a.2 hγ)
          (fun _ hγ ↦ smul_mem_frameLattice (a⁻¹ * b).2 hγ),
        torusPull_of_mem_periodSubgroup _ hab']) q u

theorem torusAct_mk (k : ℕ) (g : wallGroup n A W) :
    torusAct (p := p) k (QuotientGroup.mk g) =
      torusPull (frameLattice n p) g.1 (fun _ hγ ↦ smul_mem_frameLattice g.2 hγ) k :=
  rfl

/-- **The action is a right action.** -/
theorem torusAct_mul (k : ℕ) (q q' : torusWallGroup n A W p)
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    torusAct k q (torusAct k q' u) = torusAct k (q' * q) u := by
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction q' using QuotientGroup.induction_on with | H g' => ?_
  rw [← QuotientGroup.mk_mul, torusAct_mk, torusAct_mk, torusAct_mk]
  exact (torusPull_mul _ g'.1 g.1 _ _ _ k u).symm

theorem continuous_torusAct (k : ℕ) (q : torusWallGroup n A W p) :
    Continuous (torusAct (p := p) k q) := by
  induction q using QuotientGroup.induction_on with | H g => ?_
  rw [torusAct_mk]
  exact continuous_torusPull _ _ _ k

theorem measurable_torusAct (k : ℕ) (q : torusWallGroup n A W p) :
    Measurable (torusAct (p := p) k q) := by
  induction q using QuotientGroup.induction_on with | H g => ?_
  rw [torusAct_mk]
  exact measurable_torusPull _ _ _ k

end TorusWallGroup

/-! ### The cells of the torus -/

section Cells

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}

omit [LinearOrder ι] in
/-- **A wall element determines its signs and translation indices**, for a frame of nonzero
normals and a nonzero width. -/
theorem _root_.CubicalCochain.IsWallElement.eq_data (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : W ≠ 0)
    {σ : ι ≃ ι} {s : ι → ℤˣ} {v : ι → ℤ} {ε ε' : α → ℤˣ} {lam lam' : α → ℤ}
    (h : IsWallElement n A W σ s v ε lam) (h' : IsWallElement n A W σ s v ε' lam') :
    ε = ε' ∧ lam = lam' := by
  have hε : ε = ε' := funext fun a ↦ by
    obtain ⟨i, hi⟩ := hn a
    have e := (h.isFrameIsometry a i).symm.trans (h'.isFrameIsometry a i)
    exact Units.ext (mul_right_cancel₀ hi e)
  subst hε
  refine ⟨rfl, funext fun a ↦ ?_⟩
  have e := (h.height a).symm.trans (h'.height a)
  exact mul_left_cancel₀ hW (by linarith)

/-- **The open cell containing the image of the base cell** `0`, through the layer indices of the
wall element. -/
noncomputable def layerIndex (g : wallGroup n A W) : α → ℤ :=
  fun a ↦ layerImage ((mem_wallGroup_iff.1 g.2).choose a)
    ((mem_wallGroup_iff.1 g.2).choose_spec.choose a) 0

theorem layerIndex_eq (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : W ≠ 0) (g : wallGroup n A W)
    {ε : α → ℤˣ} {lam : α → ℤ}
    (h : IsWallElement n A W (dirs g.1) (signs g.1) (translationPart g.1) ε lam) :
    layerIndex g = fun a ↦ layerImage (ε a) (lam a) 0 := by
  obtain ⟨h1, h2⟩ := ((mem_wallGroup_iff.1 g.2).choose_spec.choose_spec).eq_data hn hW h
  funext a
  unfold layerIndex
  rw [h2, h1]

theorem layerImage_add_two_mul (e : ℤˣ) (l j κ : ℤ) :
    layerImage e (l + 2 * j) κ = layerImage e l κ + 2 * j := by
  unfold layerImage
  split_ifs <;> ring

/-- **A period translation on the left moves the layer indices** by the doubled heights over the
width. -/
theorem layerIndex_translation_mul (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : W ≠ 0)
    (g : wallGroup n A W) {v : ι → ℤ} {j : α → ℤ} (hv : ∀ a, dotInt (n a) v = W * j a)
    (hmem : translation v * g.1 ∈ wallGroup n A W) :
    layerIndex ⟨translation v * g.1, hmem⟩ = layerIndex g + fun a ↦ 2 * j a := by
  obtain ⟨ε, lam, hg⟩ := g.2
  have hc := (isWallElement_translate (A := A) hv).comp hg
  have e1 : (dirs g.1).trans (Equiv.refl ι) = dirs (translation v * g.1) := by
    rw [dirs_mul]
    rfl
  have e2 : (fun i ↦ signs g.1 i * (1 : ι → ℤˣ) (dirs g.1 i)) =
      signs (translation v * g.1) := by
    rw [signs_mul, signs_translation]
  have e3 : signedPerm (Equiv.refl ι) 1 (translationPart g.1) + v =
      translationPart (translation v * g.1) := by
    rw [translationPart_mul', dirs_translation, signs_translation, translationPart_translation]
  rw [e1, e2, e3] at hc
  rw [layerIndex_eq hn hW _ hc, layerIndex_eq hn hW g hg]
  funext a
  simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply, one_mul, Units.val_one]
  rw [layerImage_add_two_mul]

end Cells

section CellEquiv

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] [Fintype α] [DecidableEq α]
  {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ} {p : α → ℤ} {c : α → ℕ}

/-- The cell index modulo the periods. -/
noncomputable def cellIndexMod (c : α → ℕ) (g : wallGroup n A W) : ∀ a, ZMod (2 * c a) :=
  fun a ↦ (layerIndex g a : ZMod (2 * c a))

omit [Fintype α] [DecidableEq α] in
theorem cellIndexMod_mul_of_mem (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : W ≠ 0)
    (hp : ∀ a, p a = W * c a) (g t : wallGroup n A W)
    (ht : t ∈ (periodSubgroup (frameLattice n p)).subgroupOf (wallGroup n A W)) :
    cellIndexMod c (g * t) = cellIndexMod c g := by
  rw [Subgroup.mem_subgroupOf] at ht
  have hγ := smul_mem_frameLattice (p := p) g.2 ht.2
  have hj : ∀ a, ∃ j, dotInt (n a) (g.1.right • translationPart t.1) = W * (c a * j) :=
    fun a ↦ by
      obtain ⟨j, hj⟩ := hγ a
      exact ⟨j, by rw [hj, hp a]; ring⟩
  choose j hj using hj
  have hgt : ((g * t : wallGroup n A W) : AffineSignedPerm ι) =
      translation (g.1.right • translationPart t.1) * g.1 := by
    rw [Subgroup.coe_mul, eq_translation_of_right_eq_one ht.1, mul_translation,
      translationPart_translation]
  have hmem : translation (g.1.right • translationPart t.1) * g.1 ∈ wallGroup n A W :=
    hgt ▸ (g * t).2
  have e : layerIndex (g * t) = layerIndex ⟨_, hmem⟩ := by
    congr 1
    exact Subtype.ext hgt
  change (fun a ↦ ((layerIndex (g * t) a : ℤ) : ZMod (2 * c a))) =
    fun a ↦ ((layerIndex g a : ℤ) : ZMod (2 * c a))
  rw [e, layerIndex_translation_mul hn hW g hj hmem]
  funext a
  simp only [Pi.add_apply, Int.cast_add]
  have h0 : ((2 * ((c a : ℤ) * j a) : ℤ) : ZMod (2 * c a)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨j a, by push_cast; ring⟩
  rw [h0, add_zero]

/-- The cell index modulo the periods, on the wall group modulo the periods. -/
noncomputable def torusCellIndex (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : W ≠ 0)
    (hp : ∀ a, p a = W * c a) : torusWallGroup n A W p → ∀ a, ZMod (2 * c a) :=
  Quotient.lift (cellIndexMod c) fun a b hab ↦ by
    have hab' := QuotientGroup.leftRel_apply.1 hab
    have : b = a * (a⁻¹ * b) := by group
    rw [this, cellIndexMod_mul_of_mem hn hW hp a _ hab']

omit [Fintype α] [DecidableEq α] in
theorem torusCellIndex_mk (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : W ≠ 0) (hp : ∀ a, p a = W * c a)
    (g : wallGroup n A W) :
    torusCellIndex hn hW hp (QuotientGroup.mk g) = cellIndexMod c g :=
  rfl

omit [Fintype α] in
/-- **The wall group modulo the periods acts simply transitively on the cells of the torus**: the
cell index of the image of the base cell is a bijection onto the layer indices modulo the
`2 c a` layers of each period. Hypotheses: the frame separates points and has nonzero normals,
`W > 0`, `p a = W c a` with `c a > 0` (carrying), the periods contain vectors of heights `p a` in
one frame direction and `0` in the others (a rectangular torus), and every sign vector with even
translation indices is realised (the normal form, `exists_isWallElement_diagFrame`). -/
theorem bijective_torusCellIndex [Finite α]
    (hsep : ∀ x y : ι → ℤ, (∀ a, dotInt (n a) x = dotInt (n a) y) → x = y)
    (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : 0 < W) (hc : ∀ a, 0 < c a) (hp : ∀ a, p a = W * c a)
    (hgen : ∀ a, ∃ γ ∈ frameLattice n p, ∀ b, dotInt (n b) γ = if b = a then p a else 0)
    (hex : ∀ (ε : α → ℤˣ) (lam : α → ℤ), (∀ a, Even (lam a)) →
      ∃ g : AffineSignedPerm ι, IsWallElement n A W (dirs g) (signs g) (translationPart g) ε lam) :
    Bijective (torusCellIndex (A := A) hn hW.ne' hp) := by
  have hW' := hW.ne'
  have : ∀ a, NeZero (2 * c a) := fun a ↦ ⟨by have := hc a; omega⟩
  have := Fintype.ofFinite α
  constructor
  · intro q q' hqq
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q'
    rw [torusCellIndex_mk, torusCellIndex_mk] at hqq
    -- the difference of the layer indices is a multiple of `2 c`
    have hz : ∀ x, ∃ z, layerIndex b x - layerIndex a x = 2 * c x * z := fun x ↦ by
      have := congrFun hqq x
      simp only [cellIndexMod] at this
      have h' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
      push_cast at h'
      exact h'
    choose z hz using hz
    choose γ hγ hγh using hgen
    set v : ι → ℤ := ∑ x, z x • γ x with hv
    have hvmem : v ∈ frameLattice n p :=
      AddSubgroup.sum_mem _ fun x _ ↦ AddSubgroup.zsmul_mem _ (hγ x) _
    have hvh : ∀ y, dotInt (n y) v = W * (c y * z y) := fun y ↦ by
      have hlin : ∀ (S : Finset α) (f : α → ι → ℤ),
          dotInt (n y) (∑ x ∈ S, f x) = ∑ x ∈ S, dotInt (n y) (f x) := fun S f ↦ by
        induction S using Finset.induction_on with
        | empty => simp [dotInt]
        | insert x S hx ih => rw [sum_insert hx, sum_insert hx, dotInt_add_right, ih]
      rw [hv, hlin]
      have : ∀ x, dotInt (n y) (z x • γ x) = z x * (if y = x then p x else 0) := fun x ↦ by
        rw [← hγh x y]
        simp [dotInt, mul_sum, mul_left_comm]
      simp only [this, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, hp y]
      ring
    have hτ : translation v ∈ wallGroup n A W :=
      periodSubgroup_le_wallGroup hp (translation_mem_periodSubgroup hvmem)
    have hmem : translation v * a.1 ∈ wallGroup n A W := (wallGroup n A W).mul_mem hτ a.2
    have hli := layerIndex_translation_mul hn hW' a hvh hmem
    -- the two wall elements agree on the base cell index, hence are equal
    obtain ⟨ε, lam, ha⟩ := hmem
    obtain ⟨ε', lam', hb⟩ := b.2
    rw [layerIndex_eq hn hW' _ ha] at hli
    have hb' := layerIndex_eq hn hW' b hb
    obtain ⟨hσ, hs, hvv⟩ := ha.eq_of_layerImage_eq hsep hb 0 fun x ↦ by
      have e1 := congrFun hli x
      have e2 := congrFun hb' x
      simp only [Pi.zero_apply, Pi.add_apply] at e1 e2 ⊢
      rw [e1, ← e2]
      linarith [hz x]
    have heq : translation v * a.1 = b.1 := by
      rw [← ofIsometry_dirs_signs (translation v * a.1), ← ofIsometry_dirs_signs b.1, hσ, hs,
        hvv]
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← heq, ← mul_assoc,
      mul_translation, mul_assoc, inv_mul_cancel, mul_one]
    exact translation_mem_periodSubgroup (smul_mem_frameLattice (a⁻¹).2 hvmem)
  · intro κ
    choose e l hl hel using fun a ↦ exists_layerImage_eq 0 ((κ a).val : ℤ)
    obtain ⟨g, hg⟩ := hex e l hl
    refine ⟨QuotientGroup.mk ⟨g, mem_wallGroup_iff.2 ⟨e, l, hg⟩⟩, ?_⟩
    rw [torusCellIndex_mk]
    funext a
    simp only [cellIndexMod, layerIndex_eq hn hW' ⟨g, mem_wallGroup_iff.2 ⟨e, l, hg⟩⟩ hg, hel]
    simp

/-- **The cells of the torus**: the wall group modulo the periods is in bijection with the layer
indices modulo the periods. -/
noncomputable def torusCellEquiv
    (hsep : ∀ x y : ι → ℤ, (∀ a, dotInt (n a) x = dotInt (n a) y) → x = y)
    (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : 0 < W) (hc : ∀ a, 0 < c a) (hp : ∀ a, p a = W * c a)
    (hgen : ∀ a, ∃ γ ∈ frameLattice n p, ∀ b, dotInt (n b) γ = if b = a then p a else 0)
    (hex : ∀ (ε : α → ℤˣ) (lam : α → ℤ), (∀ a, Even (lam a)) →
      ∃ g : AffineSignedPerm ι, IsWallElement n A W (dirs g) (signs g) (translationPart g) ε lam) :
    torusWallGroup n A W p ≃ ∀ a, ZMod (2 * c a) :=
  Equiv.ofBijective _ (bijective_torusCellIndex hsep hn hW hc hp hgen hex)

/-- **The number of cells of the torus** is `∏ₐ 2 c a`, the product of the numbers of layers per
period. -/
theorem nat_card_torusWallGroup
    (hsep : ∀ x y : ι → ℤ, (∀ a, dotInt (n a) x = dotInt (n a) y) → x = y)
    (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : 0 < W) (hc : ∀ a, 0 < c a) (hp : ∀ a, p a = W * c a)
    (hgen : ∀ a, ∃ γ ∈ frameLattice n p, ∀ b, dotInt (n b) γ = if b = a then p a else 0)
    (hex : ∀ (ε : α → ℤˣ) (lam : α → ℤ), (∀ a, Even (lam a)) →
      ∃ g : AffineSignedPerm ι, IsWallElement n A W (dirs g) (signs g) (translationPart g) ε lam) :
    Nat.card (torusWallGroup n A W p) = ∏ a, 2 * c a := by
  have : ∀ a, NeZero (2 * c a) := fun a ↦ ⟨by have := hc a; omega⟩
  rw [Nat.card_congr (torusCellEquiv hsep hn hW hc hp hgen hex), Nat.card_pi]
  simp

omit [Fintype α] in
theorem finite_torusWallGroup [Finite α]
    (hsep : ∀ x y : ι → ℤ, (∀ a, dotInt (n a) x = dotInt (n a) y) → x = y)
    (hn : ∀ a, ∃ i, n a i ≠ 0) (hW : 0 < W) (hc : ∀ a, 0 < c a) (hp : ∀ a, p a = W * c a)
    (hgen : ∀ a, ∃ γ ∈ frameLattice n p, ∀ b, dotInt (n b) γ = if b = a then p a else 0)
    (hex : ∀ (ε : α → ℤˣ) (lam : α → ℤ), (∀ a, Even (lam a)) →
      ∃ g : AffineSignedPerm ι, IsWallElement n A W (dirs g) (signs g) (translationPart g) ε lam) :
    Finite (torusWallGroup n A W p) := by
  have : ∀ a, NeZero (2 * c a) := fun a ↦ ⟨by have := hc a; omega⟩
  have := Fintype.ofFinite α
  exact Finite.of_equiv _ (torusCellEquiv hsep hn hW hc hp hgen hex).symm

end CellEquiv

end AffineSignedPerm

namespace CubicalCochain

/-! ### Folds on the torus -/

section Fold

open RandomField

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}
  {p : α → ℤ}

/-- The restriction of a field on `ℤⁱ` to the torus, read at the representatives
`Quotient.out`. -/
noncomputable def torusRestrict (Γ : AddSubgroup (ι → ℤ)) (k : ℕ)
    (F : CubicalCell (ι → ℤ) ι k → ℝ) : CubicalCell ((ι → ℤ) ⧸ Γ) ι k → ℝ :=
  fun c ↦ F ⟨Quotient.out c.site, c.dirs⟩

omit [LinearOrder ι] [Fintype ι] in
theorem torusRestrict_periodicExtension (Γ : AddSubgroup (ι → ℤ)) (k : ℕ)
    (u : CubicalCell ((ι → ℤ) ⧸ Γ) ι k → ℝ) :
    torusRestrict Γ k (periodicExtension QuotientAddGroup.mk k u) = u := by
  funext c
  simp only [torusRestrict, periodicExtension_apply]
  congr 2
  exact Quotient.out_eq c.site

omit [LinearOrder ι] [Fintype ι] in
theorem continuous_torusRestrict (Γ : AddSubgroup (ι → ℤ)) (k : ℕ) :
    Continuous (torusRestrict Γ k) :=
  continuous_pi fun _ ↦ continuous_apply _

omit [LinearOrder ι] [Fintype ι] in
theorem measurable_torusRestrict (Γ : AddSubgroup (ι → ℤ)) (k : ℕ) :
    Measurable (torusRestrict Γ k) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

/-- **The folded copies on the infinite lattice**: `F ↦` the periodic extension of the torus image
of the restriction of `F`. On periodic fields this is the pullback by any representative. -/
noncomputable def foldMap (k : ℕ) (q : torusWallGroup n A W p)
    (F : CubicalCell (ι → ℤ) ι k → ℝ) : CubicalCell (ι → ℤ) ι k → ℝ :=
  periodicExtension QuotientAddGroup.mk k (torusAct k q (torusRestrict (frameLattice n p) k F))

theorem foldMap_periodicExtension (k : ℕ) (q : torusWallGroup n A W p)
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    foldMap k q (periodicExtension QuotientAddGroup.mk k u) =
      periodicExtension QuotientAddGroup.mk k (torusAct k q u) := by
  rw [foldMap, torusRestrict_periodicExtension]

/-- On periodic fields the folded copy is the oriented pullback by a representative. -/
theorem foldMap_mk_periodicExtension (k : ℕ) (g : wallGroup n A W)
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    foldMap (p := p) k (QuotientGroup.mk g) (periodicExtension QuotientAddGroup.mk k u) =
      fieldPull g.1 k (periodicExtension QuotientAddGroup.mk k u) := by
  rw [foldMap_periodicExtension, torusAct_mk, periodicExtension_torusPull]

theorem foldMap_foldMap (k : ℕ) (q q' : torusWallGroup n A W p)
    (F : CubicalCell (ι → ℤ) ι k → ℝ) : foldMap k q (foldMap k q' F) = foldMap k (q' * q) F := by
  rw [foldMap, foldMap, torusRestrict_periodicExtension, torusAct_mul]
  rfl

theorem continuous_foldMap (k : ℕ) (q : torusWallGroup n A W p) :
    Continuous (foldMap (p := p) k q) :=
  (continuous_periodicExtension _ k).comp
    ((continuous_torusAct k q).comp (continuous_torusRestrict _ k))

theorem measurable_foldMap (k : ℕ) (q : torusWallGroup n A W p) :
    Measurable (foldMap (p := p) k q) :=
  (measurable_periodicExtension _ k).comp
    ((measurable_torusAct k q).comp (measurable_torusRestrict _ k))

/-- **The folded copies preserve the periodic extension of an invariant torus law.** -/
theorem measurePreserving_foldMap (k : ℕ) (q : torusWallGroup n A W p)
    {μ : Measure (CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ)}
    (h : MeasurePreserving (torusAct k q) μ μ) :
    MeasurePreserving (foldMap k q) (μ.map (periodicExtension QuotientAddGroup.mk k))
      (μ.map (periodicExtension QuotientAddGroup.mk k)) := by
  have hm := measurable_periodicExtension (QuotientAddGroup.mk (s := frameLattice n p)) k
    (ι := ι)
  refine ⟨measurable_foldMap k q, ?_⟩
  rw [Measure.map_map (measurable_foldMap k q) hm]
  have : foldMap k q ∘ periodicExtension QuotientAddGroup.mk k =
      periodicExtension QuotientAddGroup.mk k ∘ torusAct k q := by
    funext u
    exact foldMap_periodicExtension k q u
  rw [this, ← Measure.map_map hm h.measurable, h.map_eq]

/-- **The folded array as a torus functional**: `O_𝔡(u) = ∑_{[g]} O (g* ũ)`, the sum over the wall
group modulo the periods (one term for each cell of the torus). -/
noncomputable def torusFold (A : α → ℤ) (W : ℤ) [Fintype (torusWallGroup n A W p)] (k : ℕ)
    (O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ)
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) : ℝ :=
  ∑ q : torusWallGroup n A W p, O (periodicExtension QuotientAddGroup.mk k (torusAct k q u))

variable [Fintype (torusWallGroup n A W p)]

theorem sum_foldMap_periodicExtension (k : ℕ) (O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ)
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    ∑ q : torusWallGroup n A W p,
      O (foldMap k q (periodicExtension QuotientAddGroup.mk k u)) = torusFold A W k O u := by
  simp only [foldMap_periodicExtension, torusFold]

/-- **The folded array is invariant under the wall group.** -/
theorem torusFold_torusAct (k : ℕ) (O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ)
    (q : torusWallGroup n A W p) (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    torusFold A W k O (torusAct k q u) = torusFold A W k O u := by
  unfold torusFold
  exact fold_act (O := fun u ↦ O (periodicExtension QuotientAddGroup.mk k u))
    (fun g h x ↦ torusAct_mul k g h x) q u

/-- **The folded array is bounded** by the number of cells times the bound of `O`. -/
theorem abs_torusFold_le (k : ℕ) {O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ} {C : ℝ}
    (hO : ∀ x, |O x| ≤ C) (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    |torusFold A W k O u| ≤ Fintype.card (torusWallGroup n A W p) * C := by
  unfold torusFold
  exact abs_fold_le (act := fun (q : torusWallGroup n A W p) u ↦ torusAct k q u)
    (O := fun u ↦ O (periodicExtension QuotientAddGroup.mk k u)) (fun _ ↦ hO _) u

/-- **The fold hypothesis of the normalized comparison**: the folded source is invariant under
every folded copy, on every field. -/
theorem sum_foldMap_foldMap (k : ℕ) (O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ)
    (j : torusWallGroup n A W p) (F : CubicalCell (ι → ℤ) ι k → ℝ) :
    ∑ l : torusWallGroup n A W p, O (foldMap k l (foldMap k j F)) =
      ∑ l : torusWallGroup n A W p, O (foldMap k l F) := by
  simp only [foldMap_foldMap]
  exact Fintype.sum_equiv (Equiv.mulLeft j) _ _ fun _ ↦ rfl

/-- **[M] Proposition 10.1, normalized comparison, with the folded array of a rectangular torus.**
The adapted law is the periodic extension of a torus law invariant under the wall group, and the
folded copies are those of `foldMap`; the fold hypothesis is `sum_foldMap_foldMap` and the wall
invariance `measurePreserving_foldMap`. -/
theorem integral_le_integral_tilted_add_log_div_foldMap (k : ℕ)
    {μC : Measure (CubicalCell (ι → ℤ) ι k → ℝ)} [IsProbabilityMeasure μC]
    {μ : Measure (CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ)} [IsProbabilityMeasure μ]
    (hμ : ∀ q : torusWallGroup n A W p, MeasurePreserving (torusAct k q) μ μ)
    {O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ} (hO : Measurable O) {C : ℝ} (hC : ∀ x, |O x| ≤ C)
    {τ : torusWallGroup n A W p → (CubicalCell (ι → ℤ) ι k → ℝ) → CubicalCell (ι → ℤ) ι k → ℝ}
    (hτ : ∀ j, MeasurePreserving (τ j) μC μC) {t : ℝ} (ht : 0 < t) {ρ : ℝ} (hρ : 0 < ρ)
    (hchess : ∫ x, Real.exp (t * ∑ j, O (τ j x)) ∂μC ≤
      ρ * ∫ x, Real.exp (t * ∑ j : torusWallGroup n A W p, O (foldMap k j x)) ∂(μ.map
        (periodicExtension QuotientAddGroup.mk k))) :
    ∫ x, O x ∂μC ≤
      ∫ x, O x ∂((μ.map (periodicExtension QuotientAddGroup.mk k)).tilted
        fun x ↦ t * ∑ j : torusWallGroup n A W p, O (foldMap k j x)) +
        Real.log ρ / (t * (Fintype.card (torusWallGroup n A W p) : ℝ)) := by
  exact integral_le_integral_tilted_add_log_div_of_card_eq hO hC hτ
    (fun j ↦ measurePreserving_foldMap k j (hμ j)) (sum_foldMap_foldMap k O) ht hρ hchess

end Fold

end CubicalCochain
