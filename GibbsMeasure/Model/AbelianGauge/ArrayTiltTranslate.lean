/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.ArrayTilt

/-!
# The array tilt under the translations of the lattice

A translation `τ_v` of `ℤⁱ` that is not a wall element moves the cell structure `(n, A, W)` to
`(n, A', W)`, `A' = A + 2 n·v` (the doubled origins move by the doubled heights of `v`):
conjugation by `τ_v` carries the wall group of the one into that of the other
(`translation_conj_mem_wallGroup`) and fixes the periods (`translation_conj_of_right_eq_one`), so
it induces a bijection of the wall groups modulo the periods (`torusConj`,
`bijective_torusConj`) intertwining the actions with the torus pullback by `τ_v`
(`torusAct_torusPull_translation`).

* `tiltTranslate v k cO`: the character expression with the exponents translated by `v`,
  `lift_tiltTranslate`: `(O ∘ τ_v*)` is the reading of `tiltTranslate v k cO`;
  `mapsTo_cellEquiv_translation_frameCell`: `τ_v` carries the open cells of `(n, A, W)` to those
  of `(n, A', W)` with the same indices.
* `lift_arrayTilt_torusPull_translation` (**the array tilt of a translated field**,
  [LP1, eq:slab-two-arrays] with the coarse offsets of §8.3): the whole-torus array tilt of `O`
  read on `τ_v* u` is the array tilt of the translated cell structure with the translated
  exponents, read on `u`: `V_{(n,A,W)}[O](τ_v* u) = V_{(n,A',W)}[O ∘ τ_v*](u)`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.1 (eq:slab-two-arrays), §8.3 (the coarse offsets of eq:diag-coarse-widths).
-/

@[expose] public section

noncomputable section

open Finset CubicalCochain AffineSignedPerm RandomField

namespace AffineSignedPerm

/-! ### Translations -/

section Translation

variable {ι : Type*}

@[simp]
theorem translation_zero : translation (0 : ι → ℤ) = 1 :=
  (eq_translation_of_right_eq_one (g := (1 : AffineSignedPerm ι)) rfl).symm

theorem translation_add (v w : ι → ℤ) :
    translation (v + w) = translation v * translation w := by
  have h : (translation v * translation w).right = 1 := by
    rw [SemidirectProduct.mul_right, translation_right, translation_right, one_mul]
  rw [eq_translation_of_right_eq_one h, translationPart_mul, translation_right, one_smul,
    translationPart_translation, translationPart_translation]

theorem translation_neg (v : ι → ℤ) : translation (-v) = (translation v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← translation_add, neg_add_cancel, translation_zero])

/-- **Conjugation by a translation**: `τ_v g τ_v⁻¹ = τ_{v - r v} g`, `r` the linear part of `g`. -/
theorem translation_mul_mul_inv (g : AffineSignedPerm ι) (v : ι → ℤ) :
    translation v * g * (translation v)⁻¹ = translation (v - g.right • v) * g := by
  rw [← translation_neg, mul_assoc, mul_translation, ← mul_assoc, ← translation_add, smul_neg,
    sub_eq_add_neg]

/-- **Translations commute with translations**: conjugation by `τ_v` fixes the translations. -/
theorem translation_conj_of_right_eq_one {t : AffineSignedPerm ι} (ht : t.right = 1)
    (v : ι → ℤ) : translation v * t * (translation v)⁻¹ = t := by
  rw [translation_mul_mul_inv, ht, one_smul, sub_self, translation_zero, one_mul]

theorem translation_right_smul_mem (Γ : AddSubgroup (ι → ℤ)) (v : ι → ℤ) :
    ∀ γ ∈ Γ, (translation v).right • γ ∈ Γ := fun γ hγ ↦ by
  rwa [translation_right, one_smul]

end Translation

section Wall

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {A A' : α → ℤ} {W : ℤ}
  {v : ι → ℤ}

/-- **Conjugation by a translation moves the walls**: `τ_v g τ_v⁻¹` is a wall element of the cell
structure with the doubled origins `A' = A + 2 n·v` whenever `g` is one of `(n, A, W)`, with the
same signs and translation indices. -/
theorem translation_conj_mem_wallGroup (hA : ∀ a, A' a = A a + 2 * dotInt (n a) v)
    {g : AffineSignedPerm ι} (hg : g ∈ wallGroup n A W) :
    translation v * g * (translation v)⁻¹ ∈ wallGroup n A' W := by
  obtain ⟨ε, lam, h⟩ := hg
  have hfr := isFrameIsometry_iff_dotInt.1 h.isFrameIsometry
  rw [translation_mul_mul_inv]
  have e1 : dirs (translation (v - g.right • v) * g) = dirs g := by
    rw [dirs_mul, dirs_translation, Equiv.trans_refl]
  have e2 : signs (translation (v - g.right • v) * g) = signs g := by
    rw [signs_mul, signs_translation]
    funext i
    simp
  have e3 : translationPart (translation (v - g.right • v) * g) =
      translationPart g + (v - g.right • v) := by
    rw [translationPart_mul, translationPart_translation, translation_right, one_smul, add_comm]
  refine ⟨ε, lam, ?_⟩
  rw [e1, e2, e3]
  refine ⟨h.isFrameIsometry, fun a ↦ ?_, h.even⟩
  rw [dotInt_add_right, dotInt_sub_right, right_smul_eq_signedPerm, hfr a v, hA a]
  linear_combination h.height a

variable (hA : ∀ a, A' a = A a + 2 * dotInt (n a) v)

/-- **Conjugation by a translation**, from the wall group of `(n, A, W)` to that of
`(n, A + 2 n·v, W)`. -/
def wallConj : wallGroup n A W →* wallGroup n A' W where
  toFun g := ⟨translation v * g * (translation v)⁻¹, translation_conj_mem_wallGroup hA g.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem coe_wallConj (g : wallGroup n A W) :
    (wallConj hA g : AffineSignedPerm ι) = translation v * g * (translation v)⁻¹ :=
  rfl

variable (p : α → ℤ)

/-- **Conjugation by a translation on the wall groups modulo the periods.** -/
def torusConj : torusWallGroup n A W p →* torusWallGroup n A' W p :=
  QuotientGroup.map _ _ (wallConj hA) fun t ht ↦ by
    rw [Subgroup.mem_subgroupOf] at ht
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, coe_wallConj,
      translation_conj_of_right_eq_one ht.1]
    exact ht

theorem torusConj_mk (g : wallGroup n A W) :
    torusConj hA p (QuotientGroup.mk g) = QuotientGroup.mk (wallConj hA g) :=
  rfl

/-- **Conjugation by a translation is a bijection of the wall groups modulo the periods**, with
inverse the conjugation by `τ_{-v}`. -/
theorem bijective_torusConj : Function.Bijective (torusConj (W := W) hA p) := by
  have hA' : ∀ a, A a = A' a + 2 * dotInt (n a) (-v) := fun a ↦ by
    rw [hA a, show dotInt (n a) (-v) = -dotInt (n a) v by simp [dotInt]]
    ring
  refine Function.bijective_iff_has_inverse.2 ⟨torusConj (W := W) hA' p, fun q ↦ ?_, fun q ↦ ?_⟩ <;>
    induction q using QuotientGroup.induction_on with | H g => ?_ <;>
    rw [torusConj_mk, torusConj_mk] <;>
    refine congrArg QuotientGroup.mk (Subtype.ext ?_) <;>
    rw [coe_wallConj, coe_wallConj, translation_neg] <;>
    group

end Wall

/-! ### Translated exponents -/

section Exponent

variable {ι : Type*} [LinearOrder ι]

/-- **A translation pulls fields back without signs**: `(τ_v* F)(c) = F(c + v)`. -/
theorem fieldPull_translation_apply {R : Type*} [CommRing R] (v : ι → ℤ) (k : ℕ)
    (F : CubicalCell (ι → ℤ) ι k → R) (c : CubicalCell (ι → ℤ) ι k) :
    fieldPull (translation v) k F c = F (cellEquiv (translation v) k c) := by
  rw [fieldPull_apply, dirs_translation, signs_translation,
    show (1 : ι → ℤˣ) = fun _ ↦ 1 from rfl, orientation_refl_one, one_mul]

/-- **The translated exponents**: the character expression `∑ a_β φ_{τ_v β}`, read on `F` as
`∑ a_β φ_β` read on `τ_v* F` (`lift_tiltTranslate`). -/
def tiltTranslate (v : ι → ℤ) (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)) :
    AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ) :=
  AddMonoidAlgebra.mapDomainAddEquiv ℂ (Finsupp.equivCongrLeft (cellEquiv (translation v) k)) cO

theorem coeff_tiltTranslate (v : ι → ℤ) (k : ℕ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)) :
    (tiltTranslate v k cO).coeff =
      Finsupp.equivMapDomain (Finsupp.equivCongrLeft (cellEquiv (translation v) k)) cO.coeff :=
  AddMonoidAlgebra.coeff_mapDomainAddEquiv _ _

theorem pairing_equivMapDomain_cellEquiv_translation (v : ι → ℤ) {k : ℕ}
    (β : CubicalCell (ι → ℤ) ι k →₀ ℝ) (F : CubicalCell (ι → ℤ) ι k → ℝ) :
    pairing (Finsupp.equivMapDomain (cellEquiv (translation v) k) β) F =
      pairing β (fieldPull (translation v) k F) := by
  simp only [pairing, Finsupp.sum_equivMapDomain, fieldPull_translation_apply]

/-- **The translated exponents read the translated field**: `(tiltTranslate v k cO)(F) =
cO(τ_v* F)`. -/
theorem lift_tiltTranslate (v : ι → ℤ) (k : ℕ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)) (F : CubicalCell (ι → ℤ) ι k → ℝ) :
    AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (tiltTranslate v k cO) F =
      AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO (fieldPull (translation v) k F) := by
  rw [lift_charMonoidHom_apply, lift_charMonoidHom_apply, coeff_tiltTranslate,
    Finsupp.sum_equivMapDomain]
  simp only [Finsupp.equivCongrLeft_apply, char_apply, pairing_equivMapDomain_cellEquiv_translation]

theorem mem_support_tiltTranslate {v : ι → ℤ} {k : ℕ}
    {cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)} {β : CubicalCell (ι → ℤ) ι k →₀ ℝ}
    (hβ : β ∈ (tiltTranslate v k cO).coeff.support) :
    ∃ β₀ ∈ cO.coeff.support, β = Finsupp.equivMapDomain (cellEquiv (translation v) k) β₀ := by
  rw [coeff_tiltTranslate, Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hβ
  refine ⟨_, Finsupp.mem_support_iff.2 hβ, ?_⟩
  rw [Finsupp.equivCongrLeft_symm, Finsupp.equivCongrLeft_apply,
    ← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl]

theorem mem_support_equivMapDomain_cellEquiv {v : ι → ℤ} {k : ℕ}
    {β : CubicalCell (ι → ℤ) ι k →₀ ℝ} {c : CubicalCell (ι → ℤ) ι k}
    (hc : c ∈ (Finsupp.equivMapDomain (cellEquiv (translation v) k) β).support) :
    ∃ c₀ ∈ β.support, c = cellEquiv (translation v) k c₀ :=
  ⟨_, Finsupp.mem_support_iff.2 (by rwa [Finsupp.mem_support_iff,
    Finsupp.equivMapDomain_apply] at hc), (Equiv.apply_symm_apply _ c).symm⟩

variable [Fintype ι] {α : Type*} {n : α → ι → ℤ} {A A' : α → ℤ} {W : ℤ} {v : ι → ℤ}

/-- **A translation carries the open cells of `(n, A, W)` to those of `(n, A + 2 n·v, W)`** with
the same indices. -/
theorem mapsTo_cellEquiv_translation_frameCell (hA : ∀ a, A' a = A a + 2 * dotInt (n a) v)
    (κ : α → ℤ) (k : ℕ) :
    Set.MapsTo (cellEquiv (translation v) k) (frameCell n A W κ k) (frameCell n A' W κ k) := by
  intro c hc a
  have h := mapsTo_slabCells (σ := Equiv.refl ι) (s := 1) (v := v) (w := n a) (w' := n a)
    (fun i ↦ by simp) (A' a + W * κ a) (A' a + W * (κ a + 1)) k
  have hc' : c ∈ slabCells (n a) (A' a + W * κ a - 2 * dotInt (n a) v)
      (A' a + W * (κ a + 1) - 2 * dotInt (n a) v) k := by
    convert hc a using 2 <;> rw [hA a] <;> ring
  have e : cellEquiv (translation v) k = cubicalCellEquiv (isometry (Equiv.refl ι) 1 v)
      (Equiv.refl ι) 1 (unitStep ι) k := by
    rw [cellEquiv, dirs_translation, signs_translation, translationPart_translation]
  rw [e]
  exact h hc'

end Exponent

/-! ### The array tilt of a translated field -/

section ArrayTilt

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {n : α → ι → ℤ} {A A' : α → ℤ} {W : ℤ}
  {p : α → ℤ} {v : ι → ℤ}

/-- **The torus pullback by a translation intertwines the actions** of the wall groups modulo the
periods of `(n, A, W)` and `(n, A + 2 n·v, W)`: `[g]* τ_v* = τ_v* [τ_v g τ_v⁻¹]*`. -/
theorem torusAct_torusPull_translation (hA : ∀ a, A' a = A a + 2 * dotInt (n a) v) (k : ℕ)
    (q : torusWallGroup n A W p) (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    torusAct k q (torusPull (frameLattice n p) (translation v)
        (translation_right_smul_mem _ v) k u) =
      torusPull (frameLattice n p) (translation v) (translation_right_smul_mem _ v) k
        (torusAct k (torusConj hA p q) u) := by
  induction q using QuotientGroup.induction_on with | H g => ?_
  rw [torusConj_mk, torusAct_mk, torusAct_mk]
  have hτg : ∀ γ ∈ frameLattice n p, (translation v * g.1).right • γ ∈ frameLattice n p :=
    fun γ hγ ↦ by
      rw [SemidirectProduct.mul_right, translation_right, one_mul]
      exact smul_mem_frameLattice g.2 hγ
  have hgτ : ∀ γ ∈ frameLattice n p, ((wallConj hA g).1 * translation v).right • γ ∈
      frameLattice n p := fun γ hγ ↦ by
    rw [SemidirectProduct.mul_right, translation_right, mul_one]
    exact smul_mem_frameLattice (wallConj hA g).2 hγ
  rw [← torusPull_mul _ _ _ _ _ hτg, ← torusPull_mul _ _ _ _ _ hgτ]
  refine congrFun (torusPull_congr _ ?_ _ _ k) u
  rw [coe_wallConj]
  group

variable [Fintype (torusWallGroup n A W p)] [Fintype (torusWallGroup n A' W p)]

/-- **The array tilt of a translated field** ([LP1, eq:slab-two-arrays]): the whole-torus array
tilt of `O` for the cell structure `(n, A, W)`, read on the torus field `τ_v* u`, is the array tilt
of `O ∘ τ_v*` for the translated cell structure `(n, A + 2 n·v, W)`, read on `u`. -/
theorem lift_arrayTilt_torusPull_translation (hA : ∀ a, A' a = A a + 2 * dotInt (n a) v)
    (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice n p) ι k → ℝ) :
    AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt n A W p k cO)
        (torusPull (frameLattice n p) (translation v) (translation_right_smul_mem _ v) k u) =
      AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt n A' W p k (tiltTranslate v k cO))
        u := by
  rw [lift_arrayTilt_apply, lift_arrayTilt_apply]
  refine Fintype.sum_bijective _ (bijective_torusConj (W := W) hA p) _ _ fun q ↦ ?_
  rw [torusAct_torusPull_translation hA, periodicExtension_torusPull, lift_tiltTranslate]

end ArrayTilt

end AffineSignedPerm
