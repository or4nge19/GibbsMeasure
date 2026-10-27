/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.FrameTorus
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.CharacterExpansion

/-!
# The whole-torus array tilt and its shifted differences

The tilt of [LP1, eq:slab-two-arrays, eq:slab-tilted-law] on a rectangular torus `ℤⁱ ⧸ Γ` carrying a
cell structure is the folded array `V = ∑_{[g]} O ∘ g*` of a trigonometric polynomial
`O = ∑_β a_β φ_β`, the sum over the wall group modulo the periods. As a character expression on
the torus cells it is `arrayTilt k cO = ∑_{[g]} ∑_β a_β φ_{β_g}` with the folded exponents
`β_g = foldExp k [g] β`, `⟨β_g, u⟩ = ⟨β, g* ũ⟩` (`pairing_foldExp`); read on a torus field it is
`torusFold` (`lift_arrayTilt_apply`, `lift_arrayTilt_eq_torusFold`).

The shifted differences of the array are bounded uniformly in the torus
([LP1, eq:diag-array-shift-size]): for a shift `ξ` bounded by `b` and supported in `T`,
`‖V^{[ξ]} - V‖₁ ≤ |T| |SignedPerm ι| (∑_β |a_β| |supp β|) (e^{L b} - 1)`, `L` a bound of the
`ℓ¹` sizes of the exponents (`l1Norm_shift_arrayTilt_sub_le`). Only the copies one of whose cells
lands in `T` change, and a torus cell is the image of a fixed cell under at most `|SignedPerm ι|`
copies: a class of the wall group modulo the periods is determined by its linear part and the
image of one cell (`eq_of_right_eq_of_torusCell_cellEquiv`,
`card_le_of_forall_torusCell_cellEquiv_eq`). No hypothesis on the support of `O` is needed.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.1 (eq:slab-two-arrays, eq:slab-tilted-law), §8.3 (eq:diag-array-shift,
  eq:diag-array-shift-size).
-/

@[expose] public section

noncomputable section

open Finset CubicalCochain AffineSignedPerm RandomField

namespace RandomField

/-- **A character expression read on a field**: `(∑ a_β φ_β)(F) = ∑ a_β e^{i⟨β, F⟩}`. -/
theorem lift_charMonoidHom_apply {S : Type*} (cV : AddMonoidAlgebra ℂ (S →₀ ℝ)) (F : S → ℝ) :
    AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cV F = cV.coeff.sum fun β b ↦ b * char β F := by
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum, BoundedContinuousFunction.coe_sum,
    Finset.sum_apply, Finsupp.sum]
  rfl

theorem pairing_finsetSum {S κ : Type*} (s : Finset κ) (β : κ → S →₀ ℝ) (F : S → ℝ) :
    pairing (∑ c ∈ s, β c) F = ∑ c ∈ s, pairing (β c) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, pairing_add_left, ih]

end RandomField

namespace CubicalCochain

/-- The orientation sign has absolute value one. -/
theorem abs_orientation {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι'] (σ : ι ≃ ι')
    (s : ι → ℤˣ) (I : Finset ι) : |orientation (R := ℝ) σ s I| = 1 := by
  have h := orientation_mul_orientation (R := ℝ) σ s I
  rw [← abs_mul_self, abs_mul] at h
  nlinarith [abs_nonneg (orientation (R := ℝ) σ s I)]

end CubicalCochain

namespace AffineSignedPerm

section ArrayTilt

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] {nf : α → ι → ℤ} {A : α → ℤ} {W : ℤ}
  {p : α → ℤ}

/-- **The folded exponent** of a copy `[g]` of the array: the torus cochain with
`⟨β_g, u⟩ = ⟨β, g* ũ⟩` (`pairing_foldExp`), read at the representative `g`. -/
def foldExp (k : ℕ) (q : torusWallGroup nf A W p) (β : CubicalCell (ι → ℤ) ι k →₀ ℝ) :
    CubicalCell ((ι → ℤ) ⧸ frameLattice nf p) ι k →₀ ℝ :=
  ∑ c ∈ β.support, Finsupp.single (torusCell QuotientAddGroup.mk k (cellEquiv q.out.1 k c))
    (orientation (dirs q.out.1) (signs q.out.1) (c.dirs : Finset ι) * β c)

theorem pairing_foldExp_eq_sum (k : ℕ) (q : torusWallGroup nf A W p)
    (β : CubicalCell (ι → ℤ) ι k →₀ ℝ) (u : CubicalCell ((ι → ℤ) ⧸ frameLattice nf p) ι k → ℝ) :
    pairing (foldExp k q β) u = ∑ c ∈ β.support,
      orientation (dirs q.out.1) (signs q.out.1) (c.dirs : Finset ι) * β c *
        u (torusCell QuotientAddGroup.mk k (cellEquiv q.out.1 k c)) := by
  rw [foldExp, pairing_finsetSum]
  exact sum_congr rfl fun c _ ↦ pairing_single _ _ _

/-- **`⟨β_g, u⟩ = ⟨β, g* ũ⟩`.** -/
theorem pairing_foldExp (k : ℕ) (q : torusWallGroup nf A W p)
    (β : CubicalCell (ι → ℤ) ι k →₀ ℝ) (u : CubicalCell ((ι → ℤ) ⧸ frameLattice nf p) ι k → ℝ) :
    pairing (foldExp k q β) u =
      pairing β (periodicExtension QuotientAddGroup.mk k (torusAct k q u)) := by
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [pairing_foldExp_eq_sum, torusAct_mk, periodicExtension_torusPull, pairing_apply]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [fieldPull_apply, periodicExtension_apply]
  ring_nf
  rfl

variable [Fintype (torusWallGroup nf A W p)]

variable (nf A W p) in
/-- **The whole-torus array tilt** ([LP1, eq:slab-two-arrays]): the character expression of the
folded array `∑_{[g]} O ∘ g*` of the character expression `cO = ∑_β a_β φ_β`. -/
def arrayTilt (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)) :
    AddMonoidAlgebra ℂ (CubicalCell ((ι → ℤ) ⧸ frameLattice nf p) ι k →₀ ℝ) :=
  ∑ q : torusWallGroup nf A W p, ∑ β ∈ cO.coeff.support,
    AddMonoidAlgebra.single (foldExp k q β) (cO.coeff β)

/-- **The array tilt read on a torus field is the folded array**: `V(u) = ∑_{[g]} O(g* ũ)`. -/
theorem lift_arrayTilt_apply (k : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice nf p) ι k → ℝ) :
    AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt nf A W p k cO) u =
      ∑ q : torusWallGroup nf A W p, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO
        (periodicExtension QuotientAddGroup.mk k (torusAct k q u)) := by
  simp only [arrayTilt, map_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply,
    AddMonoidAlgebra.lift_single, BoundedContinuousFunction.smul_apply, lift_charMonoidHom_apply]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [Finsupp.sum]
  refine sum_congr rfl fun β _ ↦ ?_
  change cO.coeff β • char (foldExp k q β) u = _
  rw [smul_eq_mul, char_apply, char_apply, pairing_foldExp]

/-- **For a real polynomial `O` the array tilt is the folded array `torusFold`** of the torus
functionals ([LP1, eq:slab-two-arrays]). -/
theorem lift_arrayTilt_eq_torusFold (k : ℕ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    {O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (u : CubicalCell ((ι → ℤ) ⧸ frameLattice nf p) ι k → ℝ) :
    AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt nf A W p k cO) u =
      torusFold A W k O u := by
  rw [lift_arrayTilt_apply, torusFold, Complex.ofReal_sum]
  exact sum_congr rfl fun q _ ↦ hO _

/-! ### The multiplicity of the folded cells -/

omit [Fintype (torusWallGroup nf A W p)] in
/-- **A class of the wall group modulo the periods is determined by its linear part and the torus
image of one cell.** -/
theorem eq_of_right_eq_of_torusCell_cellEquiv {k : ℕ} {q q' : torusWallGroup nf A W p}
    (c : CubicalCell (ι → ℤ) ι k) (hr : q.out.1.right = q'.out.1.right)
    (hc : torusCell QuotientAddGroup.mk k (cellEquiv q.out.1 k c) =
      torusCell (QuotientAddGroup.mk (s := frameLattice nf p)) k (cellEquiv q'.out.1 k c)) :
    q = q' := by
  set g := q.out
  set g' := q'.out
  have h1 : (g⁻¹ * g').1.right = 1 := by
    change g.1.right⁻¹ * g'.1.right = 1
    rw [hr, inv_mul_cancel]
  have hg' : g'.1 = g.1 * translation (translationPart (g⁻¹ * g').1) := by
    rw [← eq_translation_of_right_eq_one h1]
    simp
  have hsite := congrArg CubicalCell.site hc
  simp only [torusCell] at hsite
  rw [hg', cellEquiv_mul, cellEquiv_of_right_eq_one (translation_right _)] at hsite
  simp only [cellEquiv, cubicalCellEquiv_apply, translationPart_translation] at hsite
  rw [isometry_apply, isometry_apply, QuotientAddGroup.eq] at hsite
  have hv : g.1.right • translationPart (g⁻¹ * g').1 ∈ frameLattice nf p := by
    rw [right_smul_eq_signedPerm]
    convert hsite using 1
    rw [map_add]
    abel
  have hv' : translationPart (g⁻¹ * g').1 ∈ frameLattice nf p := by
    have := smul_mem_frameLattice (g⁻¹).2 hv
    rwa [show (g⁻¹ : wallGroup nf A W).1.right = g.1.right⁻¹ from rfl, inv_smul_smul] at this
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  exact ⟨h1, hv'⟩

omit [Fintype (torusWallGroup nf A W p)] in
/-- **At most `|SignedPerm ι|` copies carry a fixed cell to a fixed torus cell.** -/
theorem card_le_of_forall_torusCell_cellEquiv_eq {k : ℕ} (c : CubicalCell (ι → ℤ) ι k)
    (σ : CubicalCell ((ι → ℤ) ⧸ frameLattice nf p) ι k) (s : Finset (torusWallGroup nf A W p))
    (hs : ∀ q ∈ s, torusCell QuotientAddGroup.mk k (cellEquiv q.out.1 k c) = σ) :
    s.card ≤ Fintype.card (SignedPerm ι) := by
  classical
  refine card_le_card_of_injOn
    (fun q : torusWallGroup nf A W p ↦ (q.out : wallGroup nf A W).1.right)
    (fun _ _ ↦ mem_coe.2 (mem_univ _)) fun q hq q' hq' hr ↦
      eq_of_right_eq_of_torusCell_cellEquiv c hr ?_
  rw [hs q hq, hs q' hq']

/-! ### The shifted differences -/

/-- **The shifted differences of the array tilt are bounded uniformly in the torus**
([LP1, eq:diag-array-shift-size]): for a shift `ξ` bounded by `b` and vanishing off `T`, and
exponents of `ℓ¹` size at most `L`,
`‖V^{[ξ]} - V‖₁ ≤ |T| |SignedPerm ι| (∑_β |a_β| |supp β|) (e^{L b} - 1)`. -/
theorem l1Norm_shift_arrayTilt_sub_le (k : ℕ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ))
    (ξ : CubicalCell ((ι → ℤ) ⧸ frameLattice nf p) ι k → ℝ) {b L : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ σ, |ξ σ| ≤ b) (hL : ∀ β ∈ cO.coeff.support, (β.sum fun _ x ↦ |x|) ≤ L)
    (T : Finset (CubicalCell ((ι → ℤ) ⧸ frameLattice nf p) ι k)) (hT : ∀ σ, ξ σ ≠ 0 → σ ∈ T) :
    AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift (fun β ↦ pairing β ξ)
        (arrayTilt nf A W p k cO) - arrayTilt nf A W p k cO) ≤
      T.card * Fintype.card (SignedPerm ι) *
        (∑ β ∈ cO.coeff.support, ‖cO.coeff β‖ * β.support.card) * (Real.exp (L * b) - 1) := by
  classical
  have hL0 : ∀ β ∈ cO.coeff.support, 0 ≤ L := fun β hβ ↦
    (Finsupp.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hL β hβ)
  have hK : ∀ (q : torusWallGroup nf A W p) (β : CubicalCell (ι → ℤ) ι k →₀ ℝ),
      β ∈ cO.coeff.support → |pairing (foldExp k q β) ξ| ≤ L * b := fun q β hβ ↦ by
    rw [pairing_foldExp_eq_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c ∈ β.support, |orientation (dirs q.out.1) (signs q.out.1) (c.dirs : Finset ι) * β c *
          ξ (torusCell QuotientAddGroup.mk k (cellEquiv q.out.1 k c))|
        ≤ ∑ c ∈ β.support, |β c| * b := sum_le_sum fun c _ ↦ by
          rw [abs_mul, abs_mul, abs_orientation, one_mul]
          exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
      _ = (β.sum fun _ x ↦ |x|) * b := by rw [← sum_mul]; rfl
      _ ≤ L * b := mul_le_mul_of_nonneg_right (hL β hβ) hb0
  have hcount : ∀ β : CubicalCell (ι → ℤ) ι k →₀ ℝ,
      (univ.filter fun q : torusWallGroup nf A W p ↦ pairing (foldExp k q β) ξ ≠ 0).card ≤
        β.support.card * (T.card * Fintype.card (SignedPerm ι)) := fun β ↦ by
    calc (univ.filter fun q : torusWallGroup nf A W p ↦ pairing (foldExp k q β) ξ ≠ 0).card
        ≤ (β.support.biUnion fun c ↦ T.biUnion fun σ ↦ univ.filter
            fun q : torusWallGroup nf A W p ↦
              torusCell QuotientAddGroup.mk k (cellEquiv q.out.1 k c) = σ).card := by
          refine card_le_card fun q hq ↦ ?_
          rw [mem_filter, pairing_foldExp_eq_sum] at hq
          obtain ⟨c, hc, hne⟩ := exists_ne_zero_of_sum_ne_zero hq.2
          exact mem_biUnion.2 ⟨c, hc, mem_biUnion.2 ⟨_, hT _ (right_ne_zero_of_mul hne),
            mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩
      _ ≤ ∑ c ∈ β.support, (T.biUnion fun σ ↦ univ.filter fun q : torusWallGroup nf A W p ↦
            torusCell QuotientAddGroup.mk k (cellEquiv q.out.1 k c) = σ).card := card_biUnion_le
      _ ≤ ∑ c ∈ β.support, T.card * Fintype.card (SignedPerm ι) := sum_le_sum fun c _ ↦
          card_biUnion_le.trans ((sum_le_sum fun σ _ ↦
            card_le_of_forall_torusCell_cellEquiv_eq c σ _ fun q hq ↦ (mem_filter.1 hq).2).trans_eq
              (by rw [sum_const, smul_eq_mul]))
      _ = β.support.card * (T.card * Fintype.card (SignedPerm ι)) := by
          rw [sum_const, smul_eq_mul]
  have hsh : AddMonoidAlgebra.shift (fun β ↦ pairing β ξ) (arrayTilt nf A W p k cO) -
      arrayTilt nf A W p k cO = ∑ q : torusWallGroup nf A W p, ∑ β ∈ cO.coeff.support,
        AddMonoidAlgebra.single (foldExp k q β)
          (cO.coeff β * (Real.exp (pairing (foldExp k q β) ξ) - 1)) := by
    simp only [arrayTilt, AddMonoidAlgebra.shift_finsetSum, AddMonoidAlgebra.shift_single,
      ← sum_sub_distrib, ← AddMonoidAlgebra.single_sub, mul_sub, mul_one]
  rw [hsh]
  refine (AddMonoidAlgebra.l1Norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun q _ ↦ AddMonoidAlgebra.l1Norm_sum_le _ _).trans ?_
  rw [sum_comm]
  have hterm : ∀ β ∈ cO.coeff.support, ∀ q : torusWallGroup nf A W p,
      AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.single (foldExp k q β)
        (cO.coeff β * (Real.exp (pairing (foldExp k q β) ξ) - 1))) ≤
          if pairing (foldExp k q β) ξ ≠ 0 then ‖cO.coeff β‖ * (Real.exp (L * b) - 1) else 0 :=
    fun β hβ q ↦ by
      rw [AddMonoidAlgebra.l1Norm_single, norm_mul]
      split_ifs with h
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [show ((Real.exp (pairing (foldExp k q β) ξ) : ℂ) - 1) =
            ((Real.exp (pairing (foldExp k q β) ξ) - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
        set x := pairing (foldExp k q β) ξ
        have habs : |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
          rcases le_total 0 x with h0 | h0
          · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
          · rw [abs_of_nonpos h0, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h0])]
            linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]
        exact habs.trans (sub_le_sub_right (Real.exp_le_exp.2 (hK q β hβ)) 1)
      · rw [not_not.1 h, Real.exp_zero]
        simp
  calc ∑ β ∈ cO.coeff.support, ∑ q : torusWallGroup nf A W p, AddMonoidAlgebra.l1Norm
        (AddMonoidAlgebra.single (foldExp k q β)
          (cO.coeff β * (Real.exp (pairing (foldExp k q β) ξ) - 1)))
      ≤ ∑ β ∈ cO.coeff.support, ∑ q : torusWallGroup nf A W p,
          if pairing (foldExp k q β) ξ ≠ 0 then ‖cO.coeff β‖ * (Real.exp (L * b) - 1) else 0 :=
        sum_le_sum fun β hβ ↦ sum_le_sum fun q _ ↦ hterm β hβ q
    _ = ∑ β ∈ cO.coeff.support, ((univ.filter fun q : torusWallGroup nf A W p ↦
          pairing (foldExp k q β) ξ ≠ 0).card : ℝ) * (‖cO.coeff β‖ * (Real.exp (L * b) - 1)) := by
        refine sum_congr rfl fun β _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ β ∈ cO.coeff.support, ((β.support.card * (T.card * Fintype.card (SignedPerm ι)) : ℕ) :
          ℝ) * (‖cO.coeff β‖ * (Real.exp (L * b) - 1)) := sum_le_sum fun β hβ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hcount β)) (mul_nonneg (norm_nonneg _)
          (sub_nonneg.2 (Real.one_le_exp (mul_nonneg (hL0 β hβ) hb0))))
    _ = _ := by
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun β _ ↦ ?_
        push_cast
        ring

end ArrayTilt

end AffineSignedPerm
