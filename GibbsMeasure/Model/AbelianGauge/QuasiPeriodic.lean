/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CubicBackground

/-!
# The boundary character as a link factor

A chamber field `ψ` on the cover `ℤ^(n+1)` of the rectangular torus `T = ∏ᵢ ℤ/Lᵢ` is
`χ`-quasi-periodic for the boundary character `χ(L_ν e_ν) = (-1)^{c {ν}}` if
`ψ(x + L_ν e_ν) = (-1)^{c {ν}} ψ(x)` (`IsQuasiPeriodic`). The chamber Dirac operator of the cover
acts on it by its row formula `(𝒟 ψ)(a) = ∑_b 𝒟(a, b) ψ(b)` (each row is finite,
`finsum_chamberDirac_mul`), with the link field `u` of `T` lifted to the cover
(`coverLinkField`). At the representatives `rep t ∈ ∏ [0, Lᵢ)` of the torus sites (`torusRep`)
it is the torus operator with the background link factor `cubicBackground L c` acting on the
restriction `ψ̃(t) = ψ(rep t)`:

  `(𝒟[u · cubicBackground L c] ψ̃)(t) = (𝒟_cover[u] ψ)(rep t)`
  (`chamberDirac_mul_cubicBackground_mulVec`).

The external bonds leaving the box `∏ [0, Lᵢ)` are exactly those crossing the seams
(`torusRep_add_single`), where the background carries `(-1)^{c {ν}}` and quasi-periodicity
carries the same factor. This is FBM1's convention of antiperiodic spinors (`c = 1`) as a link
factor of the torus operator.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (antiperiodic spinors).
* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, (2.16)–(2.17).
-/

@[expose] public section

noncomputable section

open Finset Matrix AffineSignedPerm CubicalCochain CubicalCell

namespace ZMod

theorem val_neg_one_eq (L : ℕ) [NeZero L] : (-1 : ZMod L).val = L - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  exact ZMod.val_neg_one k

/-- **Adding one to a residue** raises its representative by one, except at `-1`, where it wraps
around by `L`. -/
theorem val_add_one_add_ite {L : ℕ} [NeZero L] (a : ZMod L) :
    ((a + 1).val : ℤ) + (if a = -1 then (L : ℤ) else 0) = a.val + 1 := by
  by_cases ha : a = -1
  · subst ha
    rw [neg_add_cancel, ZMod.val_zero, ite_eq_left rfl, val_neg_one_eq]
    have := NeZero.pos L
    omega
  · rw [ite_eq_right ha, add_zero]
    have hv : a.val ≠ L - 1 := fun h ↦ ha (ZMod.val_injective L (h.trans (val_neg_one_eq L).symm))
    have hL : 1 < L := by
      by_contra h
      have hL1 : L = 1 := by have := NeZero.pos L; omega
      subst hL1
      exact ha (Subsingleton.elim _ _)
    have h1 : (1 : ZMod L).val = 1 := by
      rw [ZMod.val_one'' (by omega)]
    rw [ZMod.val_add_of_lt (by rw [h1]; have := ZMod.val_lt a; omega), h1]
    push_cast
    rfl

end ZMod

namespace AbelianGauge

variable {n : ℕ} (L : Fin (n + 1) → ℕ) [∀ i, NeZero (L i)]

/-! ### Representatives and the lifted link field -/

/-- **The representative** `rep t ∈ ∏ [0, Lᵢ)` of a torus site. -/
def torusRep (t : ∀ i, ZMod (L i)) : Fin (n + 1) → ℤ :=
  fun i ↦ ((t i).val : ℤ)

theorem cubicProjHom_torusRep (t : ∀ i, ZMod (L i)) : cubicProjHom L (torusRep L t) = t := by
  funext i
  simp [torusRep]

/-- **A step from a representative** is the representative of the step, except across the seam
`x_μ = -1 → 0`, where it differs by `L_μ e_μ`. -/
theorem torusRep_add_single (t : ∀ i, ZMod (L i)) (μ : Fin (n + 1)) :
    torusRep L t + Pi.single μ 1 = torusRep L (t + Pi.single μ 1) +
      if t μ = -1 then Pi.single μ (L μ : ℤ) else 0 := by
  funext i
  rcases eq_or_ne i μ with rfl | hi
  · have h := ZMod.val_add_one_add_ite (t i)
    simp only [torusRep, Pi.add_apply, Pi.single_eq_same]
    split_ifs with ht
    · rw [ite_eq_left ht] at h
      rw [Pi.single_eq_same]
      linarith
    · rw [ite_eq_right ht] at h
      simp only [Pi.zero_apply, add_zero]
      linarith
  · simp only [torusRep, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
    split_ifs <;> simp [Pi.single_eq_of_ne hi]

/-- **A step back from a representative**: `rep t - e_μ = rep (t - e_μ) - [t_μ = 0] L_μ e_μ`. -/
theorem torusRep_sub_single (t : ∀ i, ZMod (L i)) (μ : Fin (n + 1)) :
    torusRep L t - Pi.single μ 1 = torusRep L (t - Pi.single μ 1) -
      if t μ = 0 then Pi.single μ (L μ : ℤ) else 0 := by
  have h := torusRep_add_single L (t - Pi.single μ 1) μ
  rw [sub_add_cancel] at h
  have he : (t - Pi.single μ 1 : ∀ i, ZMod (L i)) μ = -1 ↔ t μ = 0 := by
    rw [Pi.sub_apply, Pi.single_eq_same, sub_eq_neg_self]
  simp only [he] at h
  have h2 : torusRep L t = torusRep L (t - Pi.single μ 1) + Pi.single μ 1 -
      (if t μ = 0 then Pi.single μ (L μ : ℤ) else 0) := by
    rw [h]
    abel
  conv_lhs => rw [h2]
  abel

/-- **The link field of the torus lifted to the cover** `ℤ^(n+1)`. -/
def coverLinkField (u : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → Circle) :
    CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle :=
  fun b ↦ u ⟨cubicProjHom L b.site, b.dirs⟩

omit [∀ i, NeZero (L i)] in
theorem coverLinkField_linkEquiv (u : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → Circle)
    (x : Fin (n + 1) → ℤ) (ν : Fin (n + 1)) :
    coverLinkField L u (linkEquiv (x, ν)) = u (linkEquiv (cubicProjHom L x, ν)) :=
  rfl

/-! ### Quasi-periodic fields -/

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- The sign `χ(L_ν e_ν) = (-1)^{c {ν}}` of the boundary character in direction `ν`. -/
def characterSign (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (ν : Fin (n + 1)) : ℂ :=
  (-1 : ℂ) ^ c (Set.powersetCard.ofSingleton ν)

theorem characterSign_mul_self (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (ν : Fin (n + 1)) :
    characterSign c ν * characterSign c ν = 1 := by
  rw [characterSign, ← mul_zpow, neg_one_mul, neg_neg, _root_.one_zpow]

variable (s) in
/-- **`χ`-quasi-periodic chamber fields of the cover**: `ψ(x + L_ν e_ν) = (-1)^{c {ν}} ψ(x)`. -/
def IsQuasiPeriodic (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (ψ : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ) : Prop :=
  ∀ (x : Fin (n + 1) → ℤ) (g : SignedPerm (Fin (n + 1))) (α : s) (ν : Fin (n + 1)),
    ψ ((x + Pi.single ν (L ν : ℤ), g), α) = characterSign c ν * ψ ((x, g), α)

omit [DecidableEq s] [Fintype s] [∀ i, NeZero (L i)] in
theorem IsQuasiPeriodic.sub {c : Set.powersetCard (Fin (n + 1)) 1 → ℤ}
    {ψ : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ} (hψ : IsQuasiPeriodic L s c ψ)
    (x : Fin (n + 1) → ℤ) (g : SignedPerm (Fin (n + 1))) (α : s) (ν : Fin (n + 1)) :
    ψ ((x - Pi.single ν (L ν : ℤ), g), α) = characterSign c ν * ψ ((x, g), α) := by
  have h := hψ (x - Pi.single ν (L ν : ℤ)) g α ν
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, characterSign_mul_self, one_mul]

omit [DecidableEq s] [Fintype s] [∀ i, NeZero (L i)] in
/-- The background of the boundary character on a link, as a complex number. -/
theorem coe_cubicBackground_linkEquiv (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    (x : ∀ i, ZMod (L i)) (ν : Fin (n + 1)) :
    ((cubicBackground L c (linkEquiv (x, ν)) : Circle) : ℂ) =
      if x ν = -1 then characterSign c ν else 1 := by
  rw [cubicBackground_linkEquiv]
  split_ifs
  · rw [Circle.coe_zpow, characterSign]
    congr 1
  · rfl

/-! ### The torus operator with the background is the cover operator -/

omit [DecidableEq s] [Fintype s] in
theorem characterSign_inv (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) (ν : Fin (n + 1)) :
    (characterSign c ν)⁻¹ = characterSign c ν :=
  inv_eq_of_mul_eq_one_right (characterSign_mul_self c ν)

/-- **The boundary character as a link factor**: on a `χ`-quasi-periodic field `ψ` of the cover,
the torus chamber Dirac matrix with the link field `u · cubicBackground L c`, applied to the
restriction `ψ̃(t) = ψ(rep t)`, is the row formula of the cover chamber Dirac matrix with the
lifted link field `u`, at the representatives. -/
theorem chamberDirac_mul_cubicBackground_mulVec (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → Circle)
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ)
    {ψ : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ} (hψ : IsQuasiPeriodic L s c ψ)
    (a : ((∀ i, ZMod (L i)) × SignedPerm (Fin (n + 1))) × s) :
    (chamberDirac (cubicProjHom L) γ w ρ M (u * cubicBackground L c) *ᵥ
        fun b ↦ ψ ((torusRep L b.1.1, b.1.2), b.2)) a =
      ∑ᶠ b, chamberDirac (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ M (coverLinkField L u)
        ((torusRep L a.1.1, a.1.2), a.2) b * ψ b := by
  have hmv : (chamberDirac (cubicProjHom L) γ w ρ M (u * cubicBackground L c) *ᵥ
      fun b ↦ ψ ((torusRep L b.1.1, b.1.2), b.2)) a =
      ∑ᶠ b, chamberDirac (cubicProjHom L) γ w ρ M (u * cubicBackground L c) a b *
        ψ ((torusRep L b.1.1, b.1.2), b.2) := by
    rw [finsum_eq_sum_of_fintype]
    rfl
  rw [hmv, finsum_chamberDirac_mul, finsum_chamberDirac_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨⟨t, g⟩, α⟩ := a
  have hsnd : (chamberNeighbor (cubicProjHom L) (t, g) i).2 =
      (chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) (torusRep L t, g) i).2 := rfl
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hT := chamberNeighbor_last_fst (cubicProjHom L) (t, g)
    have hC := chamberNeighbor_last_fst (AddMonoidHom.id (Fin (n + 1) → ℤ)) (torusRep L t, g)
    simp only [cubicProjHom_single, AddMonoidHom.id_apply] at hT hC
    rw [bondPhase_last, bondPhase_last]
    rcases Int.units_eq_one_or (g.left (g.right 0)) with hσ | hσ
    · rw [ite_eq_left hσ, ite_eq_left hσ]
      simp only [hσ, Units.val_one, one_smul] at hT hC
      rw [Pi.mul_apply, Circle.coe_mul, coverLinkField_linkEquiv, cubicProjHom_torusRep,
        coe_cubicBackground_linkEquiv]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hrep := torusRep_add_single L t (g.right 0)
      have hN : chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) (torusRep L t, g)
          (Fin.last (n + 1)) = (torusRep L t + Pi.single (g.right 0) 1,
            (chamberNeighbor (cubicProjHom L) (t, g) (Fin.last (n + 1))).2) :=
        Prod.ext hC hsnd.symm
      rw [hT, hN]
      by_cases ht : t (g.right 0) = -1
      · rw [ite_eq_left ht] at hrep ⊢
        have hψ' := hψ (torusRep L (t + Pi.single (g.right 0) 1))
          (chamberNeighbor (cubicProjHom L) (t, g) (Fin.last (n + 1))).2 β (g.right 0)
        rw [← hrep] at hψ'
        rw [hψ']
        ring
      · rw [ite_eq_right ht, add_zero] at hrep
        rw [ite_eq_right ht, hrep]
        ring
    · have hne : g.left (g.right 0) ≠ 1 := by rw [hσ]; decide
      rw [ite_eq_right hne, ite_eq_right hne]
      simp only [hσ, Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg]
        at hT hC
      rw [Pi.mul_apply, Circle.coe_inv, Circle.coe_mul, coverLinkField_linkEquiv,
        Circle.coe_inv, cubicProjHom_single, AddMonoidHom.id_apply, map_sub,
        cubicProjHom_torusRep, cubicProjHom_single, coe_cubicBackground_linkEquiv]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hrep := torusRep_sub_single L t (g.right 0)
      have he : (t - Pi.single (g.right 0) 1 : ∀ i, ZMod (L i)) (g.right 0) = -1 ↔
          t (g.right 0) = 0 := by
        rw [Pi.sub_apply, Pi.single_eq_same, sub_eq_neg_self]
      have hN : chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) (torusRep L t, g)
          (Fin.last (n + 1)) = (torusRep L t - Pi.single (g.right 0) 1,
            (chamberNeighbor (cubicProjHom L) (t, g) (Fin.last (n + 1))).2) :=
        Prod.ext hC hsnd.symm
      rw [hT, hN]
      by_cases ht : t (g.right 0) = 0
      · rw [ite_eq_left (he.2 ht)]
        rw [ite_eq_left ht] at hrep
        have hψ' := hψ.sub L (torusRep L (t - Pi.single (g.right 0) 1))
          (chamberNeighbor (cubicProjHom L) (t, g) (Fin.last (n + 1))).2 β (g.right 0)
        rw [← hrep] at hψ'
        rw [hψ', mul_inv, characterSign_inv]
        ring
      · rw [ite_eq_right (mt he.1 ht), mul_one]
        rw [ite_eq_right ht, sub_zero] at hrep
        rw [hrep]
  · have hT := chamberNeighbor_fst_of_ne (cubicProjHom L) (t, g) hi
    have hC := chamberNeighbor_fst_of_ne (AddMonoidHom.id (Fin (n + 1) → ℤ)) (torusRep L t, g) hi
    simp only [bondPhase, hi, ite_false]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [show chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) (torusRep L t, g) i =
      (torusRep L (chamberNeighbor (cubicProjHom L) (t, g) i).1,
        (chamberNeighbor (cubicProjHom L) (t, g) i).2) from
        Prod.ext (by rw [hC, hT]) hsnd.symm]

end AbelianGauge
