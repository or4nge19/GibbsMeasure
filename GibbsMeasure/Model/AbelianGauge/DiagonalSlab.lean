/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.LocalInsertion
public import GibbsMeasure.Model.AbelianGauge.DiagonalMirror

/-!
# Diagonal slabs and their gauges

Let `Γ ≤ ℤⁿ⁺¹` be split along `e_τ - e_σ` with half period `m` (`m (e_τ - e_σ) ∈ Γ`,
`2m ∣ γ_τ - γ_σ`), and let `ℓ = x_τ - x_σ mod 2m` be the diagonal level (`diagCoord`). This file
owns the gauges which are functions of the level (`diagLevelGauge`) and the two relations of the
diagonal seam (`diagCoordSeam`, the level step `-1 → 0`) that the chessboard estimate in the
direction `e_τ - e_σ` needs ([LP1] `thm:slab-chessboard`, the frame `(x₁ - x₂, x₁ + x₂, x₃)`):

* at the mirror `ℓ = k` (and `ℓ = k + m`), the diagonal seam is the seam of the mirror times the
  link field of the level gauge `-1` on the levels `0, …, m + k`
  (`diagCoordSeam_eq_seam_mul_diagLevelGauge`);
* the translation by `g (e_τ - e_σ)` (level `h = 2g`) moves the diagonal seam by the link field of
  the level gauge `-1` on the levels `-h, …, -1` (`pullbackLinkField_translate_diagCoordSeam`).

For `k = 0` both gauges are constant on the open slabs between the levels `j h` when `h ∣ m`.

## Main definitions

* `LatticeGauge.diagLevelGauge f`: the gauge `x ↦ f (ℓ x)`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.3 (adapted tori) and Proposition `thm:slab-chessboard`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AffineSignedPerm

namespace LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} {m : ℕ}
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)

/-- **The gauge of a function of the diagonal level**: `x ↦ f (x_τ - x_σ mod 2m)`. -/
def diagLevelGauge (f : ZMod (2 * m) → Circle) (x : (Fin (n + 1) → ℤ) ⧸ Γ) : Circle :=
  f (diagCoord τ σ 0 hdvd x)

/-- The link field of a level gauge on the link `x → x + e_ν`. -/
theorem gaugeLinkField_diagLevelGauge_linkEquiv (hτσ : τ ≠ σ) (f : ZMod (2 * m) → Circle)
    (x : (Fin (n + 1) → ℤ) ⧸ Γ) (ν : Fin (n + 1)) :
    gaugeLinkField (QuotientAddGroup.mk' Γ) (diagLevelGauge hdvd f) (linkEquiv (x, ν)) =
      (f (diagCoord τ σ 0 hdvd x))⁻¹ *
        f (diagCoord τ σ 0 hdvd x + if ν = τ then 1 else if ν = σ then -1 else 0) := by
  rw [gaugeLinkField_linkEquiv, diagLevelGauge, diagLevelGauge, QuotientAddGroup.mk'_apply,
    diagCoord_add_mk]
  congr 3
  by_cases h1 : ν = τ
  · subst h1
    simp [hτσ]
  · by_cases h2 : ν = σ
    · subst h2
      simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-! ### Translations of the seams -/

/-- The translated link field on the link `x → x + e_ν`: `(τ_a* u)(x, ν) = u(x + a, ν)`. -/
theorem pullbackLinkField_translate_linkEquiv (a : (Fin (n + 1) → ℤ) ⧸ Γ)
    (u : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle)
    (x : (Fin (n + 1) → ℤ) ⧸ Γ) (ν : Fin (n + 1)) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ a) u (linkEquiv (x, ν)) = u (linkEquiv (x + a, ν)) := by
  rw [pullbackLinkField, AbelianGauge.cellMap_translate, AbelianGauge.orientation_translate,
    zpow_one]
  rfl

/-- **The translation by `g (e_τ - e_σ)` moves the diagonal seam by a level gauge**: the gauge
`-1` on the `2g` levels below `0`. -/
theorem pullbackLinkField_translate_diagCoordSeam (hτσ : τ ≠ σ) {g : ℕ} (hg : g < m) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _
          (((g : ℤ) • (Pi.single τ 1 - Pi.single σ 1) : Fin (n + 1) → ℤ) :
            (Fin (n + 1) → ℤ) ⧸ Γ)) (diagCoordSeam τ σ hdvd) =
      diagCoordSeam τ σ hdvd * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (diagLevelGauge hdvd fun z ↦ if 2 * m ≤ z.val + 2 * g then -1 else 1) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, Pi.mul_apply,
    gaugeLinkField_diagLevelGauge_linkEquiv hdvd hτσ, diagCoordSeam_linkEquiv,
    diagCoordSeam_linkEquiv, diagCoord_add_mk]
  have hv : ((((g : ℤ) • (Pi.single τ 1 - Pi.single σ 1) : Fin (n + 1) → ℤ) τ -
      ((g : ℤ) • (Pi.single τ 1 - Pi.single σ 1) : Fin (n + 1) → ℤ) σ : ℤ) : ZMod (2 * m)) =
      ((2 * g : ℕ) : ZMod (2 * m)) := by
    simp [hτσ, Ne.symm hτσ]
    ring
  rw [hv]
  set z := diagCoord τ σ 0 hdvd x
  have hz := z.val_lt
  have hG : ((2 * g : ℕ) : ZMod (2 * m)).val = 2 * g := ZMod.val_natCast_of_lt (by omega)
  have hzG : (z + ((2 * g : ℕ) : ZMod (2 * m))).val =
      if z.val + 2 * g < 2 * m then z.val + 2 * g else z.val + 2 * g - 2 * m := by
    split_ifs with h
    · rw [ZMod.val_add_of_lt (by rw [hG]; exact h), hG]
    · rw [ZMod.val_add_of_le (by rw [hG]; omega), hG]
  have : Fact (1 < 2 * m) := ⟨by omega⟩
  have hn1 : (-1 : ZMod (2 * m)).val = 2 * m - 1 := by
    rw [ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  have e1 : z + ((2 * g : ℕ) : ZMod (2 * m)) = -1 ↔
      (z + ((2 * g : ℕ) : ZMod (2 * m))).val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  have e2 : z = -1 ↔ z.val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  have e3 : z + ((2 * g : ℕ) : ZMod (2 * m)) = 0 ↔ (z + ((2 * g : ℕ) : ZMod (2 * m))).val = 0 :=
    (ZMod.val_eq_zero _).symm
  have e4 : z = 0 ↔ z.val = 0 := (ZMod.val_eq_zero _).symm
  rcases eq_or_ne ν τ with rfl | hντ
  · simp only [true_and, hτσ, false_and, or_false, ite_true, e1, e2, hzG,
      ZMod.val_add_one_eq_ite]
    split_ifs <;> first | omega | simp
  rcases eq_or_ne ν σ with rfl | hνσ
  · simp only [true_and, hντ, false_and, false_or, ite_true, ite_false, e3, e4, hzG,
      ZMod.val_sub_one_eq_ite, ← sub_eq_add_neg]
    split_ifs <;> first | omega | simp
  · simp only [hντ, hνσ, false_and, or_self, ite_false, add_zero]
    split_ifs <;> simp

end LatticeGauge

namespace AffineSignedPerm.MirrorHeight

open LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) (m : ℕ)
  [NeZero m] (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ)

open Classical in
/-- **The diagonal seam is the seam of the mirror `x_τ - x_σ = k` times a level gauge**: the gauge
`-1` on the levels `0, …, m + k` (`exists_diagCoordSeam_eq_seam_mul_gaugeLinkField` with its
witness). -/
theorem diagCoordSeam_eq_seam_mul_diagLevelGauge :
    diagCoordSeam τ σ hdvd = (diagonalOf hτσ m hmem hdvd k).seam *
      gaugeLinkField (QuotientAddGroup.mk' Γ) (diagLevelGauge hdvd fun z ↦
        if z.val ≤ ((m + k : ℤ) : ZMod (2 * m)).val then -1 else 1) := by
  set Λ : ZMod (2 * m) := ((m + k : ℤ) : ZMod (2 * m)) with hΛ
  have hΛ' : Λ = m + k := by rw [hΛ]; push_cast; rfl
  have hΛv := Λ.val_lt
  have key : ∀ z : ZMod (2 * m), (if z = -1 then (-1 : Circle) else 1) =
      (if z = Λ then -1 else 1) * ((if z.val ≤ Λ.val then (-1 : Circle) else 1)⁻¹ *
        if (z + 1).val ≤ Λ.val then -1 else 1) := by
    intro z
    have hz := z.val_lt
    have h1 : z = -1 ↔ z.val + 1 = 2 * m := by
      rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero, ZMod.val_add_one_eq_ite]
      split_ifs with h <;> simp [h]
    have h2 : z = Λ ↔ z.val = Λ.val := (ZMod.val_injective _).eq_iff.symm
    simp only [h1, h2, ZMod.val_add_one_eq_ite]
    split_ifs <;> first | omega | simp
  have key' : ∀ z : ZMod (2 * m), (if z = 0 then (-1 : Circle) else 1) =
      (if z - 1 = Λ then -1 else 1) * ((if z.val ≤ Λ.val then (-1 : Circle) else 1)⁻¹ *
        if (z - 1).val ≤ Λ.val then -1 else 1) := by
    intro z
    have hz := z.val_lt
    have h1 : z = 0 ↔ z.val = 0 := by rw [ZMod.val_eq_zero]
    have h2 : z - 1 = Λ ↔ (z - 1).val = Λ.val := (ZMod.val_injective _).eq_iff.symm
    simp only [h1, h2, ZMod.val_sub_one_eq_ite]
    split_ifs <;> first | omega | simp
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [Pi.mul_apply, gaugeLinkField_diagLevelGauge_linkEquiv hdvd hτσ, diagCoordSeam_linkEquiv]
  rcases eq_or_ne ν τ with rfl | hντ
  · rw [diagonalOf_seam_linkEquiv_left, diagCoord_eq_diagCoord_zero_sub hdvd x (k := k)]
    simp only [true_and, hτσ, false_and, or_false, ite_true,
      sub_eq_iff_eq_add (b := (k : ZMod (2 * m)))]
    rw [show (m : ZMod (2 * m)) + k = Λ from hΛ'.symm]
    exact key _
  rcases eq_or_ne ν σ with rfl | hνσ
  · rw [diagonalOf_seam_linkEquiv_right, diagCoord_eq_diagCoord_zero_sub hdvd x (k := k),
      sub_right_comm _ (k : ZMod (2 * m)) (1 : ZMod (2 * m))]
    simp only [true_and, hντ, false_and, false_or, ite_true, ite_false,
      sub_eq_iff_eq_add (b := (k : ZMod (2 * m))), ← sub_eq_add_neg]
    rw [show (m : ZMod (2 * m)) + k = Λ from hΛ'.symm]
    exact key' _
  · rw [diagonalOf_seam_linkEquiv_of_ne hτσ m hmem hdvd k hντ hνσ, ite_eq_right hντ,
      ite_eq_right hνσ, add_zero, one_mul, inv_mul_cancel]
    simp [hντ, hνσ]

end AffineSignedPerm.MirrorHeight
