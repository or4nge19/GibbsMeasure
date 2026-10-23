/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.HalfSlab
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution

/-!
# Slab fermion matrices under a relabeling of the generators: the mode signs

A product of generators of an exterior algebra along a permuted list is the product along the
list up to a sign, the same sign for all choices of the generators
(`List.Perm.exists_sign_prod_map_ι`): adjacent generators anticommute. Hence a relabeling
`ρ : κ ≃ κ` of the generators of a block (`relabel ρ`) relabels the crossing modes
(`modeRelabel ρ`, `(a, ε) ↦ (ρ a, ε)`), and the slab fermion matrix of the relabeled element is the
relabeled slab fermion matrix up to the **mode signs** `s(I) = ±1` of the reordered monomials
(`slabFermionMatrix_map_relabel`):

`𝔑[ρ x]_{I I'} = s(I) 𝔑[x]_{ρ⁻¹ I, ρ⁻¹ I'} s(I')`.

These are the signs `s_v(I)` of the translation of the modes in [LP] `eq:slab-operator-rules`.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4: `U_v e_I = s_v(I) e_{r_v(I)}`, `eq:slab-operator-rules`.
-/

@[expose] public section

namespace List

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **A product of generators along a permuted list** is the product along the list up to a
sign, the same sign for every choice of the generators. -/
theorem Perm.exists_sign_prod_map_ι {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ ε : ℤˣ, ∀ g : α → M, (l₁.map fun a ↦ ExteriorAlgebra.ι R (g a)).prod =
      (ε : ℤ) • (l₂.map fun a ↦ ExteriorAlgebra.ι R (g a)).prod := by
  induction h with
  | nil => exact ⟨1, fun g ↦ by simp⟩
  | cons x _ ih =>
    obtain ⟨ε, hε⟩ := ih
    exact ⟨ε, fun g ↦ by simp only [map_cons, prod_cons, hε g, mul_smul_comm]⟩
  | swap x y l =>
    refine ⟨-1, fun g ↦ ?_⟩
    simp only [map_cons, prod_cons, ← mul_assoc, Units.val_neg, Units.val_one, neg_smul, one_smul]
    rw [← neg_mul]
    congr 1
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ε₁, h₁⟩ := ih₁
    obtain ⟨ε₂, h₂⟩ := ih₂
    exact ⟨ε₁ * ε₂, fun g ↦ by rw [h₁ g, h₂ g, smul_smul, Units.val_mul]⟩

end List

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ : Type*} [LinearOrder κ]

/-- **The relabeling of the crossing modes**: `(a, ε) ↦ (ρ a, ε)`. -/
def modeRelabel (ρ : κ ≃ κ) : κ ×ₗ Fin 2 ≃ κ ×ₗ Fin 2 :=
  ofLex.trans ((ρ.prodCongr (Equiv.refl _)).trans toLex)

omit [LinearOrder κ] in
@[simp]
theorem modeRelabel_toLex (ρ : κ ≃ κ) (a : κ) (ε : Fin 2) :
    modeRelabel ρ (toLex (a, ε)) = toLex (ρ a, ε) :=
  rfl

theorem relabel_upGenerator (ρ : κ ≃ κ) (m : κ ×ₗ Fin 2) :
    relabel (R := R) ρ (upGenerator m) = upGenerator (modeRelabel ρ m) := by
  rw [upGenerator, relabel_single]
  rfl

theorem relabel_loGenerator (ρ : κ ≃ κ) (m : κ ×ₗ Fin 2) :
    relabel (R := R) ρ (loGenerator m) = loGenerator (modeRelabel ρ m) := by
  rw [loGenerator, relabel_single]
  rfl

theorem perm_sort_map_modeRelabel (ρ : κ ≃ κ) (I : Finset (κ ×ₗ Fin 2)) :
    ((I.sort (· ≤ ·)).map (modeRelabel ρ)).Perm ((I.map (modeRelabel ρ).toEmbedding).sort
      (· ≤ ·)) := by
  classical
  refine List.perm_of_nodup_nodup_toFinset_eq ((I.sort_nodup _).map (modeRelabel ρ).injective)
    (Finset.sort_nodup _ _) ?_
  ext m
  rw [List.mem_toFinset, List.mem_map, List.mem_toFinset, Finset.mem_sort, Finset.mem_map_equiv]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [Finset.mem_sort] using ha
  · intro h
    exact ⟨(modeRelabel ρ).symm m, by simpa [Finset.mem_sort] using h, by simp⟩

variable (R) in
/-- **The mode sign** `s(I) = ±1` of the relabeling `ρ` on a set `I` of crossing modes: the sign
reordering the relabeled monomial of `I` into the monomial of `ρ(I)`. -/
noncomputable def relabelSign (ρ : κ ≃ κ) (I : Finset (κ ×ₗ Fin 2)) : ℤˣ :=
  Classical.choose (List.Perm.exists_sign_prod_map_ι (R := R) (M := κ ×ₗ Fin 2 → R)
    (perm_sort_map_modeRelabel ρ I))

theorem map_relabel_upMonomial (ρ : κ ≃ κ) (I : Finset (κ ×ₗ Fin 2)) :
    map (relabel (R := R) ρ).toLinearMap (upMonomial I) =
      ((relabelSign R ρ I : ℤ) : ℤ) • upMonomial (I.map (modeRelabel ρ).toEmbedding) := by
  have h := Classical.choose_spec (List.Perm.exists_sign_prod_map_ι (R := R)
    (M := κ ×ₗ Fin 2 → R) (perm_sort_map_modeRelabel ρ I)) upGenerator
  unfold upMonomial relabelSign
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, map_apply_ι, LinearEquiv.coe_coe, relabel_upGenerator]
  simpa only [List.map_map, Function.comp_def] using h

theorem map_relabel_loMonomial (ρ : κ ≃ κ) (I : Finset (κ ×ₗ Fin 2)) :
    map (relabel (R := R) ρ).toLinearMap (loMonomial I) =
      ((relabelSign R ρ I : ℤ) : ℤ) • loMonomial (I.map (modeRelabel ρ).toEmbedding) := by
  have h := Classical.choose_spec (List.Perm.exists_sign_prod_map_ι (R := R)
    (M := κ ×ₗ Fin 2 → R) (perm_sort_map_modeRelabel ρ I)) loGenerator
  unfold loMonomial relabelSign
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, map_apply_ι, LinearEquiv.coe_coe, relabel_loGenerator]
  simpa only [List.map_map, Function.comp_def] using h

variable [Fintype κ]

/-- **The slab fermion matrix of a relabeled element** ([LP] `eq:slab-operator-rules`, the mode
signs): `𝔑[ρ x]_{ρ I, ρ I'} = s(I) 𝔑[x]_{I I'} s(I')`. -/
theorem slabFermionMatrix_map_relabel (ρ : κ ≃ κ) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (I I' : Finset (κ ×ₗ Fin 2)) :
    slabFermionMatrix (map (relabel (R := R) ρ).toLinearMap x)
        (I.map (modeRelabel ρ).toEmbedding) (I'.map (modeRelabel ρ).toEmbedding) =
      ((relabelSign R ρ I : ℤ) : R) * slabFermionMatrix x I I' *
        ((relabelSign R ρ I' : ℤ) : R) := by
  have hu := map_relabel_upMonomial (R := R) ρ I
  have hl := map_relabel_loMonomial (R := R) ρ I'
  have hu' : upMonomial (R := R) (I.map (modeRelabel ρ).toEmbedding) =
      ((relabelSign R ρ I : ℤ) : ℤ) • map (relabel (R := R) ρ).toLinearMap (upMonomial I) := by
    rw [hu, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have hl' : loMonomial (R := R) (I'.map (modeRelabel ρ).toEmbedding) =
      ((relabelSign R ρ I' : ℤ) : ℤ) • map (relabel (R := R) ρ).toLinearMap (loMonomial I') := by
    rw [hl, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rw [slabFermionMatrix_apply, slabFermionMatrix_apply, hu', hl',
    map_zsmul CliffordAlgebra.reverse, ← map_reverse, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, ← map_mul, ← map_mul, map_zsmul, map_zsmul, berezin_map_relabel]
  simp only [zsmul_eq_mul]
  ring

end ExteriorAlgebra
