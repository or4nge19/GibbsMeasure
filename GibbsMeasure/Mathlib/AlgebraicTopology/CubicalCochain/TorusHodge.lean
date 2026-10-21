/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Torus

/-!
# The Hodge decomposition of closed cochains on a torus

On the cubical torus `X = ∏ᵢ ℤ/nᵢ`, with coefficients in a field `K` of characteristic zero, the
harmonic `k`-cochains are the constant ones, `σ ↦ c σ.dirs`
(`LinearMap.range (LinearMap.funLeft K K CubicalCell.dirs)`). They are closed
(`CubicalCochain.coboundary_funLeft_dirs`), their periods are `vol I · c I` with
`vol I = ∏_{i ∈ I} nᵢ` the number of cells of a coordinate `I`-torus
(`CubicalCochain.periods_funLeft_dirs`), and they are orthogonal to the exact cochains for the
counting pairing (`CubicalCochain.sum_coboundary_mul_funLeft_dirs`). Since a closed cochain is
exact exactly when its periods vanish (`CubicalCochain.mem_coboundaries_iff_periods_eq_zero`),

  `ker d = d C^{k-1} ⊕ Harm^k`   (`CubicalCochain.cocycles_eq_coboundaries_sup_harmonic`,
  `CubicalCochain.disjoint_coboundaries_harmonic`).

For `k = 1, 2` and `ι = Fin 3` this is `ker(d : C¹ → C²) = V_g ⊕ V_h` and
`ker(d : C² → C³) = dC¹ ⊕ Harm²` of the zero-flux unfolding of chamber QED.
-/

@[expose] public section

open Finset

namespace CubicalCochain

open CubicalCell

variable {ι K : Type*} [LinearOrder ι] [Fintype ι] [Field K] {n : ι → ℕ} [∀ i, NeZero (n i)]
  {k : ℕ}

omit [∀ i, NeZero (n i)] in
/-- **Constant cochains are closed.** -/
theorem coboundary_funLeft_dirs (c : Set.powersetCard ι k → K) :
    coboundary (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k
      (LinearMap.funLeft K K CubicalCell.dirs c) = 0 := by
  ext σ
  rw [coboundary_apply, Pi.zero_apply]
  refine sum_eq_zero fun j hj ↦ ?_
  have hc : #((σ.dirs : Finset ι).erase j) = k := by
    rw [card_erase_of_mem hj, Set.powersetCard.card_eq, Nat.add_sub_cancel]
  rw [extend_apply_of_card_eq _ _ hc, extend_apply_of_card_eq _ _ hc]
  simp

/-- The number of cells of a coordinate `I`-torus is `∏_{i ∈ I} nᵢ`. -/
theorem card_filter_forall_notMem_eq (x : ∀ i, ZMod (n i)) (I : Finset ι) :
    #(univ.filter fun y : ∀ i, ZMod (n i) ↦ ∀ i ∉ I, y i = x i) = ∏ i ∈ I, n i := by
  classical
  have h : (univ.filter fun y : ∀ i, ZMod (n i) ↦ ∀ i ∉ I, y i = x i) =
      Fintype.piFinset fun i ↦ if i ∈ I then univ else {x i} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ I <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  calc ∏ i, #(if i ∈ I then (univ : Finset (ZMod (n i))) else {x i})
      = ∏ i, (if i ∈ I then n i else 1) :=
        prod_congr rfl fun i _ ↦ by split_ifs <;> simp [ZMod.card]
    _ = ∏ i ∈ I, n i := by rw [prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

/-- The periods of a constant cochain: `vol I · c I`. -/
theorem periods_funLeft_dirs (x : ∀ i, ZMod (n i)) (c : Set.powersetCard ι k → K)
    (I : Set.powersetCard ι k) :
    periods x (LinearMap.funLeft K K CubicalCell.dirs c) I =
      (∏ i ∈ (I : Finset ι), n i) * c I := by
  rw [periods_apply]
  simp only [LinearMap.funLeft_apply]
  rw [sum_const, card_filter_forall_notMem_eq, nsmul_eq_mul]

omit [∀ i, NeZero (n i)] in
/-- **Constant cochains are coclosed**: `d* c = 0`. -/
theorem codiff_funLeft_dirs (c : Set.powersetCard ι (k + 1) → K) :
    codiff (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k
      (LinearMap.funLeft K K CubicalCell.dirs c) = 0 := by
  apply extend_injective
  rw [extend_codiff, map_zero]
  ext x I
  rw [totalCodiff_apply, Pi.zero_apply, Pi.zero_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases h : #(insert j I) = k + 1
  · rw [extend_apply_of_card_eq _ _ h, extend_apply_of_card_eq _ _ h]
    simp
  · rw [extend_apply_of_card_ne _ _ h, extend_apply_of_card_ne _ _ h, sub_self, mul_zero]

/-- **Exact cochains are orthogonal to harmonic ones** for the counting pairing. -/
theorem sum_coboundary_mul_funLeft_dirs (v : CubicalCell (∀ i, ZMod (n i)) ι k → K)
    (c : Set.powersetCard ι (k + 1) → K) :
    ∑ σ, coboundary (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k v σ * c σ.dirs = 0 := by
  have := sum_coboundary_mul (e := fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) v
    (LinearMap.funLeft K K CubicalCell.dirs c)
  simp only [codiff_funLeft_dirs, Pi.zero_apply, mul_zero, sum_const_zero] at this
  exact this

variable [CharZero K]

/-- **Closed cochains are exact plus harmonic.** -/
theorem cocycles_eq_coboundaries_sup_harmonic :
    cocycles K (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k =
      coboundaries K (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k ⊔
        LinearMap.range (LinearMap.funLeft K K (CubicalCell.dirs (X := ∀ i, ZMod (n i))
          (ι := ι) (k := k))) := by
  refine le_antisymm (fun u hu ↦ ?_) (sup_le coboundaries_le_cocycles ?_)
  · -- `u - harm` is closed with vanishing periods, `harm` the constant with the periods of `u`
    set c : Set.powersetCard ι k → K := fun I ↦ periods 0 u I / ∏ i ∈ (I : Finset ι), n i
    have hvol : ∀ I : Set.powersetCard ι k, (∏ i ∈ (I : Finset ι), (n i : K)) ≠ 0 := fun I ↦
      prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (NeZero.ne (n i))
    have hclosed : u - LinearMap.funLeft K K CubicalCell.dirs c ∈
        cocycles K (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k := by
      rw [mem_cocycles_iff] at hu ⊢
      rw [map_sub, hu, coboundary_funLeft_dirs, sub_zero]
    have hper : periods 0 (u - LinearMap.funLeft K K CubicalCell.dirs c) = 0 := by
      ext I
      rw [map_sub, Pi.sub_apply, periods_funLeft_dirs, Pi.zero_apply, sub_eq_zero]
      simp only [c]
      push_cast
      rw [mul_div_cancel₀ _ (hvol I)]
    have hex := (mem_coboundaries_iff_periods_eq_zero hclosed).2 hper
    rw [← sub_add_cancel u (LinearMap.funLeft K K CubicalCell.dirs c)]
    exact Submodule.add_mem_sup hex (LinearMap.mem_range_self _ _)
  · rintro _ ⟨c, rfl⟩
    rw [mem_cocycles_iff]
    exact coboundary_funLeft_dirs c

/-- **Exact and harmonic cochains are independent**: a constant cochain with vanishing periods is
zero. -/
theorem disjoint_coboundaries_harmonic :
    Disjoint (coboundaries K (fun i ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k)
      (LinearMap.range (LinearMap.funLeft K K (CubicalCell.dirs (X := ∀ i, ZMod (n i))
        (ι := ι) (k := k)))) := by
  rw [Submodule.disjoint_def]
  rintro _ hex ⟨c, rfl⟩
  have h := periods_eq_zero_of_mem_coboundaries 0 hex
  have hc : c = 0 := by
    ext I
    have := congrFun h I
    rw [periods_funLeft_dirs, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left
      (Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun i _ ↦ NeZero.ne (n i)))
  rw [hc, map_zero]

end CubicalCochain
