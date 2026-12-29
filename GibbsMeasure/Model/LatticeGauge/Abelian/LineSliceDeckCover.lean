/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceBasisCover
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedCover

/-!
# The weakened covariance root under finite torus covers at every parameter

For `N ∣ P` and odd `L` the fluctuation indices `{e_i^y} ∪ {δ_b}` of the cover `(ℤ/L P)^ι` reduce
to those of `(ℤ/L N)^ι` (`sliceIndexReduce`, QED3.tex 31a47c5 l.6339–6342). The deck
translations of the cover act on the indices by the signed permutation of the basis
(`sliceBasisSignedPerm`) at the trivial sign change, with no signs: `e_i^y ↦ e_i^{y + N v}`,
`δ_b ↦ δ_{b + L N v}`. This file proves that the fibres of the reduction are exactly the deck
orbits, and that the weakened covariance root `C_k^{1/2}(s)` (eq:photon-weakened-definitions
l.6052–6058) at the pulled-back parameters `p^* s = s ∘ torusReduce` (l.12953) is deck covariant
("parameter covariance", l.12959–12960) and so intertwines with its periodic image
(eq:rgcov-signed-image-kernel l.12963–12967 at the character `χ = 1`) at EVERY parameter `s`.

* `linkMap_blockSymm_one`, `sliceBasisSignedPerm_one_left`, `sliceBasisSignedPerm_one_right_inl`:
  the deck translations of the indices;
* `sliceIndexReduce_sliceBasisSignedPerm_one`,
  `exists_eq_sliceBasisSignedPerm_of_sliceIndexReduce_eq`, `sliceIndexReduce_surjective`: the
  reduction is onto and its fibres are the deck orbits;
* `weakenedSliceCovarianceRoot_comp_torusReduce_sliceBasisSignedPerm`: deck covariance of
  `C_k^{1/2}(p^* s)`;
* `sum_weakenedSliceCovarianceRoot_comp_torusReduce_eq`,
  `weakenedSliceCovarianceRoot_mulVec_comp_sliceIndexReduce`: its fibre sums and the intertwining;
* `exists_section_weakenedSliceCovarianceRoot_cover_witness`: the hypotheses at a non-trivial
  cover.

Away from `s = 1` the periodic image is NOT SHOWN EQUAL to the smaller torus's own weakened root
(the print claims equality only at full strength, l.12977–12978); not shown different either.
-/

@[expose] public section

open Finset Matrix AffineSignedPerm

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*}

section Deck

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **Without sign changes the link map of `blockSymm L 1 a` is the translation by `L a`.** -/
theorem linkMap_blockSymm_one (a : ι → ℤ) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    linkMap (Pi.single · 1)
        (MulAction.toPerm (blockSymm L 1 a) : Equiv.Perm (ι → ZMod (L * N)))
        (1 : SignedPerm ι).right (fun i ↦ (1 : SignedPerm ι).left ((1 : SignedPerm ι).right i)) l =
      ⟨l.site + fun i ↦ (L : ZMod (L * N)) * (a i : ZMod (L * N)), l.dir⟩ := by
  simp only [linkMap_apply, MulAction.toPerm_apply, blockSymm_translation_smul,
    SemidirectProduct.one_left, SemidirectProduct.one_right, Pi.one_apply, Equiv.Perm.coe_one,
    id_eq, edgeLink, ↓reduceIte]

/-- **At the trivial sign change with signs `1` the signed permutation of the basis has no
signs.** -/
theorem sliceBasisSignedPerm_one_left (hL : Odd L) (a : ι → ℤ) :
    (sliceBasisSignedPerm N hL (r := 1) rfl a (1 : κ → ℤˣ)).left = 1 := by
  funext Υ
  rcases Υ with c | f
  · simp [sliceBasisSignedPerm]
  · simp [sliceBasisSignedPerm]

/-- **At the trivial sign change the signed permutation of the basis translates the blocks**:
`e_i^y ↦ e_i^{y + a}`. -/
theorem sliceBasisSignedPerm_one_right_inl (hL : Odd L) (a : ι → ℤ) (y : ι → ZMod N) (i : κ) :
    (sliceBasisSignedPerm N hL (r := 1) rfl a (1 : κ → ℤˣ)).right (.inl (y, i)) =
      .inl (y + fun j ↦ (a j : ZMod N), i) := by
  simp only [sliceBasisSignedPerm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, MulAction.toPerm_apply, blockSymm_one_one_smul]

/-- **The deck translations of the cover fix the reduction of the fluctuation indices**: the
translation by `N v` of the indices of `(ℤ/P)^ι` (`sliceBasisSignedPerm` at the trivial sign
change, signs `1`) does not change `sliceIndexReduce`. -/
theorem sliceIndexReduce_sliceBasisSignedPerm_one (hL : Odd L) (h : N ∣ P) (v : ι → ℤ)
    (Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P) :
    sliceIndexReduce κ hL h ((sliceBasisSignedPerm P hL (r := 1) rfl
      (fun i ↦ (N : ℤ) * v i) (1 : κ → ℤˣ)).right Υ) = sliceIndexReduce κ hL h Υ := by
  rcases Υ with ⟨y, i⟩ | f
  · rw [sliceBasisSignedPerm_one_right_inl]
    simp only [sliceIndexReduce, Sum.map_inl, map_add, Sum.inl.injEq, Prod.mk.injEq, and_true]
    conv_rhs => rw [← add_zero (torusReduce ι h y)]
    congr 1
    funext j
    simp only [torusReduce_apply, Pi.zero_apply, map_intCast, Int.cast_mul, Int.cast_natCast,
      map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · simp only [sliceIndexReduce, sliceBasisSignedPerm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.Perm.subtypePerm_apply, Sum.inr.injEq, Subtype.mk.injEq, linkMap_blockSymm_one,
      LatticeLink.mk.injEq, map_add, and_true]
    conv_rhs => rw [← add_zero (torusReduce ι (mul_dvd_mul_left L h) f.1.site)]
    congr 1
    funext j
    simp only [torusReduce_apply, Pi.zero_apply, map_mul, map_natCast, map_intCast, Int.cast_mul,
      Int.cast_natCast]
    rw [← mul_assoc, ← Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- **The fibres of the reduction of the fluctuation indices are the deck orbits**: indices with
the same reduction differ by the translation by `N v` for some `v : ι → ℤ` (blocks of odd side
`L`, `N ∣ P`). -/
theorem exists_eq_sliceBasisSignedPerm_of_sliceIndexReduce_eq (hL : Odd L) (h : N ∣ P)
    {Υ₁ Υ₂ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P}
    (he : sliceIndexReduce κ hL h Υ₁ = sliceIndexReduce κ hL h Υ₂) :
    ∃ v : ι → ℤ, Υ₁ = (sliceBasisSignedPerm P hL (r := 1) rfl (fun i ↦ (N : ℤ) * v i)
      (1 : κ → ℤˣ)).right Υ₂ := by
  rcases Υ₁ with ⟨y₁, i₁⟩ | f₁ <;> rcases Υ₂ with ⟨y₂, i₂⟩ | f₂
  · simp only [sliceIndexReduce, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq] at he
    obtain ⟨k, hk⟩ := exists_eq_add_of_torusReduce_eq h he.1
    refine ⟨fun i ↦ (k i : ℤ), ?_⟩
    rw [sliceBasisSignedPerm_one_right_inl, hk, he.2]
    congr 3
    funext j
    push_cast
    ring
  · simp [sliceIndexReduce] at he
  · simp [sliceIndexReduce] at he
  · simp only [sliceIndexReduce, Sum.map_inr, Sum.inr.injEq, Subtype.mk.injEq,
      LatticeLink.mk.injEq] at he
    obtain ⟨k, hk⟩ := exists_eq_add_of_torusReduce_eq (mul_dvd_mul_left L h) he.1
    refine ⟨fun i ↦ (k i : ℤ), ?_⟩
    simp only [sliceBasisSignedPerm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.Perm.subtypePerm_apply, Sum.inr.injEq, linkMap_blockSymm_one]
    refine Subtype.ext (LatticeLink.ext ?_ he.2)
    change f₁.1.site = f₂.1.site + fun i ↦ (L : ZMod (L * P)) * (((N : ℤ) * (k i : ℤ) : ℤ) :
      ZMod (L * P))
    rw [hk]
    congr 1
    funext j
    push_cast
    ring

/-- **The reduction of the fluctuation indices is onto** (blocks of odd side `L`, `N ∣ P`). -/
theorem sliceIndexReduce_surjective (hL : Odd L) (h : N ∣ P) :
    Function.Surjective (sliceIndexReduce (ι := ι) κ hL h) := by
  rintro (⟨y, i⟩ | f)
  · obtain ⟨y', rfl⟩ := torusReduce_surjective (ι := ι) h y
    exact ⟨.inl (y', i), rfl⟩
  · obtain ⟨x', hx'⟩ := torusReduce_surjective (ι := ι) (mul_dvd_mul_left L h) f.1.site
    obtain ⟨l', hl⟩ : ∃ l' : LatticeLink (ι → ZMod (L * P)) ι,
        (⟨torusReduce ι (mul_dvd_mul_left L h) l'.site, l'.dir⟩ :
          LatticeLink (ι → ZMod (L * N)) ι) = f.1 :=
      ⟨⟨x', f.1.dir⟩, LatticeLink.ext hx' rfl⟩
    have hface : IsFaceLink L P l' := (isFaceLink_torusReduce_iff h l').1 (by rw [hl]; exact f.2.1)
    have hnc : l' ∉ centralLinks ι L P := fun hc ↦
      f.2.2 (by rw [← hl]; exact (mem_centralLinks_iff_torusReduce hL h l').2 hc)
    refine ⟨.inr ⟨l', hface, hnc⟩, ?_⟩
    simp only [sliceIndexReduce, Sum.map_inr]
    exact congrArg Sum.inr (Subtype.ext hl)

end Deck

section Root

variable {M K K' : ℕ} [NeZero K'] [Fintype κ]

/-- **The weakened covariance root at pulled-back parameters is invariant under the deck
translations** (QED3.tex 31a47c5 l.12959–12960, "parameter covariance"; the covariance of
eq:photon-weakened-definitions l.6056–6058 under translations, with the parameters transformed
as well): on the cover `(ℤ/L P)^ι`, `P = M K'`, at the parameters `s ∘ p` pulled back from the
labels of `(ℤ/K)^ι`, `K ∣ K'`, the kernel is unchanged when both indices move by `M K v`.
WEAKER THAN THE PRINT: nothing; odd `L`, `M`, `K'` are the odd tori of l.12926. -/
theorem weakenedSliceCovarianceRoot_comp_torusReduce_sliceBasisSignedPerm (hP : M * K' = P)
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') (hK : K ∣ K') (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K) → ℂ) (v : ι → ℤ)
    (Υ Υ' : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P) :
    weakenedSliceCovarianceRoot L M K' k b (fun x ↦ s (torusReduce ι hK x))
        ((sliceBasisSignedPerm P hL (r := 1) rfl (fun i ↦ ((M * K : ℕ) : ℤ) * v i)
          (1 : κ → ℤˣ)).right Υ)
        ((sliceBasisSignedPerm P hL (r := 1) rfl (fun i ↦ ((M * K : ℕ) : ℤ) * v i)
          (1 : κ → ℤˣ)).right Υ') =
      weakenedSliceCovarianceRoot L M K' k b (fun x ↦ s (torusReduce ι hK x)) Υ Υ' := by
  have ht : ∀ i, blockSignChange ι L (1 : SignedPerm ι).left (b i) =
      (((1 : κ → ℤˣ) i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L)) := fun i ↦ by
    rw [SemidirectProduct.one_left, blockSignChange_one]
    simp
  have ha : (M : ℤ) • (fun i ↦ (K : ℤ) * v i) + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
      (1 : SignedPerm ι) • (fun _ ↦ ((M / 2 : ℕ) : ℤ)) = fun i ↦ ((M * K : ℕ) : ℤ) * v i := by
    rw [one_smul, add_sub_cancel_right]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h := weakenedSliceCovarianceRoot_sliceBasisSignedPerm hP hL hM hK' (r := 1) rfl
    (fun i ↦ (K : ℤ) * v i) k b 1 ht (fun x ↦ s (torusReduce ι hK x)) Υ Υ'
  rw [ha, sliceBasisSignedPerm_one_left] at h
  simp only [torusReduce_blockSymm_one_one_smul, Pi.one_apply, Units.val_one, Int.cast_one,
    one_mul] at h
  exact h

variable [DecidableEq κ]

/-- **The fibre sums of the weakened root at pulled-back parameters depend on the row only
through its reduction** (QED3.tex 31a47c5 l.12959–12960): for rows `Υ₁`, `Υ₂` of the cover with
the same reduction, the sums over the columns above a column `j` of `(ℤ/L N)^ι` agree. WEAKER THAN
THE PRINT: nothing. -/
theorem sum_weakenedSliceCovarianceRoot_comp_torusReduce_eq (hN : M * K = N) (hP : M * K' = P)
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') (hK : K ∣ K') (h : N ∣ P) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K) → ℂ)
    {Υ₁ Υ₂ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P}
    (he : sliceIndexReduce κ hL h Υ₁ = sliceIndexReduce κ hL h Υ₂)
    (j : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    ∑ t with sliceIndexReduce κ hL h t = j,
        weakenedSliceCovarianceRoot L M K' k b (fun x ↦ s (torusReduce ι hK x)) Υ₁ t =
      ∑ t with sliceIndexReduce κ hL h t = j,
        weakenedSliceCovarianceRoot L M K' k b (fun x ↦ s (torusReduce ι hK x)) Υ₂ t := by
  subst hN
  obtain ⟨v, rfl⟩ := exists_eq_sliceBasisSignedPerm_of_sliceIndexReduce_eq hL h he
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (sliceBasisSignedPerm P hL (r := 1) rfl
    (fun i ↦ ((M * K : ℕ) : ℤ) * v i) (1 : κ → ℤˣ)).right.symm _ _ fun t ↦ ?_
  obtain ⟨t, rfl⟩ := (sliceBasisSignedPerm P hL (r := 1) rfl
    (fun i ↦ ((M * K : ℕ) : ℤ) * v i) (1 : κ → ℤˣ)).right.surjective t
  rw [Equiv.symm_apply_apply, sliceIndexReduce_sliceBasisSignedPerm_one,
    weakenedSliceCovarianceRoot_comp_torusReduce_sliceBasisSignedPerm hP hL hM hK' hK]

/-- **The weakened root at pulled-back parameters intertwines with its periodic image**
(QED3.tex 31a47c5 l.12953–12967 at `O = C_k^{1/2}(s)`, eq:photon-weakened-definitions
l.6056–6058, in the fluctuation coordinates of l.6339–6342): on the cover, at `p^* s =
s ∘ torusReduce`, `C^{1/2}(p^* s)` maps the pullback `ζ ∘ sliceIndexReduce` of coordinates on
`(ℤ/L N)^ι` to the pullback of `C̃(s) ζ`, `C̃(s) = periodize σ (sliceIndexReduce) 1 C^{1/2}(p^* s)`
the periodic image kernel at any section `σ` (eq:rgcov-signed-image-kernel l.12963–12967 at the
character `χ = 1`), at EVERY parameter `s`. WEAKER THAN THE PRINT: nothing; odd `L`, `M`, `K'` are
the odd tori of l.12926. STRONGER: every `K ∣ K'` (the print takes `J` odd). NOT SHOWN EQUAL to
the smaller torus's own `C^{1/2}(s)` away from `s = 1` (the print claims equality only at full
strength, l.12977–12978); not shown different either; at `s = 1`:
`periodize_weakenedSliceCovarianceRoot_one`. -/
theorem weakenedSliceCovarianceRoot_mulVec_comp_sliceIndexReduce (hN : M * K = N)
    (hP : M * K' = P) (hL : Odd L) (hM : Odd M) (hK' : Odd K') (hK : K ∣ K') (h : N ∣ P) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K) → ℂ)
    (σ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ : ∀ Υ, sliceIndexReduce κ hL h (σ Υ) = Υ)
    (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ) :
    weakenedSliceCovarianceRoot L M K' k b (fun x ↦ s (torusReduce ι hK x)) *ᵥ
        (fun Υ ↦ ζ (sliceIndexReduce κ hL h Υ)) =
      fun Υ ↦ (periodize σ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M K' k b (fun x ↦ s (torusReduce ι hK x))) *ᵥ ζ)
        (sliceIndexReduce κ hL h Υ) := by
  refine mulVec_comp_eq_periodize_mulVec_comp σ (sliceIndexReduce κ hL h) (sliceIndexReduce κ hL h)
    (weakenedSliceCovarianceRoot L M K' k b (fun x ↦ s (torusReduce ι hK x))) (fun Υ j ↦ ?_) ζ
  exact sum_weakenedSliceCovarianceRoot_comp_torusReduce_eq hN hP hL hM hK' hK h k b s
    (hσ (sliceIndexReduce κ hL h Υ)).symm j

end Root

/-- **Witness: the hypotheses of the intertwining at every parameter and of the full-strength
identity hold jointly at a non-trivial cover** (QED3.tex 31a47c5 l.12953–12967, l.12977–12978):
`ι = Fin 2`, blocks of side `L = 3`, `M = 3`, the smaller torus `N = M K = 3` (`K = 1`), the
cover `P = M K' = 9` (`K' = 3 ≠ K`), every level `k`, every basis `b` of `ker τ_0` (one exists,
`stdOrthonormalBasis`) and every parameter `s`: there is a section `σ` of the reduction of the
fluctuation indices, at which the weakened root at `p^* s` intertwines with its periodic image
and the periodic image of the root at full strength is the smaller torus's root at full
strength. It does NOT show: that the periodic image at `s ≠ 1` equals, or differs from, the
smaller torus's own weakened root; any value of an entry; a cover with `J` odd and `J > 3`. -/
theorem exists_section_weakenedSliceCovarianceRoot_cover_witness {κ : Type*} [Fintype κ]
    [DecidableEq κ] (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 2) 3))
    (s : (Fin 2 → ZMod 1) → ℂ) :
    ∃ σ : (Fin 2 → ZMod 3) × κ ⊕ NoncentralFace (Fin 2) 3 3 →
        (Fin 2 → ZMod 9) × κ ⊕ NoncentralFace (Fin 2) 3 9,
      (∀ Υ, sliceIndexReduce κ (⟨1, rfl⟩ : Odd 3) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9) (σ Υ) = Υ) ∧
      (∀ ζ : (Fin 2 → ZMod 3) × κ ⊕ NoncentralFace (Fin 2) 3 3 → ℂ,
        weakenedSliceCovarianceRoot 3 3 3 k b (fun x ↦ s (torusReduce (Fin 2) (one_dvd 3) x)) *ᵥ
            (fun Υ ↦ ζ (sliceIndexReduce κ (⟨1, rfl⟩ : Odd 3) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9) Υ)) =
          fun Υ ↦ (periodize σ (sliceIndexReduce κ (⟨1, rfl⟩ : Odd 3) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9)) 1
              (weakenedSliceCovarianceRoot 3 3 3 k b
                (fun x ↦ s (torusReduce (Fin 2) (one_dvd 3) x))) *ᵥ ζ)
            (sliceIndexReduce κ (⟨1, rfl⟩ : Odd 3) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9) Υ)) ∧
      periodize σ (sliceIndexReduce κ (⟨1, rfl⟩ : Odd 3) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9)) 1
          (weakenedSliceCovarianceRoot 3 3 3 k b 1) =
        weakenedSliceCovarianceRoot 3 3 1 k b 1 := by
  have hs := sliceIndexReduce_surjective (ι := Fin 2) (κ := κ) (⟨1, rfl⟩ : Odd 3)
    (⟨3, rfl⟩ : (3 : ℕ) ∣ 9)
  refine ⟨Function.surjInv hs, Function.surjInv_eq hs, fun ζ ↦ ?_, ?_⟩
  · exact weakenedSliceCovarianceRoot_mulVec_comp_sliceIndexReduce (L := 3) (N := 3) (P := 9)
      (M := 3) (K := 1) (K' := 3) rfl rfl ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ (one_dvd 3) ⟨3, rfl⟩ k b s
      (Function.surjInv hs) (Function.surjInv_eq hs) ζ
  · exact periodize_weakenedSliceCovarianceRoot_one (L := 3) (N := 3) (P := 9) (M := 3) (K := 1)
      (K' := 3) ⟨1, rfl⟩ ⟨3, rfl⟩ k b (Function.surjInv hs) (Function.surjInv_eq hs)

end LatticeGauge.Abelian
