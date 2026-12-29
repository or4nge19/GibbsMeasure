/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.FreeNet
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InfiniteCluster
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph

/-!
# Reblocking the cubes of a discrete torus

Group the cubes of the torus `(ℤ/LN')^ι` into blocks of `Lᵈ` cubes, the cube `x` lying in the block
`torusCoarse L N' x = ⌊x / L⌋` of the coarse torus `(ℤ/N')^ι`. Reduction mod `LN'` followed by
blocking is blocking followed by reduction mod `N'` (`torusCoarse_intCast`), so the scaling of the
linear size on `ℤ^ι` (`treeLength_coarse_le`) passes to the torus: the blocks `X'` met by `X` have
`L d(X') ≤ d(X)`, for networks inside the cubes (`torusTreeLength_coarse_le`, CMP 116 (1.31)) and
for free networks (`torusFreeTreeLength_coarse_le`, [RN1, eq:polymer-reblock-tree]). Every block has
`Lᵈ` cubes (`card_filter_torusCoarse_le`), so the cubes over `Y` number at most `Lᵈ |Y|`
(`card_filter_torusCoarse_mem_le`); in fact every block has exactly `Lᵈ` cubes
(`card_filter_torusCoarse_eq`), and a unit step leaves a block only from its last layer
(`val_mod_eq_of_torusCoarse_add_single_ne`, `val_mod_eq_zero_of_torusCoarse_sub_single_ne`), which
holds at most `L^{d-1}` cubes (`card_filter_torusCoarse_val_mod_eq_le`). A unit step moves the block
by zero or one unit step (`torusCoarse_add_single`, `torusCoarse_eq_or_adj`), so the blocks met by a
wall-connected set are wall-connected (`connected_induce_image_torusCoarse`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), App. B.
-/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped ENNReal NNReal Finset

namespace EuclideanSpace

variable {ι : Type*} {L N' : ℕ}

/-- **The block of a cube of the torus** `(ℤ/LN')^ι`: `⌊x / L⌋` in `(ℤ/N')^ι`. -/
def torusCoarse (L N' : ℕ) (x : ι → ZMod (L * N')) : ι → ZMod N' :=
  fun i ↦ (((x i).val / L : ℕ) : ZMod N')

/-- **Blocking commutes with the reduction**: for `n ∈ ℤ`, the block of `n mod LN'` is
`⌊n / L⌋ mod N'`. -/
theorem torusCoarse_intCast [NeZero L] [NeZero N'] (n : ι → ℤ) :
    torusCoarse L N' (fun i ↦ (n i : ZMod (L * N'))) = fun i ↦ ((n i / (L : ℤ) : ℤ) : ZMod N') := by
  funext i
  have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hv : (((n i : ZMod (L * N')).val : ℕ) : ℤ) = n i % ((L * N' : ℕ) : ℤ) := ZMod.val_intCast _
  have hdiv : n i / (L : ℤ) = n i % ((L * N' : ℕ) : ℤ) / L + n i / ((L * N' : ℕ) : ℤ) * N' := by
    have hn : n i = n i % ((L * N' : ℕ) : ℤ) + (n i / ((L * N' : ℕ) : ℤ) * N') * L := by
      have := Int.mul_ediv_add_emod (n i) ((L * N' : ℕ) : ℤ)
      push_cast at this ⊢
      linarith
    conv_lhs => rw [hn]
    rw [Int.add_mul_ediv_right _ _ hL]
  simp only [torusCoarse]
  rw [hdiv, ← hv]
  push_cast
  rw [ZMod.natCast_self, mul_zero, add_zero]
  norm_cast

/-- **A unit step moves the block by zero or one unit step.** -/
theorem torusCoarse_add_single [DecidableEq ι] [NeZero L] [NeZero N'] (x : ι → ZMod (L * N'))
    (l : ι) :
    torusCoarse L N' (x + Pi.single l 1) = torusCoarse L N' x ∨
      torusCoarse L N' (x + Pi.single l 1) = torusCoarse L N' x + Pi.single l 1 := by
  have key : ((((x l + 1).val / L : ℕ)) : ZMod N') = ((x l).val / L : ℕ) ∨
      ((((x l + 1).val / L : ℕ)) : ZMod N') = ((x l).val / L : ℕ) + 1 := by
    have hv := ZMod.val_lt (x l)
    have hval : (x l + 1).val = ((x l).val + 1) % (L * N') := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rcases Nat.lt_or_ge ((x l).val + 1) (L * N') with h | h
    · rw [hval, Nat.mod_eq_of_lt h, Nat.succ_div]
      split_ifs <;> simp
    · right
      have heq : (x l).val + 1 = L * N' := le_antisymm (by omega) h
      rw [hval, heq, Nat.mod_self, Nat.zero_div, Nat.cast_zero]
      obtain ⟨M, hM⟩ : ∃ M, N' = M + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N')
      have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
      have hdiv : (x l).val / L = M := by
        generalize (x l).val = v at heq
        rw [hM, mul_add, mul_one] at heq
        apply Nat.div_eq_of_lt_le
        · rw [mul_comm M L]
          generalize L * M = a at heq ⊢
          omega
        · rw [add_mul, one_mul, mul_comm M L]
          generalize L * M = a at heq ⊢
          omega
      rw [hdiv]
      have h1 : ((M : ℕ) : ZMod N') + 1 = ((M + 1 : ℕ) : ZMod N') := by push_cast; ring
      rw [h1, ← hM, ZMod.natCast_self]
  rcases key with h | h
  · left
    funext i
    by_cases hi : i = l
    · subst hi
      simpa [torusCoarse] using h
    · simp [torusCoarse, hi]
  · right
    funext i
    by_cases hi : i = l
    · subst hi
      simpa [torusCoarse] using h
    · simp [torusCoarse, hi]

/-- **Adjacent cubes lie in the same or in adjacent blocks.** -/
theorem torusCoarse_eq_or_adj [DecidableEq ι] [NeZero L] [NeZero N']
    {x y : ι → ZMod (L * N')}
    (h : (cubeWallGraph ι (ZMod (L * N'))).Adj x y) :
    torusCoarse L N' x = torusCoarse L N' y ∨
      (cubeWallGraph ι (ZMod N')).Adj
        (torusCoarse L N' x) (torusCoarse L N' y) := by
  have step : ∀ (x : ι → ZMod (L * N')) (l : ι),
      torusCoarse L N' (x + Pi.single l 1) = torusCoarse L N' x ∨
        (cubeWallGraph ι (ZMod N')).Adj
          (torusCoarse L N' x) (torusCoarse L N' (x + Pi.single l 1)) := by
    intro x l
    by_cases he : torusCoarse L N' (x + Pi.single l 1) = torusCoarse L N' x
    · exact Or.inl he
    · refine Or.inr ((addCayley_adj_iff_neg_add_mem _).2 ⟨he, Or.inl ⟨l, ?_⟩⟩)
      rcases torusCoarse_add_single x l with h | h
      · exact absurd h he
      · rw [h]
        abel
  obtain ⟨-, hmem⟩ := (addCayley_adj_iff_neg_add_mem _).1 h
  rcases hmem with ⟨l, hl⟩ | ⟨l, hl⟩
  · have hy : y = x + Pi.single l 1 := by
      rw [show (Pi.single l (1 : ZMod (L * N')) : ι → ZMod (L * N')) = -x + y from hl]
      abel
    subst hy
    exact (step x l).imp Eq.symm id
  · have hx : x = y + Pi.single l 1 := by
      rw [show (Pi.single l (1 : ZMod (L * N')) : ι → ZMod (L * N')) = -(-x + y) from hl]
      abel
    subst hx
    exact (step y l).imp id fun h ↦ h.symm

variable [Fintype ι]

/-- **Reblocking on the torus** ([RN1, eq:polymer-reblock-tree], CMP 116 (1.31)): the blocks met by
`X` have `d(X') ≤ L⁻¹ d(X)`. -/
theorem torusTreeLength_coarse_le [NeZero L] [NeZero N'] (X : Finset (ι → ZMod (L * N'))) :
    torusTreeLength N' (X.image (torusCoarse L N')) ≤
      (L : ℝ≥0∞)⁻¹ * torusTreeLength (L * N') X := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h0 : (L : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top L)
  have h1 : (L : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast NeZero.ne L)
  have key : ∀ Z : Finset (ι → ℤ), Z.image (fun n i ↦ (n i : ZMod (L * N'))) = X →
      torusTreeLength N' (X.image (torusCoarse L N')) ≤
        (L : ℝ≥0∞)⁻¹ * treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' Z) := by
    intro Z hZ
    have hZ' : (Z.image fun k i ↦ k i / (L : ℤ)).image (fun n i => (n i : ZMod N')) =
        X.image (torusCoarse L N') := by
      subst hZ
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun n _ ↦ (torusCoarse_intCast n).symm
    exact (torusTreeLength_le hZ').trans (treeLength_coarse_le hL Z)
  have hT : torusTreeLength (L * N') X = ⨅ (Z : Finset (ι → ℤ))
      (_ : Z.image (fun n i ↦ (n i : ZMod (L * N'))) = X),
      treeLength (⋃ n ∈ Z, unitCube n) (unitCube '' (Z : Set (ι → ℤ))) := rfl
  rw [hT, ENNReal.mul_iInf_of_ne h0 h1]
  refine le_iInf fun Z ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h0 h1]
  exact le_iInf fun hZ ↦ key Z hZ

/-- **Reblocking for free networks** ([RN1, eq:polymer-reblock-tree]): the blocks met by `X` have
`d_free(X') ≤ L⁻¹ d_free(X)`. A free network meeting the cubes of a lift of `X`, scaled by `L⁻¹`,
meets the blocks of the corresponding lift of `X'`. -/
theorem torusFreeTreeLength_coarse_le [NeZero L] [NeZero N'] (X : Finset (ι → ZMod (L * N'))) :
    torusFreeTreeLength N' (X.image (torusCoarse L N')) ≤
      (L : ℝ≥0∞)⁻¹ * torusFreeTreeLength (L * N') X := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h0 : (L : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top L)
  have h1 : (L : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast NeZero.ne L)
  have hL₀ : (L : ℝ≥0) ≠ 0 := by exact_mod_cast hL.ne'
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := (L : ℝ)⁻¹ • LinearMap.id
  have hf_apply : ⇑f = ((L : ℝ)⁻¹ • ·) := rfl
  have hf : LipschitzWith (L : ℝ≥0)⁻¹ f := by
    have := lipschitzWith_smul (β := EuclideanSpace ℝ ι) ((L : ℝ)⁻¹)
    rwa [nnnorm_inv, Real.nnnorm_natCast] at this
  have key : ∀ Z : Finset (ι → ℤ), Z.image (fun n i ↦ (n i : ZMod (L * N'))) = X →
      torusFreeTreeLength N' (X.image (torusCoarse L N')) ≤
        (L : ℝ≥0∞)⁻¹ * treeLength univ (unitCube '' (Z : Set (ι → ℤ))) := by
    intro Z hZ
    have hZ' : (Z.image fun k i ↦ k i / (L : ℤ)).image (fun n i => (n i : ZMod N')) =
        X.image (torusCoarse L N') := by
      subst hZ
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun n _ ↦ (torusCoarse_intCast n).symm
    refine (torusFreeTreeLength_le_treeLength hZ').trans ?_
    calc treeLength univ (unitCube '' ((Z.image fun k i ↦ k i / (L : ℤ) : Finset (ι → ℤ)) :
          Set (ι → ℤ)))
        ≤ treeLength (f '' univ) ((f '' ·) '' (unitCube '' (Z : Set (ι → ℤ)))) := by
          refine treeLength_le_treeLength (subset_univ _) ?_
          rintro _ ⟨n, hn, rfl⟩
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
          exact ⟨f '' unitCube k, mem_image_of_mem _ (mem_image_of_mem _ hk),
            hf_apply ▸ image_inv_smul_unitCube_subset hL k⟩
      _ ≤ ((L : ℝ≥0)⁻¹ : ℝ≥0) * treeLength univ (unitCube '' (Z : Set (ι → ℤ))) :=
          treeLength_image_le f.toAffineMap (inv_ne_zero hL₀) hf
      _ = (L : ℝ≥0∞)⁻¹ * treeLength univ (unitCube '' (Z : Set (ι → ℤ))) := by
          rw [ENNReal.coe_inv hL₀, ENNReal.coe_natCast]
  have hT : torusFreeTreeLength (L * N') X = ⨅ (Z : Finset (ι → ℤ))
      (_ : Z.image (fun n i ↦ (n i : ZMod (L * N'))) = X),
      treeLength univ (unitCube '' (Z : Set (ι → ℤ))) := rfl
  rw [hT, ENNReal.mul_iInf_of_ne h0 h1]
  refine le_iInf fun Z ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h0 h1]
  exact le_iInf fun hZ ↦ key Z hZ

/-- **Each block holds at most `Lᵈ` cubes.** -/
theorem card_filter_torusCoarse_le [DecidableEq ι] [NeZero L] [NeZero N'] (y : ι → ZMod N') :
    (Finset.univ.filter fun x : ι → ZMod (L * N') ↦ torusCoarse L N' x = y).card ≤
      L ^ Fintype.card ι := by
  classical
  have hsub : (Finset.univ.filter fun x : ι → ZMod (L * N') ↦ torusCoarse L N' x = y) ⊆
      (Finset.univ : Finset (ι → Fin L)).image
        fun k i ↦ (((L * (y i).val + k i : ℕ)) : ZMod (L * N')) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_image]
    refine ⟨fun i ↦ ⟨(x i).val % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩,
      Finset.mem_univ _, funext fun i ↦ ?_⟩
    have hyi := congrFun hx.2 i
    simp only [torusCoarse] at hyi
    have hlt : (x i).val / L < N' := Nat.div_lt_of_lt_mul (ZMod.val_lt (x i))
    have hval : (x i).val / L = (y i).val := by
      rw [← hyi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp only
    rw [← hval, Nat.div_add_mod, ZMod.natCast_zmod_val]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ι → Fin L)).card := Finset.card_image_le
    _ = L ^ Fintype.card ι := by simp

/-- **The cubes over a set `Y` of blocks**: at most `Lᵈ |Y|`. -/
theorem card_filter_torusCoarse_mem_le [DecidableEq ι] [NeZero L] [NeZero N']
    (Y : Finset (ι → ZMod N')) :
    (Finset.univ.filter fun x : ι → ZMod (L * N') ↦ torusCoarse L N' x ∈ Y).card ≤
      L ^ Fintype.card ι * Y.card := by
  refine (Finset.card_le_mul_card_image (f := torusCoarse L N') _ _ fun y _ ↦ ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  · refine (Finset.card_le_card fun x hx ↦ ?_).trans (card_filter_torusCoarse_le (L := L) y)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 hx).2

/-- **The blocks met by a wall-connected set of cubes are wall-connected.** -/
theorem connected_induce_image_torusCoarse [DecidableEq ι] [NeZero L] [NeZero N']
    {X : Finset (ι → ZMod (L * N'))}
    (hX : ((cubeWallGraph ι (ZMod (L * N'))).induce
      (X : Set (ι → ZMod (L * N')))).Connected) :
    ((cubeWallGraph ι (ZMod N')).induce
      ((X.image (torusCoarse L N') : Finset (ι → ZMod N')) : Set (ι → ZMod N'))).Connected := by
  rw [Finset.coe_image]
  exact hX.induce_image_of_forall_adj fun _ _ _ _ h ↦ torusCoarse_eq_or_adj h

/-- **The functions with a prescribed value at one coordinate**: `|α|^{|ι| - 1}` of them. -/
theorem card_filter_apply_eq [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]
    (μ : ι) (c : α) :
    #{k : ι → α | k μ = c} = Fintype.card α ^ (Fintype.card ι - 1) := by
  rw [← Fintype.card_subtype]
  have e : {k : ι → α // k μ = c} ≃ ({j : ι // j ≠ μ} → α) :=
    { toFun := fun k j ↦ k.1 j
      invFun := fun g ↦ ⟨fun j ↦ if h : j = μ then c else g ⟨j, h⟩, by simp⟩
      left_inv := fun k ↦ Subtype.ext (funext fun j ↦ by
        by_cases h : j = μ
        · subst h; simp [k.2]
        · simp [h])
      right_inv := fun g ↦ funext fun j ↦ by simp [j.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- **Each block holds exactly `Lᵈ` cubes.** -/
theorem card_filter_torusCoarse_eq [DecidableEq ι] [NeZero L] [NeZero N']
    (y : ι → ZMod N') :
    #{x : ι → ZMod (L * N') | torusCoarse L N' x = y} = L ^ Fintype.card ι := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  set f : (ι → Fin L) → (ι → ZMod (L * N')) :=
    fun k i ↦ ((L * (y i).val + k i : ℕ) : ZMod (L * N'))
  have hlt (k : ι → Fin L) (i : ι) : L * (y i).val + k i < L * N' := by
    have h1 := ZMod.val_lt (y i)
    have h2 := (k i).2
    calc L * (y i).val + k i < L * (y i).val + L := by omega
      _ = L * ((y i).val + 1) := by ring
      _ ≤ L * N' := Nat.mul_le_mul_left _ h1
  have hinj : Function.Injective f := by
    intro k k' h
    funext i
    have h2 := congrArg ZMod.val (congrFun h i)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt k i),
      Nat.mod_eq_of_lt (hlt k' i)] at h2
    exact Fin.ext (by omega)
  have himage : Finset.univ.image f =
      (Finset.univ.filter fun x : ι → ZMod (L * N') ↦ torusCoarse L N' x = y) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨k, rfl⟩
      funext i
      simp only [torusCoarse, f]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt k i), Nat.mul_add_div hL,
        Nat.div_eq_of_lt (k i).2, add_zero, ZMod.natCast_zmod_val]
    · intro hx
      refine ⟨fun i ↦ ⟨(x i).val % L, Nat.mod_lt _ hL⟩, funext fun i ↦ ?_⟩
      have hyi := congrFun hx i
      simp only [torusCoarse] at hyi
      have hlt' : (x i).val / L < N' := Nat.div_lt_of_lt_mul (ZMod.val_lt (x i))
      have hval : (x i).val / L = (y i).val := by
        rw [← hyi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt']
      simp only [f]
      rw [← hval, Nat.div_add_mod, ZMod.natCast_zmod_val]
  have hc := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] at hc
  rw [← hc]

omit [Fintype ι] in
theorem mod_eq_sub_one_of_succ_mod_eq_zero {v L : ℕ} (hL : 0 < L) (h : (v + 1) % L = 0) :
    v % L = L - 1 := by
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · have : L = 1 := by omega
    subst this
    exact Nat.mod_one v
  by_contra hne
  have h1 := Nat.mod_lt v hL
  have h2 : v % L + 1 < L := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega), Nat.mod_eq_of_lt h2] at h
  omega

omit [Fintype ι] in
/-- **A unit step along `μ` leaves the block only from its last layer**:
`⌊(x_μ + 1)/L⌋ ≠ ⌊x_μ/L⌋` forces `x_μ ≡ L - 1 (mod L)`. -/
theorem val_mod_eq_of_torusCoarse_add_single_ne [DecidableEq ι] [NeZero L] [NeZero N']
    (x : ι → ZMod (L * N')) (μ : ι)
    (h : torusCoarse L N' (x + Pi.single μ 1) ≠ torusCoarse L N' x) :
    (x μ).val % L = L - 1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  by_contra hne
  apply h
  funext i
  by_cases hi : i = μ
  · subst hi
    simp only [torusCoarse, Pi.add_apply, Pi.single_eq_same]
    have hv := ZMod.val_lt (x i)
    have hval : (x i + 1).val = ((x i).val + 1) % (L * N') := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rcases Nat.lt_or_ge ((x i).val + 1) (L * N') with h1 | h1
    · rw [hval, Nat.mod_eq_of_lt h1, Nat.succ_div]
      have hnd : ¬ L ∣ (x i).val + 1 := fun hd ↦
        hne (mod_eq_sub_one_of_succ_mod_eq_zero hL (Nat.mod_eq_zero_of_dvd hd))
      rw [ite_eq_right hnd, add_zero]
    · exfalso
      apply hne
      have heq : (x i).val + 1 = L * N' := le_antisymm (by omega) h1
      have h2 : ((x i).val + 1) % L = 0 := by rw [heq, Nat.mul_mod_right]
      exact mod_eq_sub_one_of_succ_mod_eq_zero hL h2
  · simp [torusCoarse, hi]

/-- **The cubes of a block in a given layer along `μ`**: at most `L^{|ι| - 1}`. -/
theorem card_filter_torusCoarse_val_mod_eq_le [DecidableEq ι] [NeZero L] [NeZero N']
    (y : ι → ZMod N') (μ : ι) (t : ℕ) :
    #{x : ι → ZMod (L * N') | torusCoarse L N' x = y ∧ (x μ).val % L = t} ≤
      L ^ (Fintype.card ι - 1) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  by_cases ht : t < L
  · have hcard := card_filter_apply_eq μ (⟨t, ht⟩ : Fin L)
    rw [Fintype.card_fin] at hcard
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun x i ↦ ⟨(x i).val % L, Nat.mod_lt _ hL⟩)
      (fun x hx ↦ ?_) (fun x hx x' hx' h ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact Fin.ext hx.2
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
      funext i
      have hi := congrFun h i
      simp only [Fin.mk.injEq] at hi
      have hdiv (z : ι → ZMod (L * N')) (hz : torusCoarse L N' z = y) :
          (z i).val / L = (y i).val := by
        have hyi := congrFun hz i
        simp only [torusCoarse] at hyi
        have hlt' : (z i).val / L < N' := Nat.div_lt_of_lt_mul (ZMod.val_lt (z i))
        rw [← hyi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt']
      apply ZMod.val_injective
      rw [← Nat.div_add_mod (x i).val L, ← Nat.div_add_mod (x' i).val L, hdiv x hx.1,
        hdiv x' hx'.1, hi]
  · refine (Finset.card_eq_zero.2 ?_).trans_le (Nat.zero_le _)
    refine Finset.filter_eq_empty_iff.2 fun x _ hx ↦ ht ?_
    rw [← hx.2]
    exact Nat.mod_lt _ hL

omit [Fintype ι] in
/-- **A unit step back along `μ` leaves the block only from its first layer.** -/
theorem val_mod_eq_zero_of_torusCoarse_sub_single_ne [DecidableEq ι] [NeZero L] [NeZero N']
    (x : ι → ZMod (L * N')) (μ : ι)
    (h : torusCoarse L N' (x - Pi.single μ 1) ≠ torusCoarse L N' x) :
    (x μ).val % L = 0 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  set x' := x - Pi.single μ 1
  have hx : x = x' + Pi.single μ 1 := by simp [x']
  have h' : torusCoarse L N' (x' + Pi.single μ 1) ≠ torusCoarse L N' x' := by
    rw [← hx]
    exact Ne.symm h
  have hv := val_mod_eq_of_torusCoarse_add_single_ne x' μ h'
  rw [hx, Pi.add_apply, Pi.single_eq_same, ZMod.val_add, ZMod.val_one_eq_one_mod,
    Nat.add_mod_mod, Nat.mod_mod_of_dvd _ (dvd_mul_right L N'), Nat.add_mod, hv]
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · have : L = 1 := by omega
    subst this
    simp
  · rw [Nat.mod_eq_of_lt (show 1 < L by omega), Nat.sub_add_cancel hL, Nat.mod_self]

end EuclideanSpace
