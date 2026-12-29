/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TorusCover
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverage
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLaplacianCost
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.WeightedMetricMap
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pullback

/-!
# The multiscale operator under finite torus covers (rs17 §51.6)

For `m ∣ n` the reduction `π = torusReduce : (ℤ/n)^ι → (ℤ/m)^ι` is a covering of tori. Pulling
back the domains (`Ω̃ j = π⁻¹ Ω j`) and the gauge field (`Ũ = U ∘ π`) along `π`, the layers, block
corners and cells commute with `π`, `π` maps each cell bijectively onto a cell, and the layer
distance does not increase under `π`.
-/

@[expose] public section

open Finset Matrix


namespace LatticeGauge.Multiscale

open Abelian SimpleGraph

section Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)

omit [Fintype ι] [DecidableEq ι] [NeZero m] in
/-- The corner of a block is a translate: `blockCorner L j x = x - (x mod L ^ j)`. -/
theorem blockCorner_apply_eq_sub (L j : ℕ) (x : ι → ZMod n) (μ : ι) :
    blockCorner L j x μ = x μ - (((x μ).val % L ^ j : ℕ) : ZMod n) := by
  simp only [blockCorner]
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]

omit [Fintype ι] [DecidableEq ι] [NeZero m] in
/-- Translating by a field with coordinates divisible by `L ^ j` translates the block corner. -/
theorem blockCorner_add_of_dvd {L j : ℕ} (hLn : L ^ j ∣ n) (x z : ι → ZMod n)
    (hz : ∀ μ, L ^ j ∣ (z μ).val) : blockCorner L j (x + z) = blockCorner L j x + z := by
  funext μ
  obtain ⟨t, ht⟩ := hz μ
  rw [Pi.add_apply, blockCorner_apply_eq_sub, blockCorner_apply_eq_sub, Pi.add_apply,
    ZMod.val_add, Nat.mod_mod_of_dvd _ hLn, ht, Nat.add_mul_mod_self_left]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **The reduction commutes with the block corners** of side dividing `m`. -/
theorem torusReduce_blockCorner {L j : ℕ} (hLm : L ^ j ∣ m) (x : ι → ZMod n) :
    torusReduce ι h (blockCorner L j x) = blockCorner L j (torusReduce ι h x) := by
  funext μ
  simp only [torusReduce_apply, blockCorner_apply_eq_sub, map_sub, map_natCast]
  rw [← torusReduce_apply, val_torusReduce, Nat.mod_mod_of_dvd _ hLm]

omit [Fintype ι] [DecidableEq ι] in
/-- **Two sites of one block with the same image are equal**, for blocks of side dividing `m`. -/
theorem eq_of_torusReduce_eq_of_blockCorner_eq {L j : ℕ} (hL : 0 < L) (hLm : L ^ j ∣ m)
    {x y : ι → ZMod n} (hb : blockCorner L j x = blockCorner L j y)
    (hπ : torusReduce ι h x = torusReduce ι h y) : x = y := by
  funext μ
  refine ZMod.val_injective n ?_
  have h1 := (blockCorner_eq_iff hL).1 hb μ
  have h2 := congrArg ZMod.val (congrFun hπ μ)
  rw [val_torusReduce, val_torusReduce] at h2
  have h3 : (x μ).val % L ^ j = (y μ).val % L ^ j := by
    rw [← Nat.mod_mod_of_dvd _ hLm, h2, Nat.mod_mod_of_dvd _ hLm]
  rw [← Nat.div_add_mod' (x μ).val (L ^ j), h1, h3, Nat.div_add_mod']

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- The reduction is onto. -/
theorem exists_torusReduce_eq (y : ι → ZMod m) : ∃ x, torusReduce ι h x = y :=
  ⟨fun μ ↦ ((y μ).val : ZMod n), funext fun μ ↦ by
    rw [torusReduce_apply, map_natCast, ZMod.natCast_zmod_val]⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **Lifting into a block**: if the block of `y` has the image of `c` as its corner, some site of
the block of corner `c` lies over `y`. -/
theorem exists_torusReduce_eq_blockCorner_eq {L j : ℕ} (hLm : L ^ j ∣ m) {c : ι → ZMod n}
    {y : ι → ZMod m} (hc : blockCorner L j y = torusReduce ι h c) :
    ∃ x, torusReduce ι h x = y ∧ blockCorner L j x = c := by
  obtain ⟨x', hx'⟩ := exists_torusReduce_eq h y
  have hz : torusReduce ι h (c - blockCorner L j x') = 0 := by
    rw [map_sub, torusReduce_blockCorner h hLm, hx', hc, sub_self]
  refine ⟨x' + (c - blockCorner L j x'), by rw [map_add, hx', hz, add_zero], ?_⟩
  rw [blockCorner_add_of_dvd (hLm.trans h) x' _ fun μ ↦ ?_]
  · abel
  · have := congrArg ZMod.val (congrFun hz μ)
    rw [val_torusReduce, Pi.zero_apply, ZMod.val_zero] at this
    exact hLm.trans (Nat.dvd_of_mod_eq_zero this)

omit [NeZero m] in
/-- The layers of the pulled-back domains are the layers of the image. -/
theorem layer_filter_torusReduce (k : ℕ) (Ω : ℕ → Finset (ι → ZMod m)) (x : ι → ZMod n) :
    layer k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x = layer k Ω (torusReduce ι h x) := by
  simp only [layer, mem_filter, mem_univ, true_and]

/-- **The reduction commutes with the cell corners** of the pulled-back domains. -/
theorem torusReduce_layerCorner {L k : ℕ} (hLm : L ^ k ∣ m) (Ω : ℕ → Finset (ι → ZMod m))
    (x : ι → ZMod n) :
    torusReduce ι h (layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x) =
      layerCorner L k Ω (torusReduce ι h x) := by
  rw [layerCorner, layerCorner, layer_filter_torusReduce,
    torusReduce_blockCorner h ((pow_dvd_pow L (layer_le k Ω _)).trans hLm)]

/-- **The pulled-back domains form a multiscale geometry.** -/
theorem IsMultiscaleGeometry.filter_torusReduce {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod m)}
    (hg : IsMultiscaleGeometry L k Ω) :
    IsMultiscaleGeometry L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) where
  one_le := hg.one_le
  pow_dvd := hg.pow_dvd.trans h
  nested j hj hjk x hx := by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hg.nested j hj hjk hx
  block j hj hjk x y hxy hx := by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have hd := (pow_dvd_pow L hjk).trans hg.pow_dvd
    refine hg.block j hj hjk _ _ ?_ hx
    rw [← torusReduce_blockCorner h hd, hxy, torusReduce_blockCorner h hd]

/-- **A cell of the pulled-back domains over a site** `y`: the sites over `y` whose cell has the
corner `c` are one site if the cell of `y` has the corner `π c`, and none otherwise. -/
theorem sum_filter_torusReduce_ite_layerCorner {M : Type*} [AddCommMonoid M] {L k : ℕ}
    (hL : 0 < L) (hLm : L ^ k ∣ m) (Ω : ℕ → Finset (ι → ZMod m)) (c : ι → ZMod n)
    (y : ι → ZMod m) (g : M) :
    ∑ x ∈ univ.filter (torusReduce ι h · = y),
      (if layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x = c then g else 0) =
      if layerCorner L k Ω y = torusReduce ι h c then g else 0 := by
  rw [← sum_filter, sum_const, filter_filter]
  have hj : L ^ layer k Ω y ∣ m := (pow_dvd_pow L (layer_le k Ω y)).trans hLm
  by_cases hy : layerCorner L k Ω y = torusReduce ι h c
  · simp only [hy, ↓reduceIte]
    obtain ⟨x₀, hx₀, hb⟩ := exists_torusReduce_eq_blockCorner_eq h hj hy
    have hx₀' : layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x₀ = c := by
      rw [layerCorner, layer_filter_torusReduce, hx₀]
      exact hb
    rw [card_eq_one.2 ⟨x₀, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hx₀, hx₀'⟩,
      fun x hx ↦ ?_⟩⟩, one_smul]
    obtain ⟨-, hxπ, hxc⟩ := mem_filter.1 hx
    refine eq_of_torusReduce_eq_of_blockCorner_eq h hL hj ?_ (hxπ.trans hx₀.symm)
    have e1 : layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x =
        blockCorner L (layer k Ω y) x := by
      rw [layerCorner, layer_filter_torusReduce, hxπ]
    rw [← e1, hxc, hb]
  · simp only [hy, ↓reduceIte]
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx ↦ hy ?_), zero_smul]
    rw [← hx.1, ← torusReduce_layerCorner h hLm, hx.2]

/-- A sum on one lifted cell equals the sum on its image cell. -/
theorem sum_cell_filter_torusReduce {M : Type*} [AddCommMonoid M] {L k : ℕ}
    (hL : 0 < L) (hLm : L ^ k ∣ m) (Ω : ℕ → Finset (ι → ZMod m))
    (c : ι → ZMod n) (f : (ι → ZMod m) → M) :
    ∑ x ∈ univ.filter (fun x ↦
        layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x = c),
        f (torusReduce ι h x) =
      ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = torusReduce ι h c), f y := by
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (torusReduce ι h)]
  refine sum_congr rfl fun y _ ↦ ?_
  calc
    _ = ∑ x ∈ univ.filter (torusReduce ι h · = y),
        if layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x = c then
          f y else 0 := sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]
    _ = _ := sum_filter_torusReduce_ite_layerCorner h hL hLm Ω c y (f y)

/-- Internal bonds of a lifted cell inject into internal bonds of its image cell.
The inequality includes a cell which fills the base torus: its wrapping bonds need not
remain internal to the lifted cell. -/
theorem cellEnergy_filter_torusReduce_le {L k : ℕ} (hL : 0 < L) (hLm : L ^ k ∣ m)
    (Ω : ℕ → Finset (ι → ZMod m)) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : LatticeLink (ι → ZMod m) ι → unitary (H →L[ℂ] H))
    (c : ι → ZMod n) (φ : (ι → ZMod m) → H) :
    cellEnergy L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) c (φ ∘ torusReduce ι h) ≤
      cellEnergy L k Ω U (torusReduce ι h c) φ := by
  let f (y : ι → ZMod m) := ∑ μ,
    if layerCorner L k Ω (y + Pi.single μ 1) = torusReduce ι h c then
      ‖(U ⟨y, μ⟩ : H →L[ℂ] H) (φ (y + Pi.single μ 1)) - φ y‖ ^ 2 else 0
  calc
    _ ≤ ∑ x ∈ univ.filter (fun x ↦
        layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x = c),
        f (torusReduce ι h x) := by
      rw [cellEnergy, sum_filter]
      refine sum_le_sum fun x _ ↦ ?_
      by_cases hx : layerCorner L k
          (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x = c
      · simp only [hx, true_and, ite_true]
        refine sum_le_sum fun μ _ ↦ ?_
        dsimp only [f, Function.comp_apply]
        have he : torusReduce ι h (x + Pi.single μ 1) =
            torusReduce ι h x + Pi.single μ 1 := by rw [map_add, torusReduce_single h]
        by_cases hs : layerCorner L k
            (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) (x + Pi.single μ 1) = c
        · have hp := congrArg (torusReduce ι h) hs
          rw [torusReduce_layerCorner h hLm, he] at hp
          simp only [hs, hp, ite_true, he, le_refl]
        · simp only [hs, ite_false]
          split_ifs <;> positivity
      · simp only [hx, false_and, ite_false, sum_const_zero, le_refl]
    _ = ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = torusReduce ι h c), f y :=
      sum_cell_filter_torusReduce h hL hLm Ω c f
    _ = _ := by
      rw [cellEnergy, sum_filter]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy : layerCorner L k Ω y = torusReduce ι h c <;> simp [hy, f]

end Geometry

/-! ### Pulled-back operators -/

/-- The colour vector of a pulled-back field is the colour vector at the image. -/
theorem euclideanField_comp {X X' κ : Type*} (f : X' → X)
    (v : X × κ → ℂ) (x : X') :
    euclideanField (fun s ↦ v (f s.1, s.2)) x = euclideanField v (f x) :=
  rfl

/-- The colour vector of a sum is the sum of the colour vectors. -/
theorem euclideanField_sum {X κ ι' : Type*} (S : Finset ι') (g : ι' → X × κ → ℂ) (x : X) :
    euclideanField (∑ i ∈ S, g i) x = ∑ i ∈ S, euclideanField (g i) x := by
  ext j
  simp [euclideanField, Finset.sum_apply]

/-- **Bounds through a covering**: if `B'` intertwines with `B` along a surjection `π`, `B'` is
invertible and the pullback of `f` is a sum of `#S` sources `g i` with
`‖(B'⁻¹ g i)(x)‖ ≤ β`, then `‖(B⁻¹ f)(π x)‖ ≤ #S β`. -/
theorem norm_euclideanField_inv_mulVec_le_of_comp {X X' κ ι' : Type*} [Fintype X] [Fintype X']
    [DecidableEq X] [DecidableEq X'] [Fintype κ] [DecidableEq κ]
    {B : Matrix (X × κ) (X × κ) ℂ} {B' : Matrix (X' × κ) (X' × κ) ℂ} {π : X' → X}
    (hπ : Function.Surjective π)
    (hB : ∀ v, (B' *ᵥ fun s ↦ v (π s.1, s.2)) = fun s ↦ (B *ᵥ v) (π s.1, s.2))
    (hB' : IsUnit B') {f : X × κ → ℂ} {S : Finset ι'} {g : ι' → X' × κ → ℂ}
    (hfg : (fun s ↦ f (π s.1, s.2)) = ∑ i ∈ S, g i) {x : X'} {β : ℝ}
    (hβ : ∀ i ∈ S, ‖euclideanField (B'⁻¹ *ᵥ g i) x‖ ≤ β) :
    ‖euclideanField (B⁻¹ *ᵥ f) (π x)‖ ≤ #S * β := by
  have hπ' : Function.Surjective fun s : X' × κ ↦ (π s.1, s.2) := fun y ↦ by
    obtain ⟨x, hx⟩ := hπ y.1
    exact ⟨(x, y.2), by simp [hx]⟩
  have hinv := Matrix.inv_mulVec_comp hB hB' (Matrix.isUnit_of_mulVec_comp_surjective hπ' hB hB') f
  rw [← euclideanField_comp π (B⁻¹ *ᵥ f) x, ← hinv, hfg, mulVec_sum, euclideanField_sum,
    ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ hβ)

/-- **Bounds of a read-out through a covering**: as `norm_euclideanField_inv_mulVec_le_of_comp`,
for `D B⁻¹ f` with a read-out `D'` intertwined with `D` along `ρ` (e.g. the covariant
differences, `ρ` on the bonds). -/
theorem norm_euclideanField_mulVec_inv_mulVec_le_of_comp {X X' R R' κ ι' : Type*} [Fintype X]
    [Fintype X'] [DecidableEq X] [DecidableEq X'] [Fintype κ] [DecidableEq κ]
    {B : Matrix (X × κ) (X × κ) ℂ} {B' : Matrix (X' × κ) (X' × κ) ℂ} {π : X' → X}
    (hπ : Function.Surjective π)
    (hB : ∀ v, (B' *ᵥ fun s ↦ v (π s.1, s.2)) = fun s ↦ (B *ᵥ v) (π s.1, s.2))
    (hB' : IsUnit B') {D : Matrix (R × κ) (X × κ) ℂ} {D' : Matrix (R' × κ) (X' × κ) ℂ}
    {ρ : R' → R} (hD : ∀ v, (D' *ᵥ fun s ↦ v (π s.1, s.2)) = fun r ↦ (D *ᵥ v) (ρ r.1, r.2))
    {f : X × κ → ℂ} {S : Finset ι'} {g : ι' → X' × κ → ℂ}
    (hfg : (fun s ↦ f (π s.1, s.2)) = ∑ i ∈ S, g i) {r : R'} {β : ℝ}
    (hβ : ∀ i ∈ S, ‖euclideanField (D' *ᵥ (B'⁻¹ *ᵥ g i)) r‖ ≤ β) :
    ‖euclideanField (D *ᵥ (B⁻¹ *ᵥ f)) (ρ r)‖ ≤ #S * β := by
  have hπ' : Function.Surjective fun s : X' × κ ↦ (π s.1, s.2) := fun y ↦ by
    obtain ⟨x, hx⟩ := hπ y.1
    exact ⟨(x, y.2), by simp [hx]⟩
  have hinv := Matrix.inv_mulVec_comp hB hB' (Matrix.isUnit_of_mulVec_comp_surjective hπ' hB hB') f
  rw [← euclideanField_comp ρ (D *ᵥ (B⁻¹ *ᵥ f)) r, ← hD (B⁻¹ *ᵥ f), ← hinv, hfg, mulVec_sum,
    mulVec_sum, euclideanField_sum, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ hβ)

section Pullback

variable {ι X X' κ : Type*} [AddCommGroup X] [AddCommGroup X'] [Fintype X] [Fintype X']
  [DecidableEq X] [DecidableEq X'] [Fintype κ] [DecidableEq κ] {e : ι → X} {e' : ι → X'}

/-- **Covariant differences of pulled-back fields** are the covariant differences of the fields,
read at the image, for an additive map `φ` sending the steps to the steps. -/
theorem covariantDiffMatrix_comp_map_mulVec (φ : X' →+ X) (hφ : ∀ μ, φ (e' μ) = e μ)
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (v : X × κ → ℂ) :
    (covariantDiffMatrix e' (fun _ _ ↦ True) (fun l ↦ U ⟨φ l.site, l.dir⟩) *ᵥ
        fun s ↦ v (φ s.1, s.2)) =
      fun r ↦ (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) ((φ r.1.1, r.1.2), r.2) := by
  funext ⟨⟨x, μ⟩, i⟩
  rw [covariantDiffMatrix_mulVec, covariantDiffMatrix_mulVec, euclideanField_comp,
    euclideanField_comp, map_add, hφ]

/-- **The adjoint covariant differences of pulled-back bond fields** are those of the bond
fields, read at the image. -/
theorem conjTranspose_covariantDiffMatrix_comp_map_mulVec [Fintype ι] (φ : X' →+ X)
    (hφ : ∀ μ, φ (e' μ) = e μ)
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (w : (X × ι) × κ → ℂ) :
    ((covariantDiffMatrix e' (fun _ _ ↦ True) (fun l ↦ U ⟨φ l.site, l.dir⟩))ᴴ *ᵥ
        fun r ↦ w ((φ r.1.1, r.1.2), r.2)) =
      fun s ↦ ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ w) (φ s.1, s.2) := by
  funext ⟨x, i⟩
  rw [conjTranspose_covariantDiffMatrix_mulVec, conjTranspose_covariantDiffMatrix_mulVec]
  refine sum_congr rfl fun μ _ ↦ ?_
  simp only [covariantStep, conjTranspose_sub, conjTranspose_one, sub_mulVec, one_mulVec,
    Pi.sub_apply]
  congr 1
  have key : euclideanField ((transportShift e' (fun l ↦ U ⟨φ l.site, l.dir⟩) μ)ᴴ *ᵥ
      fun s ↦ w ((φ s.1, μ), s.2)) x =
      euclideanField ((transportShift e U μ)ᴴ *ᵥ fun s ↦ w ((s.1, μ), s.2)) (φ x) := by
    rw [euclideanField_conjTranspose_transportShift_mulVec,
      euclideanField_conjTranspose_transportShift_mulVec, ← hφ μ, ← map_sub]
    rfl
  exact congrArg (fun z : EuclideanSpace ℂ κ ↦ z i) key

end Pullback

section Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [NeZero m] in
/-- **An averaging of the cells makes the multiscale operator invertible** (the coercivity
`sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec`). -/
theorem IsCellAverage.isUnit_multiscaleOperator {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a γ : ℝ}
    (hQ : IsCellAverage L k Ω U Q a γ) (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a)
    (hγ : 0 < γ) : IsUnit (multiscaleOperator L k Ω U Q a) :=
  isUnit_of_sum_mul_norm_sq_le (Γ := fun b ↦ γ / layerScale L k Ω b.1 ^ 2)
    (fun b ↦ by have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1; positivity)
    (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hgeom.one_le hgeom.nested
      hgeom.block ha hQ.cell)

/-- **The cell kernel matrix of a pulled-back kernel** on pulled-back fields: `Q̃ (v ∘ π) =
(Q v) ∘ π` (each cell of the pulled-back domains is mapped onto a cell). -/
theorem cellKernelMatrix_filter_torusReduce_mulVec {L k : ℕ} (hL : 0 < L) (hLm : L ^ k ∣ m)
    (Ω : ℕ → Finset (ι → ZMod m))
    (M : (ι → ZMod m) → (ι → ZMod m) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (v : (ι → ZMod m) × κ → ℂ) :
    (cellKernelMatrix L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (fun c x ↦ M (torusReduce ι h c) (torusReduce ι h x)) *ᵥ
        fun s ↦ v (torusReduce ι h s.1, s.2)) =
      fun s ↦ (cellKernelMatrix L k Ω M *ᵥ v) (torusReduce ι h s.1, s.2) := by
  refine Matrix.mulVec_comp_of_sum_fiber (fun r y ↦ ?_) v
  rw [Finset.sum_filter_prodMap_eq]
  simp only [cellKernelMatrix, of_apply]
  rw [sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2],
    sum_filter_torusReduce_ite_layerCorner h hL hLm]

/-- Cell-average coercivity descends under a finite torus cover with the same constant.
Only internal bonds of one lifted cell are used, so a wrapping base cell is included. -/
theorem IsCellAverage.of_filter_torusReduce {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod m) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M : (ι → ZMod m) → (ι → ZMod m) →
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} {a γ : ℝ}
    (hQ : IsCellAverage L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
      (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩)
      (cellKernelMatrix L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (fun c x ↦ M (torusReduce ι h c) (torusReduce ι h x))) a γ) :
    IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ := by
  refine ⟨fun _ _ ↦ cellKernelMatrix_apply_ne_zero, fun b y ↦ ?_, fun v c hc ↦ ?_⟩
  · by_cases hy : layerCorner L k Ω y.1 = b.1
    · obtain ⟨y', hy'⟩ := exists_torusReduce_eq h y.1
      have hbound := hQ.norm_apply_le
        (layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) y', b.2) (y', y.2)
      simpa only [cellKernelMatrix, of_apply, torusReduce_layerCorner h hgeom.pow_dvd,
        hy', hy, ite_true] using hbound
    · simp only [cellKernelMatrix, of_apply, hy, ite_false, norm_zero, zero_le_one]
  · obtain ⟨x, hx⟩ := exists_torusReduce_eq h c
    let c' := layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x
    have hcπ : torusReduce ι h c' = c := by
      dsimp only [c']
      rw [torusReduce_layerCorner h hgeom.pow_dvd, hx, hc]
    have hgeom' := hgeom.filter_torusReduce h
    have hc' : layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) c' = c' :=
      layerCorner_layerCorner hgeom'.one_le hgeom'.nested hgeom'.block x
    have hcell := hQ.cell (fun s ↦ v (torusReduce ι h s.1, s.2)) c' hc'
    simp only [euclideanField_comp] at hcell
    rw [sum_cell_filter_torusReduce h hgeom.one_le hgeom.pow_dvd Ω c'
      (fun y ↦ ‖euclideanField v y‖ ^ 2),
      cellKernelMatrix_filter_torusReduce_mulVec h hgeom.one_le hgeom.pow_dvd Ω M v] at hcell
    simp only [cellWeight, layerScale, layer_filter_torusReduce, hcπ] at hcell
    have henergy := cellEnergy_filter_torusReduce_le h hgeom.one_le hgeom.pow_dvd Ω U c'
      (euclideanField v)
    rw [hcπ] at henergy
    exact hcell.trans (add_le_add henergy le_rfl)

/-- **The adjoint cell kernel matrix of a pulled-back kernel** on pulled-back fields. -/
theorem conjTranspose_cellKernelMatrix_filter_torusReduce_mulVec {L k : ℕ} (hLm : L ^ k ∣ m)
    (Ω : ℕ → Finset (ι → ZMod m))
    (M : (ι → ZMod m) → (ι → ZMod m) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (w : (ι → ZMod m) × κ → ℂ) :
    ((cellKernelMatrix L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (fun c x ↦ M (torusReduce ι h c) (torusReduce ι h x)))ᴴ *ᵥ
        fun s ↦ w (torusReduce ι h s.1, s.2)) =
      fun s ↦ ((cellKernelMatrix L k Ω M)ᴴ *ᵥ w) (torusReduce ι h s.1, s.2) := by
  refine Matrix.conjTranspose_mulVec_comp_of_sum_fiber (fun x r ↦ ?_) w
  rw [Finset.sum_filter_prodMap_eq]
  simp only [cellKernelMatrix, of_apply]
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and, torusReduce_layerCorner h hLm]
  split_ifs with h1
  · rw [h1]
  · rfl

/-- **The multiscale operator of the pulled-back data** on pulled-back fields:
`B̃ (v ∘ π) = (B v) ∘ π`, for the pulled-back domains, gauge field and cell kernel (rs17 (51.19),
operator part). -/
theorem multiscaleOperator_filter_torusReduce_mulVec {L k : ℕ} (hL : 0 < L) (hLm : L ^ k ∣ m)
    (Ω : ℕ → Finset (ι → ZMod m))
    (U : LatticeLink (ι → ZMod m) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (M : (ι → ZMod m) → (ι → ZMod m) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (a : ℝ)
    (v : (ι → ZMod m) × κ → ℂ) :
    (multiscaleOperator L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩)
        (cellKernelMatrix L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
          (fun c x ↦ M (torusReduce ι h c) (torusReduce ι h x))) a *ᵥ
        fun s ↦ v (torusReduce ι h s.1, s.2)) =
      fun s ↦ (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ v)
        (torusReduce ι h s.1, s.2) := by
  have hD := covariantDiffMatrix_comp_map_mulVec (κ := κ) (torusReduce ι h)
    (torusReduce_single h) U
  have hDH := conjTranspose_covariantDiffMatrix_comp_map_mulVec (κ := κ) (torusReduce ι h)
    (torusReduce_single h) U
  have hW (w : (ι → ZMod m) × κ → ℂ) :
      (diagonal (fun b : (ι → ZMod n) × κ ↦ ((cellWeight L k
          (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) a b.1 : ℝ) : ℂ)) *ᵥ
          fun s : (ι → ZMod n) × κ ↦ w (torusReduce ι h s.1, s.2)) =
        fun s : (ι → ZMod n) × κ ↦ (diagonal (fun b : (ι → ZMod m) × κ ↦
          ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) *ᵥ w) (torusReduce ι h s.1, s.2) := by
    funext s
    simp only [mulVec_diagonal, cellWeight, layerScale, layer_filter_torusReduce]
  simp only [multiscaleOperator, multiscaleOperatorW, torusDiffMatrix, add_mulVec,
    ← mulVec_mulVec]
  rw [hD, hDH, cellKernelMatrix_filter_torusReduce_mulVec h hL hLm, hW,
    conjTranspose_cellKernelMatrix_filter_torusReduce_mulVec h hLm]
  rfl

end Operator

end LatticeGauge.Multiscale

/-! ### The tower of tori under covers -/

namespace LatticeGauge

open Abelian

section Tower

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N P : ℕ} [NeZero L]
  [NeZero N] [NeZero P] (h : N ∣ P)

omit [NeZero L] [NeZero N] [NeZero P] in
include h in
/-- The tori of the tower over `(ℤ/N)^ι` are quotients of those over `(ℤ/P)^ι`, `N ∣ P`. -/
theorem towerSize_dvd_towerSize (i : ℕ) : towerSize L N i ∣ towerSize L P i := by
  rw [towerSize_eq, towerSize_eq]
  exact mul_dvd_mul_left _ h

omit [Fintype ι] [LinearOrder ι] in
/-- **The reduction commutes with the sites of the levels.** -/
theorem torusReduce_towerIndex {K i : ℕ} (hi : i ≤ K) (x : ι → ZMod (towerSize L P K)) :
    torusReduce ι (towerSize_dvd_towerSize h i) (towerIndex L P K i x) =
      towerIndex L N K i (torusReduce ι (towerSize_dvd_towerSize h K) x) := by
  have key (v : ℕ) : v % towerSize L N K / L ^ (K - i) = v / L ^ (K - i) % towerSize L N i := by
    rw [towerSize_eq K, towerSize_eq i, show L ^ K * N = L ^ (K - i) * (L ^ i * N) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi], Nat.mod_mul_right_div_self]
  funext μ
  rw [torusReduce_apply]
  simp only [towerIndex]
  rw [map_natCast, val_torusReduce, key, ZMod.natCast_mod]

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The block-averaging map commutes with the reduction.** -/
theorem torusBlockAverageMap_comp_torusReduce [DecidableEq ι]
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) :
    torusBlockAverageMap L P (fun l ↦ U ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun l ↦ torusBlockAverageMap L N U ⟨torusReduce ι h l.site, l.dir⟩ := by
  funext l
  simp only [torusBlockAverageMap]
  rw [blockAverage_comp_map (torusReduce ι (mul_dvd_mul_left L h)) (torusReduce_single _),
    torusReduce_torusBlockCenter]

omit [NeZero N] in
/-- **The averaged fields of every level commute with the reduction.** -/
theorem levelField_comp_torusReduce (K : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : Fin (K + 1)) :
    levelField A L P K (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)
        j =
      fun l ↦ levelField A L N K U j
        ⟨torusReduce ι (towerSize_dvd_towerSize h j) l.site, l.dir⟩ := by
  induction K with
  | zero =>
    induction j using Fin.lastCases with
    | last => rw [levelField_last, levelField_last]; rfl
    | cast i => exact i.elim0
  | succ K ih =>
    induction j using Fin.lastCases with
    | last => rw [levelField_last, levelField_last]; rfl
    | cast i =>
      rw [levelField_succ_castSucc, levelField_succ_castSucc]
      have e : torusBlockAverageMap L (towerSize L P K)
          (fun l : LatticeLink (ι → ZMod (towerSize L P (K + 1))) ι ↦
            U ⟨torusReduce ι (towerSize_dvd_towerSize h (K + 1)) l.site, l.dir⟩) =
          fun l ↦ torusBlockAverageMap L (towerSize L N K) U
            ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩ :=
        torusBlockAverageMap_comp_torusReduce (towerSize_dvd_towerSize h K) U
      rw [e]
      exact ih _ i

omit [NeZero N] in
/-- **The averaged fields of every level commute with the reduction** (natural-number levels). -/
theorem levelFieldN_comp_torusReduce {K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ) :
    levelFieldN A L P K (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)
        i =
      fun l ↦ levelFieldN A L N K U i
        ⟨torusReduce ι (towerSize_dvd_towerSize h i) l.site, l.dir⟩ := by
  unfold levelFieldN
  split_ifs with hi
  · exact levelField_comp_torusReduce h K U ⟨i, hi⟩
  · rfl

/-- The original tower's contour steps commute with reduction after any unitary-valued map. -/
theorem contourStep_comp_torusReduce {B : Type*} [CStarAlgebra B]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) {i : ℕ} (hi : i + 1 ≤ K)
    (x : ι → ZMod (towerSize L P K))
    (ρ : unitary B → unitary A := by exact fun u ↦ u) :
    contourStep A L P K F
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) i x ρ =
      contourStep A L N K F U i (torusReduce ι (towerSize_dvd_towerSize h K) x) ρ := by
  have hoff : torusBlockOffset L (towerSize L P i) (towerIndex L P K (i + 1) x) =
      torusBlockOffset L (towerSize L N i)
        (towerIndex L N K (i + 1) (torusReduce ι (towerSize_dvd_towerSize h K) x)) := by
    rw [← torusReduce_towerIndex h hi]
    exact (torusBlockOffset_torusReduce (towerSize_dvd_towerSize h i) _).symm
  have hctr : torusReduce ι (towerSize_dvd_towerSize h (i + 1))
      (torusBlockCenter L (towerSize L P i) (towerIndex L P K i x)) =
      torusBlockCenter L (towerSize L N i)
        (towerIndex L N K i (torusReduce ι (towerSize_dvd_towerSize h K) x)) := by
    rw [← torusReduce_towerIndex h (by omega)]
    exact torusReduce_torusBlockCenter (towerSize_dvd_towerSize h i) _
  simp only [contourStep]
  rw [hoff, levelFieldN_comp_torusReduce h U (i + 1)]
  congr 1
  refine sum_congr rfl fun Γ _ ↦ ?_
  have hp := pathHolonomy_comp_map (torusReduce ι (towerSize_dvd_towerSize h (i + 1)))
    (torusReduce_single _) (levelFieldN B L N K U (i + 1))
    (torusBlockCenter L (towerSize L P i) (towerIndex L P K i x)) Γ
  rw [hctr] at hp
  exact congrArg (fun u ↦ (ρ u : A)) hp

/-- The original tower's contour frames commute with reduction after any unitary-valued map. -/
theorem contourFrame_comp_torusReduce {B : Type*} [CStarAlgebra B]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) {j : ℕ} (hj : j ≤ K)
    (x : ι → ZMod (towerSize L P K))
    (ρ : unitary B → unitary A := by exact fun u ↦ u) :
    contourFrame A L P K F
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) j x ρ =
      contourFrame A L N K F U j (torusReduce ι (towerSize_dvd_towerSize h K) x) ρ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [contourFrame_succ, contourFrame_succ, ih (by omega),
      contourStep_comp_torusReduce h F U (by omega) x ρ]

end Tower

end LatticeGauge

/-! ### Distances, fibres and the gauge average under covers -/

namespace LatticeGauge.Multiscale

open Abelian SimpleGraph

section Distance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)

omit [Fintype ι] [NeZero m] [NeZero n] in
/-- **The reduction maps the bonds of the torus to bonds or to points.** -/
theorem torusReduce_eq_or_adj {u v : ι → ZMod n}
    (huv : (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).Adj u v) :
    torusReduce ι h u = torusReduce ι h v ∨
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))).Adj
        (torusReduce ι h u) (torusReduce ι h v) := by
  by_cases he : torusReduce ι h u = torusReduce ι h v
  · exact Or.inl he
  · right
    rw [addCayley_adj_iff_neg_add_mem] at huv ⊢
    refine ⟨Ne.symm he, ?_⟩
    obtain ⟨-, hs⟩ := huv
    rw [← map_neg, ← map_add]
    simp only [Set.mem_union, Set.mem_range, Set.mem_neg] at hs ⊢
    rcases hs with ⟨μ, hμ⟩ | ⟨μ, hμ⟩
    · exact Or.inl ⟨μ, by rw [← hμ, torusReduce_single]⟩
    · exact Or.inr ⟨μ, by rw [← map_neg, ← hμ, torusReduce_single]⟩

omit [Fintype ι] [NeZero m] [NeZero n] in
/-- **The graph distance does not increase under the reduction.** -/
theorem dist_torusReduce_le [Finite ι] (u v : ι → ZMod n) :
    (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))).dist
        (torusReduce ι h u) (torusReduce ι h v) ≤
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist u v :=
  dist_map_le _ (fun _ _ huv ↦ torusReduce_eq_or_adj h huv) (torus_connected.preconnected u v)

end Distance

section Distance

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)

omit [NeZero m] in
/-- **The layer distance does not increase under the reduction**, for the pulled-back domains. -/
theorem layerDist_torusReduce_le {L k : ℕ} (Ω : ℕ → Finset (ι → ZMod m)) (u v : ι → ZMod n) :
    layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))) (L : ℝ) k Ω
        (torusReduce ι h u) (torusReduce ι h v) ≤
      layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k
        (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) u v :=
  weightedDist_map_le (fun u v ↦ layerCost_nonneg' u v) _
    (fun _ _ huv ↦ torusReduce_eq_or_adj h huv)
    (fun u v _ ↦ by simp only [layerCost, layer_filter_torusReduce, le_refl])
    (torus_connected.preconnected u v)

/-- **The layer distance to a lifted cell is at least the layer distance to the cell.** -/
theorem infLayerDist_le_infLayerDist_filter_torusReduce {L k : ℕ} (hLm : L ^ k ∣ m)
    (Ω : ℕ → Finset (ι → ZMod m)) {c : ι → ZMod n}
    (hc : layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) c = c)
    (hc' : layerCorner L k Ω (torusReduce ι h c) = torusReduce ι h c) (x : ι → ZMod n) :
    infLayerDist L k Ω (cellSites L k Ω (torusReduce ι h c)) (cellSites_nonempty hc')
        (torusReduce ι h x) ≤
      infLayerDist L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (cellSites L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) c)
        (cellSites_nonempty hc) x := by
  refine le_inf' _ _ fun z hz ↦ ?_
  have hz' : torusReduce ι h z ∈ cellSites L k Ω (torusReduce ι h c) := by
    simp only [cellSites, mem_filter, mem_univ, true_and] at hz ⊢
    rw [← torusReduce_layerCorner h hLm, hz]
  exact (inf'_le _ hz').trans (layerDist_torusReduce_le h Ω z x)

/-- **A site over a cell corner is a cell corner** of the pulled-back domains. -/
theorem layerCorner_filter_torusReduce_eq_self {L k : ℕ} (hL : 0 < L) (hLm : L ^ k ∣ m)
    (Ω : ℕ → Finset (ι → ZMod m)) {c : ι → ZMod n}
    (hc : layerCorner L k Ω (torusReduce ι h c) = torusReduce ι h c) :
    layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) c = c := by
  refine eq_of_torusReduce_eq_of_blockCorner_eq h hL
    ((pow_dvd_pow L (layer_le k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) c)).trans hLm)
    ?_ (by rw [torusReduce_layerCorner h hLm, hc])
  rw [layerCorner, blockCorner_blockCorner hL]

omit [LinearOrder ι] in
/-- **The fibres of the reduction** `(ℤ/q m)^ι → (ℤ/m)^ι` have at most `q ^ d` sites. -/
theorem card_filter_torusReduce_le [DecidableEq ι] {q : ℕ} (hq : n = q * m) (y : ι → ZMod m) :
    #(univ.filter (torusReduce ι h · = y)) ≤ q ^ Fintype.card ι := by
  have hm0 : 0 < m := NeZero.pos m
  calc #(univ.filter (torusReduce ι h · = y)) ≤ #(univ : Finset (ι → Fin q)) := by
        refine card_le_card_of_injOn (fun x μ ↦ ⟨(x μ).val / m, ?_⟩)
          (fun x _ ↦ mem_univ _) ?_
        · rw [Nat.div_lt_iff_lt_mul hm0, ← hq]
          exact ZMod.val_lt _
        · intro x hx x' hx' he
          rw [mem_coe, mem_filter] at hx hx'
          funext μ
          refine ZMod.val_injective n ?_
          have h1 : (x μ).val / m = (x' μ).val / m := congrArg Fin.val (congrFun he μ)
          have h2 : (x μ).val % m = (x' μ).val % m := by
            rw [← val_torusReduce h, ← val_torusReduce h, hx.2, hx'.2]
          rw [← Nat.div_add_mod' (x μ).val m, h1, h2, Nat.div_add_mod']
    _ = q ^ Fintype.card ι := by simp

end Distance

section GaugeAverage

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ]
  {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P] (h : N ∣ P)

/-- **The gauge average of the pulled-back field** on the pulled-back domains is the gauge average
read at the images. -/
theorem gaugeAverageKernel_filter_torusReduce {B : Type*} [CStarAlgebra B]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {K k : ℕ} (hkK : k ≤ K) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
      by exact fun u ↦ u) :
    (fun c x ↦ gaugeAverageKernel L P K F k
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize h K) · ∈ Ω j))
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) c x ρ) =
      fun c x ↦ gaugeAverageKernel L N K F k Ω U
        (torusReduce ι (towerSize_dvd_towerSize h K) c)
        (torusReduce ι (towerSize_dvd_towerSize h K) x) ρ := by
  funext c x
  simp only [gaugeAverageKernel]
  rw [layer_filter_torusReduce,
    contourFrame_comp_torusReduce h F U ((layer_le k Ω _).trans hkK) _ ρ]

end GaugeAverage

/-- Axial transport within a cell commutes with a periodic cover. The relative coordinates
are smaller than a cell side, so reducing the ambient torus does not change the word. -/
theorem layerTransport_comp_torusReduce {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G]
    {m n L k : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω)
    (o : List ι) (U : LatticeLink (ι → ZMod m) ι → G) (x : ι → ZMod n) :
    layerTransport o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
        (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩) x =
      layerTransport o L k Ω U (torusReduce ι h x) := by
  let Ω' : ℕ → Finset (ι → ZMod n) := fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)
  have he : torusReduce ι h (x - layerCorner L k Ω' x) =
      torusReduce ι h x - layerCorner L k Ω (torusReduce ι h x) := by
    rw [map_sub, torusReduce_layerCorner h hgeom.pow_dvd]
  have hv (μ : ι) :
      ((torusReduce ι h x) μ - layerCorner L k Ω (torusReduce ι h x) μ).val =
        (x μ - layerCorner L k Ω' x μ).val := by
    have hh := val_torusReduce h (x - layerCorner L k Ω' x) μ
    rw [he] at hh
    have hsmall : (x μ - layerCorner L k Ω' x μ).val < m := by
      have hg' := hgeom.filter_torusReduce h
      have hc := layerCorner_layerCorner hg'.one_le hg'.nested hg'.block x
      have hh := val_sub_lt_of_layerCorner_eq hg' hc rfl μ
      rw [layer_layerCorner hg'.one_le hg'.nested hg'.block, layer_filter_torusReduce] at hh
      exact hh.trans_le (Nat.le_of_dvd (NeZero.pos m)
        ((pow_dvd_pow L (layer_le k Ω _)).trans hgeom.pow_dvd))
    simpa only [Pi.sub_apply, Nat.mod_eq_of_lt hsmall] using hh
  simp only [layerTransport]
  rw [pathHolonomy_comp_map (torusReduce ι h) (torusReduce_single h),
    torusReduce_layerCorner h hgeom.pow_dvd]
  congr 2
  funext μ
  exact_mod_cast (hv μ).symm

/-- An averaging kernel descends from a periodic cover without loss in its comparison error.
Each lifted cell maps bijectively onto its base cell. -/
theorem IsAveragingKernel.of_filter_torusReduce
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]
    {m n L k : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω)
    {o : List ι} {U : LatticeLink (ι → ZMod m) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M : (ι → ZMod m) → (ι → ZMod m) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    {δ : ℝ}
    (hM : IsAveragingKernel o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
      (fun l ↦ U ⟨torusReduce ι h l.site, l.dir⟩)
      (fun c x ↦ M (torusReduce ι h c) (torusReduce ι h x)) δ) :
    IsAveragingKernel o L k Ω U M δ where
  norm_le c x := by
    obtain ⟨c', rfl⟩ := exists_torusReduce_eq h c
    obtain ⟨x', rfl⟩ := exists_torusReduce_eq h x
    exact hM.norm_le c' x'
  near c hc := by
    obtain ⟨c', hπc⟩ := exists_torusReduce_eq h c
    have hc' : layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) c' = c' :=
      layerCorner_filter_torusReduce_eq_self h hgeom.one_le hgeom.pow_dvd Ω (hπc ▸ hc)
    obtain ⟨W, hW⟩ := hM.near c' hc'
    refine ⟨W, fun x hx ↦ ?_⟩
    have hj := (pow_dvd_pow L (layer_le k Ω c)).trans hgeom.pow_dvd
    have hlayer : layer k Ω x = layer k Ω c := by
      rw [← hx, layer_layerCorner hgeom.one_le hgeom.nested hgeom.block]
    obtain ⟨x', hπx, hbx⟩ := exists_torusReduce_eq_blockCorner_eq h hj
      (by rw [← hlayer]; exact hx.trans hπc.symm)
    have hxc : layerCorner L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) x' = c' := by
      rw [layerCorner, layer_filter_torusReduce, hπx, hlayer]
      exact hbx
    have hh := hW x' hxc
    rw [layerTransport_comp_torusReduce h hgeom, hπc, hπx] at hh
    exact hh

end LatticeGauge.Multiscale
