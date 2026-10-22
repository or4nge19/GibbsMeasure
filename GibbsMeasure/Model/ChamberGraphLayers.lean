/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberGraph
public import GibbsMeasure.Model.ChamberDirac

/-!
# The thin layers of the chamber graph

Fix a direction `μ` and a base point `v` of the fundamental chamber
`C₀ = {1/2 > v₀ > v₁ > ⋯ > v_n > 0}`. The fermion site `g • v` of `g = ⟨k, r⟩` has `μ`-th
coordinate `k_μ ± v_m`, with `m = modulusIndex μ g` and sign `layerSign μ g`. Ordered by this
offset, `-v₀ < ⋯ < -v_n < v_n < ⋯ < v₀`, the sites over the photon slice `k_μ = j` fall into
`2n + 2` thin layers (`6` in three dimensions, `𝒳_{j,1}, …, 𝒳_{j,6}` of [LP1, §8.1]); this file
numbers them `thinLayer μ g ∈ {0, …, 2n + 1}` and the sites globally by
`chamberLayerIndex μ g = (2n + 2) k_μ + thinLayer μ g`.

## Main results

* `smul_apply_eq_thinLayerOffset`, `strictMono_thinLayerOffset`: the `μ`-th coordinate of the
  site is `k_μ + s_a`, `a` its thin layer, and the offsets `s_a` increase strictly with `a`.
* `chamberLayerIndex_mul_wallReflection` ([M] Lemma 12.1, [LP1, §8.2]): along the bond of type
  `i` the layer index rises by one if `i = upwardType a`, falls by one if `i = downwardType a`,
  and is unchanged otherwise (`a` the thin layer). So every site has one neighbour in the next thin
  layer, one in the preceding one, and `n` in its own (`card_sameLayerTypes`); the bond from the
  last thin layer to the first one of the next slice is of type `n + 1` and moves the photon site
  by `e_μ`.
* `upwardType_three`, `sameLayerTypes_three` ([M] Lemma 12.1 in three dimensions): the
  successive upward bond types are `2, 1, 0, 1, 2, 3`; the same-layer types are `0, 1` in layers
  one and six, `0, 3` in layers two and five, `2, 3` in layers three and four.
* `val_thinLayer_mul_wallReflection_zero`, `_mid`, `_last` (the proof of [M] Lemma 12.1): type
  `0` reverses the coordinate of modulus `v_n`, types `1, …, n` interchange adjacent moduli, and
  type `n + 1` reverses the coordinate of modulus `v₀` and moves the photon site.
* `translationPart_mul_wallReflection_last_apply`, `thinLayer_of_smul_single_eq` (the phases):
  only type `n + 1` moves the photon site (`translationPart_mul_wallReflection`); from an interior
  thin layer it keeps the `μ`-th coordinate (a link of the slice), and the lower ends of the bonds
  over a link in direction `μ` lie in the last thin layer (a time link from `j` to `j + 1`), over
  a link in another direction in an interior one.

* `card_lowerEnd_thinLayer_three`, `thinLayer_eq_last_of_smul_single_eq` ([M] Lemma 12.1, the
  bonds over a link): of the eight lower ends over a spatial link two lie in each interior thin
  layer; over a time link all lie in the last one.
* `thinLayer_mul_wallReflection_upwardType`, `chamberLayerIndex_mul_wallReflection_eq_sub_one_iff`
  ([LP1, §8.2], the recursion `R^±_𝕃`): the matching neighbour `x'` of `x` lies in the next thin
  layer and has exactly one neighbour in the layer of `x`, namely `x`.
* `thinLayer_mul_wallReflection_downwardType`, `upwardType_sub_one`: the downward matching
  neighbour lies in the preceding thin layer, and its upward bond is the downward bond of `x`.
* `siteLayer`, `siteLayer_chamberNeighbor`: the layer index of the chamber sites over a torus `X`,
  modulo `N`, from a height `H : X →+ ZMod N` with `H (p v) = (2n + 2) v_μ`, and its change along
  the bonds.

## References

* [M] the QED₃ manuscript, Lemma 12.1 (`.axiomatic/reference_docs/qed3_manuscript`).
* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.1 (the six thin layers) and the opening of §8.2.
-/

@[expose] public section

open Equiv Finset Function SemidirectProduct

namespace AffineSignedPerm

variable {n : ℕ}

/-! ### The coordinate of a site in one direction -/

/-- The **modulus index** of the site `g` in direction `μ`: the `μ`-th coordinate of
`g.right • v` is `± v (modulusIndex μ g)`. -/
def modulusIndex (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1))) : Fin (n + 1) :=
  g.right.right⁻¹ μ

/-- The **layer sign** of the site `g` in direction `μ`: the sign of that coordinate. -/
def layerSign (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1))) : ℤˣ :=
  g.right.left μ

theorem smul_apply_eq_layerSign (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1)))
    (v : Fin (n + 1) → ℝ) :
    (g • v) μ = translationPart g μ + ((layerSign μ g : ℤ) : ℝ) * v (modulusIndex μ g) := by
  rw [smul_apply, SignedPerm.smul_apply, Units.smul_def, zsmul_eq_mul]
  rfl

theorem modulusIndex_mul (μ : Fin (n + 1)) (g h : AffineSignedPerm (Fin (n + 1))) :
    modulusIndex μ (g * h) = h.right.right⁻¹ (modulusIndex μ g) :=
  rfl

theorem layerSign_mul (μ : Fin (n + 1)) (g h : AffineSignedPerm (Fin (n + 1))) :
    layerSign μ (g * h) = layerSign μ g * h.right.left (modulusIndex μ g) :=
  rfl

/-- **The modulus index along a bond**: the bonds of types `1, …, n` interchange adjacent moduli
(type `i` the moduli `n - i` and `n + 1 - i`); types `0` and `n + 1` keep it. -/
theorem val_modulusIndex_mul_wallReflection (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : (modulusIndex μ (g * wallReflection i) : ℕ) =
      if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n ∧ (modulusIndex μ g : ℕ) + i = n then n + 1 - i
      else if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n ∧ (modulusIndex μ g : ℕ) + i = n + 1 then n - i
      else modulusIndex μ g := by
  rw [modulusIndex_mul]
  induction i using wall_induction with
  | zero => simp
  | mid c =>
    have hc := c.isLt
    have h1 : (c.rev.succ : ℕ) = n - c := by rw [Fin.val_succ, Fin.val_rev]; omega
    have h2 : (c.rev.castSucc : ℕ) = n - 1 - c := by rw [Fin.val_castSucc, Fin.val_rev]; omega
    have h3 : (c.castSucc.succ : ℕ) = c + 1 := by rw [Fin.val_succ, Fin.val_castSucc]
    simp only [wallReflection_succ_castSucc, right_inr, swap_inv, swap_apply_def, h3]
    split_ifs with ha hb <;> simp only [Fin.ext_iff, h1, h2] at * <;> omega
  | last =>
    have : ¬ (n + 1 ≤ n) := by omega
    simp [this]

/-- **The layer sign along a bond**: type `0` reverses the coordinate of the smallest modulus
`v_n`, type `n + 1` that of the largest `v₀`; the other types keep the sign. -/
theorem layerSign_mul_wallReflection (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : ((layerSign μ (g * wallReflection i) : ℤˣ) : ℤ) =
      if ((i : ℕ) = 0 ∧ (modulusIndex μ g : ℕ) = n) ∨
          ((i : ℕ) = n + 1 ∧ (modulusIndex μ g : ℕ) = 0) then -(layerSign μ g : ℤ)
      else layerSign μ g := by
  rw [layerSign_mul]
  induction i using wall_induction with
  | zero =>
    by_cases hk : (modulusIndex μ g : ℕ) = n
    · have hk' : modulusIndex μ g = Fin.last n := Fin.ext hk
      simp [hk']
    · have hk' : modulusIndex μ g ≠ Fin.last n := fun h ↦ hk (by rw [h]; rfl)
      simp [hk, hk']
  | mid c =>
    have : (c.castSucc.succ : ℕ) ≠ 0 := by simp
    have : (c.castSucc.succ : ℕ) ≠ n + 1 := by simp; omega
    have : (c : ℕ) ≠ n := c.isLt.ne
    simp [*]
  | last =>
    by_cases hk : (modulusIndex μ g : ℕ) = 0
    · have hk' : modulusIndex μ g = 0 := Fin.ext hk
      simp [hk']
    · have hk' : modulusIndex μ g ≠ 0 := fun h ↦ hk (by rw [h]; rfl)
      simp [hk, hk']

/-- **The photon site along a bond**, in direction `μ`: only type `n + 1` moves it, by the layer
sign when the modulus of the `μ`-th coordinate is the largest, `v₀`, and not at all in
direction `μ` otherwise. -/
theorem translationPart_mul_wallReflection_apply (μ : Fin (n + 1))
    (g : AffineSignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    translationPart (g * wallReflection i) μ = translationPart g μ +
      if (i : ℕ) = n + 1 ∧ (modulusIndex μ g : ℕ) = 0 then (layerSign μ g : ℤ) else 0 := by
  rw [translationPart_mul_wallReflection]
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    simp only [↓reduceIte, Pi.add_apply, SignedPerm.smul_apply, Pi.single_apply, Fin.val_last,
      true_and, modulusIndex, layerSign]
    by_cases h : g.right.right⁻¹ μ = 0
    · have h' : ((g.right.right⁻¹ μ : Fin (n + 1)) : ℕ) = 0 := by rw [h]; rfl
      rw [ite_eq_left h, ite_eq_left h', Units.smul_def, smul_eq_mul, mul_one]
    · have h' : ((g.right.right⁻¹ μ : Fin (n + 1)) : ℕ) ≠ 0 := fun h' ↦ h (Fin.ext h')
      rw [ite_eq_right h, ite_eq_right h', smul_zero]
  · have : (i : ℕ) ≠ n + 1 := fun h ↦ hi (Fin.ext (by simpa using h))
    simp [hi, this]

/-! ### Thin layers -/

/-- The **thin layer** of the site `g` in direction `μ`: `m` for the offset `-v_m`, and
`2n + 1 - m` for `+v_m` (`m = modulusIndex μ g`). -/
def thinLayer (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1))) : Fin (2 * n + 2) :=
  if (layerSign μ g : ℤ) = 1 then ⟨2 * n + 1 - modulusIndex μ g, by omega⟩
  else ⟨modulusIndex μ g, by have := (modulusIndex μ g).isLt; omega⟩

/-- The **layer index** `(2n + 2) k_μ + thinLayer μ g` of the site `g` in direction `μ`, `k` its
photon site: the thin layers of all photon slices in increasing order. -/
def chamberLayerIndex (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1))) : ℤ :=
  (2 * n + 2) * translationPart g μ + (thinLayer μ g : ℕ)

theorem val_thinLayer (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1))) :
    (thinLayer μ g : ℕ) =
      if (layerSign μ g : ℤ) = 1 then 2 * n + 1 - modulusIndex μ g else modulusIndex μ g := by
  unfold thinLayer
  split_ifs <;> rfl

/-- The offset `s_a` of the thin layer `a`: `-v_a` for `a ≤ n`, `v_{2n+1-a}` otherwise. -/
noncomputable def thinLayerOffset (v : Fin (n + 1) → ℝ) (a : Fin (2 * n + 2)) : ℝ :=
  if h : (a : ℕ) ≤ n then -v ⟨a, by omega⟩ else v ⟨2 * n + 1 - a, by omega⟩

/-- **The `μ`-th coordinate of a site** is `k_μ + s_a`, `a` its thin layer. -/
theorem smul_apply_eq_thinLayerOffset (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1)))
    (v : Fin (n + 1) → ℝ) :
    (g • v) μ = translationPart g μ + thinLayerOffset v (thinLayer μ g) := by
  rw [smul_apply_eq_layerSign]
  have hm := (modulusIndex μ g).isLt
  rcases Int.units_eq_one_or (layerSign μ g) with h | h
  · have hl : ¬ ((thinLayer μ g : ℕ) ≤ n) := by rw [val_thinLayer]; simp [h]; omega
    simp only [thinLayerOffset, hl, ↓reduceDIte, h, Units.val_one, Int.cast_one, one_mul]
    congr 2
    have hv := val_thinLayer μ g
    simp only [h, Units.val_one, ↓reduceIte] at hv
    simp only [Fin.ext_iff]
    omega
  · have hl : (thinLayer μ g : ℕ) ≤ n := by rw [val_thinLayer]; simp [h]; omega
    simp only [thinLayerOffset, hl, ↓reduceDIte, h, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_one_mul]
    congr 3
    have hv := val_thinLayer μ g
    simp only [h, Units.val_neg, Units.val_one, Int.reduceNeg] at hv
    rw [ite_eq_right (by decide)] at hv
    simp only [Fin.ext_iff]
    omega

/-- **The thin layers are ordered by the `μ`-th coordinate**: for `v` in the fundamental chamber
the offsets `-v₀ < ⋯ < -v_n < v_n < ⋯ < v₀` increase strictly with the thin layer. -/
theorem strictMono_thinLayerOffset {v : Fin (n + 1) → ℝ}
    (hv : v ∈ AffineSignedPerm.fundamentalChamber (Fin (n + 1))) :
    StrictMono (thinLayerOffset v) := by
  obtain ⟨hanti, hb⟩ := hv
  intro a b hab
  have hab' : (a : ℕ) < b := hab
  unfold thinLayerOffset
  split_ifs with ha hb'
  · exact neg_lt_neg (hanti (Fin.mk_lt_mk.2 hab'))
  · linarith [(hb ⟨a, by omega⟩).1, (hb ⟨2 * n + 1 - b, by omega⟩).1]
  · omega
  · exact hanti (Fin.mk_lt_mk.2 (by omega))

/-! ### The bond types between thin layers -/

/-- The **upward bond type** of the thin layer `a`: the type of the bond to the next thin layer,
`n - a` for `a < n`, `0` for `a = n`, `a - n` for `n < a ≤ 2n`, and `n + 1` for `a = 2n + 1`. -/
def upwardType (a : Fin (2 * n + 2)) : Fin (n + 2) :=
  if (a : ℕ) < n then ⟨n - a, by omega⟩
  else if (a : ℕ) = n then 0
  else if (a : ℕ) ≤ 2 * n then ⟨a - n, by omega⟩
  else Fin.last (n + 1)

/-- The **downward bond type** of the thin layer `a`: the upward type of the preceding layer,
`n + 1` for `a = 0`, `n + 1 - a` for `0 < a ≤ n`, `0` for `a = n + 1`, and `a - n - 1`
otherwise. -/
def downwardType (a : Fin (2 * n + 2)) : Fin (n + 2) :=
  if (a : ℕ) = 0 then Fin.last (n + 1)
  else if (a : ℕ) ≤ n then ⟨n + 1 - a, by omega⟩
  else if (a : ℕ) = n + 1 then 0
  else ⟨a - n - 1, by omega⟩

theorem val_upwardType (a : Fin (2 * n + 2)) : (upwardType a : ℕ) =
    if (a : ℕ) < n then n - a else if (a : ℕ) = n then 0
    else if (a : ℕ) ≤ 2 * n then a - n else n + 1 := by
  unfold upwardType
  split_ifs <;> rfl

theorem val_downwardType (a : Fin (2 * n + 2)) : (downwardType a : ℕ) =
    if (a : ℕ) = 0 then n + 1 else if (a : ℕ) ≤ n then n + 1 - a
    else if (a : ℕ) = n + 1 then 0 else a - n - 1 := by
  unfold downwardType
  split_ifs <;> rfl

theorem layerSign_eq_one_or (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1))) :
    (layerSign μ g : ℤ) = 1 ∨ (layerSign μ g : ℤ) = -1 := by
  rcases Int.units_eq_one_or (layerSign μ g) with h | h <;> simp [h]

/-- **The bond of type `0`** interchanges the thin layers `n` and `n + 1`. -/
theorem val_thinLayer_mul_wallReflection_zero (μ : Fin (n + 1))
    (g : AffineSignedPerm (Fin (n + 1))) : (thinLayer μ (g * wallReflection 0) : ℕ) =
      if (thinLayer μ g : ℕ) = n then n + 1 else if (thinLayer μ g : ℕ) = n + 1 then n
      else thinLayer μ g := by
  have hm := (modulusIndex μ g).isLt
  have hK := val_modulusIndex_mul_wallReflection μ g 0
  have hS := layerSign_mul_wallReflection μ g 0
  have hA := val_thinLayer μ g
  have hA' := val_thinLayer μ (g * wallReflection 0)
  have hs := layerSign_eq_one_or μ g
  simp only [Fin.val_zero] at hK hS
  generalize (modulusIndex μ g : ℕ) = K at *
  generalize (modulusIndex μ (g * wallReflection 0) : ℕ) = K' at *
  generalize (layerSign μ g : ℤ) = S at *
  generalize (layerSign μ (g * wallReflection 0) : ℤ) = S' at *
  generalize (thinLayer μ g : ℕ) = A at *
  generalize (thinLayer μ (g * wallReflection 0) : ℕ) = A' at *
  subst hA hA' hK hS
  rcases hs with rfl | rfl <;> split_ifs <;>
    (try simp only [true_and, false_and, or_false, not_true_eq_false] at *) <;>
    omega

/-- **The bond of type `c + 1`** (`c < n`) interchanges the thin layers `n - c - 1, n - c` and
`n + c + 1, n + c + 2`. -/
theorem val_thinLayer_mul_wallReflection_mid (μ : Fin (n + 1))
    (g : AffineSignedPerm (Fin (n + 1))) (c : Fin n) :
    (thinLayer μ (g * wallReflection c.castSucc.succ) : ℕ) =
      if (thinLayer μ g : ℕ) + c + 1 = n ∨ (thinLayer μ g : ℕ) = n + c + 1 then
        (thinLayer μ g : ℕ) + 1
      else if (thinLayer μ g : ℕ) + c = n ∨ (thinLayer μ g : ℕ) = n + c + 2 then
        (thinLayer μ g : ℕ) - 1
      else thinLayer μ g := by
  have hm := (modulusIndex μ g).isLt
  have hc := c.isLt
  have hK := val_modulusIndex_mul_wallReflection μ g c.castSucc.succ
  have hS := layerSign_mul_wallReflection μ g c.castSucc.succ
  have hA := val_thinLayer μ g
  have hA' := val_thinLayer μ (g * wallReflection c.castSucc.succ)
  have hs := layerSign_eq_one_or μ g
  have h3 : (c.castSucc.succ : ℕ) = c + 1 := by rw [Fin.val_succ, Fin.val_castSucc]
  rw [h3] at hK hS
  generalize (modulusIndex μ g : ℕ) = K at *
  generalize (modulusIndex μ (g * wallReflection c.castSucc.succ) : ℕ) = K' at *
  generalize (layerSign μ g : ℤ) = S at *
  generalize (layerSign μ (g * wallReflection c.castSucc.succ) : ℤ) = S' at *
  generalize (thinLayer μ g : ℕ) = A at *
  generalize (thinLayer μ (g * wallReflection c.castSucc.succ) : ℕ) = A' at *
  generalize (c : ℕ) = C at *
  subst hA hA' hK hS
  rcases hs with rfl | rfl <;> split_ifs <;>
    (try simp only [false_and, false_or, not_true_eq_false] at *) <;>
    omega

/-- **The bond of type `n + 1`** interchanges the thin layers `0` and `2n + 1`. -/
theorem val_thinLayer_mul_wallReflection_last (μ : Fin (n + 1))
    (g : AffineSignedPerm (Fin (n + 1))) :
    (thinLayer μ (g * wallReflection (Fin.last (n + 1))) : ℕ) =
      if (thinLayer μ g : ℕ) = 0 then 2 * n + 1 else if (thinLayer μ g : ℕ) = 2 * n + 1 then 0
      else thinLayer μ g := by
  have hm := (modulusIndex μ g).isLt
  have hK := val_modulusIndex_mul_wallReflection μ g (Fin.last (n + 1))
  have hS := layerSign_mul_wallReflection μ g (Fin.last (n + 1))
  have hA := val_thinLayer μ g
  have hA' := val_thinLayer μ (g * wallReflection (Fin.last (n + 1)))
  have hs := layerSign_eq_one_or μ g
  simp only [Fin.val_last] at hK hS
  generalize (modulusIndex μ g : ℕ) = K at *
  generalize (modulusIndex μ (g * wallReflection (Fin.last (n + 1))) : ℕ) = K' at *
  generalize (layerSign μ g : ℤ) = S at *
  generalize (layerSign μ (g * wallReflection (Fin.last (n + 1))) : ℤ) = S' at *
  generalize (thinLayer μ g : ℕ) = A at *
  generalize (thinLayer μ (g * wallReflection (Fin.last (n + 1))) : ℕ) = A' at *
  subst hA hA' hK hS
  rcases hs with rfl | rfl <;> split_ifs <;>
    (try simp only [true_and, false_and, false_or, not_true_eq_false] at *) <;>
    omega

/-- **The photon site along the bond of type `n + 1`**: it moves by `+e_μ` from the last thin
layer, by `-e_μ` from the first one, and keeps its `μ`-th coordinate from an interior thin layer
(a link of the slice). -/
theorem translationPart_mul_wallReflection_last_apply (μ : Fin (n + 1))
    (g : AffineSignedPerm (Fin (n + 1))) :
    translationPart (g * wallReflection (Fin.last (n + 1))) μ = translationPart g μ +
      if (thinLayer μ g : ℕ) = 2 * n + 1 then 1 else if (thinLayer μ g : ℕ) = 0 then -1 else 0 := by
  have hm := (modulusIndex μ g).isLt
  have hA := val_thinLayer μ g
  have hs := layerSign_eq_one_or μ g
  rw [translationPart_mul_wallReflection_apply]
  simp only [Fin.val_last, true_and]
  congr 1
  generalize (modulusIndex μ g : ℕ) = K at *
  generalize (layerSign μ g : ℤ) = S at *
  generalize (thinLayer μ g : ℕ) = A at *
  subst hA
  rcases hs with rfl | rfl <;> split_ifs <;>
    (try simp only [not_true_eq_false] at *) <;>
    omega

/-- **[M] Lemma 12.1, the bonds between thin layers**: along the bond of type `i` the layer
index rises by one if `i` is the upward type of the thin layer, falls by one if it is the
downward type, and is unchanged otherwise. In particular the bond of type `n + 1` from the last
thin layer moves the photon site by `e_μ` to the first thin layer of the next slice. -/
theorem chamberLayerIndex_mul_wallReflection (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : chamberLayerIndex μ (g * wallReflection i) =
      if i = upwardType (thinLayer μ g) then chamberLayerIndex μ g + 1
      else if i = downwardType (thinLayer μ g) then chamberLayerIndex μ g - 1
      else chamberLayerIndex μ g := by
  have ha := (thinLayer μ g).isLt
  have hu := val_upwardType (thinLayer μ g)
  have hd := val_downwardType (thinLayer μ g)
  simp only [chamberLayerIndex, Fin.ext_iff]
  induction i using wall_induction with
  | zero =>
    have hA' := val_thinLayer_mul_wallReflection_zero μ g
    have ht : translationPart (g * wallReflection 0) μ = translationPart g μ := by
      rw [translationPart_mul_wallReflection_apply, ite_eq_right (by simp), add_zero]
    rw [ht, Fin.val_zero]
    generalize (2 * (n : ℤ) + 2) * translationPart g μ = P
    generalize (thinLayer μ (g * wallReflection 0) : ℕ) = A' at *
    generalize (upwardType (thinLayer μ g) : ℕ) = U at *
    generalize (downwardType (thinLayer μ g) : ℕ) = D at *
    generalize (thinLayer μ g : ℕ) = A at *
    subst hA' hu hd
    split_ifs <;> push_cast <;>
      (try simp only [not_true_eq_false] at *) <;>
      omega
  | mid c =>
    have hc := c.isLt
    have hA' := val_thinLayer_mul_wallReflection_mid μ g c
    have h3 : (c.castSucc.succ : ℕ) = c + 1 := by rw [Fin.val_succ, Fin.val_castSucc]
    have ht : translationPart (g * wallReflection c.castSucc.succ) μ = translationPart g μ := by
      rw [translationPart_mul_wallReflection_apply, ite_eq_right (by rw [h3]; omega), add_zero]
    rw [ht, h3]
    generalize (2 * (n : ℤ) + 2) * translationPart g μ = P
    generalize (thinLayer μ (g * wallReflection c.castSucc.succ) : ℕ) = A' at *
    generalize (upwardType (thinLayer μ g) : ℕ) = U at *
    generalize (downwardType (thinLayer μ g) : ℕ) = D at *
    generalize (thinLayer μ g : ℕ) = A at *
    generalize (c : ℕ) = C at *
    subst hA' hu hd
    split_ifs <;> push_cast <;> first | omega | simp_all
  | last =>
    have hA' := val_thinLayer_mul_wallReflection_last μ g
    rw [translationPart_mul_wallReflection_last_apply, mul_add, Fin.val_last]
    generalize (2 * (n : ℤ) + 2) * translationPart g μ = P
    generalize (thinLayer μ (g * wallReflection (Fin.last (n + 1))) : ℕ) = A' at *
    generalize (upwardType (thinLayer μ g) : ℕ) = U at *
    generalize (downwardType (thinLayer μ g) : ℕ) = D at *
    generalize (thinLayer μ g : ℕ) = A at *
    subst hA' hu hd
    split_ifs <;> push_cast <;>
      (try simp only [not_true_eq_false] at *) <;>
      omega

theorem upwardType_ne_downwardType (a : Fin (2 * n + 2)) : upwardType a ≠ downwardType a := by
  rw [Ne, Fin.ext_iff, val_upwardType, val_downwardType]
  have := a.isLt
  split_ifs <;> first | omega | simp

/-- **Exactly `n` bonds stay in the thin layer** (two in three dimensions). -/
theorem card_sameLayerTypes (a : Fin (2 * n + 2)) :
    #{i | i ≠ upwardType a ∧ i ≠ downwardType a} = n := by
  have h : ({i | i ≠ upwardType a ∧ i ≠ downwardType a} : Finset (Fin (n + 2))) =
      (univ.erase (upwardType a)).erase (downwardType a) := by
    ext i
    simp [and_comm]
  rw [h, card_erase_of_mem (by simpa using (upwardType_ne_downwardType a).symm),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- **[M] Lemma 12.1 in three dimensions, the upward types**: `2, 1, 0, 1, 2, 3` from the thin
layers one to six. -/
theorem upwardType_three : (upwardType (n := 2) : Fin 6 → Fin 4) = ![2, 1, 0, 1, 2, 3] := by
  funext a
  fin_cases a <;> rfl

/-- **[M] Lemma 12.1 in three dimensions, the same-layer types**: `0, 1` in layers one and six,
`0, 3` in layers two and five, `2, 3` in layers three and four. -/
theorem sameLayerTypes_three : (fun a : Fin 6 ↦ ({i | i ≠ upwardType (n := 2) a ∧
    i ≠ downwardType (n := 2) a} : Finset (Fin 4))) =
      ![{0, 1}, {0, 3}, {2, 3}, {2, 3}, {0, 3}, {0, 1}] := by
  funext a
  fin_cases a <;> decide

/-! ### Photon phases along the bonds -/

/-- **The lower ends of the bonds over a link**: if the bond of type `n + 1` at `g` runs along
`e_ν` (`g.right • e₀ = e_ν`), then `g` lies in the last thin layer in direction `ν` (a time
link from `j` to `j + 1`) and in an interior thin layer in every other direction `μ` (a link of
the slice). -/
theorem thinLayer_of_smul_single_eq {g : AffineSignedPerm (Fin (n + 1))} {ν : Fin (n + 1)}
    (h : g.right • (Pi.single 0 1 : Fin (n + 1) → ℤ) = Pi.single ν 1) (μ : Fin (n + 1)) :
    ((thinLayer μ g : ℕ) = 2 * n + 1 ↔ μ = ν) ∧ (thinLayer μ g : ℕ) ≠ 0 := by
  rw [SignedPerm.smul_single_one_eq_single_one_iff] at h
  obtain ⟨hσ, hε⟩ := h
  have hm := (modulusIndex μ g).isLt
  have hk : modulusIndex μ g = 0 ↔ μ = ν := by
    rw [modulusIndex, Perm.inv_eq_iff_eq, ← hσ]
  have hA := val_thinLayer μ g
  by_cases hμ : μ = ν
  · subst hμ
    have h0 : (modulusIndex μ g : ℕ) = 0 := by rw [hk.2 rfl]; rfl
    have h1 : (layerSign μ g : ℤ) = 1 := by simp [layerSign, hε]
    rw [h0, h1] at hA
    simp only [↓reduceIte] at hA
    omega
  · have h0 : (modulusIndex μ g : ℕ) ≠ 0 := fun h0 ↦ hμ (hk.1 (Fin.ext h0))
    have hs := layerSign_eq_one_or μ g
    simp only [hμ, iff_false]
    generalize (modulusIndex μ g : ℕ) = K at *
    generalize (layerSign μ g : ℤ) = S at *
    generalize (thinLayer μ g : ℕ) = A at *
    subst hA
    rcases hs with rfl | rfl <;> split_ifs <;>
    (try simp only [not_true_eq_false] at *) <;>
    omega

/-- The thin layer depends only on the linear part. -/
theorem thinLayer_mk (μ : Fin (n + 1)) (k : Multiplicative (Fin (n + 1) → ℤ))
    (r : SignedPerm (Fin (n + 1))) :
    thinLayer μ (⟨k, r⟩ : AffineSignedPerm (Fin (n + 1))) =
      thinLayer μ (inr r : AffineSignedPerm (Fin (n + 1))) :=
  rfl

/-- **[M] Lemma 12.1, the eight bonds over a spatial link**: in three dimensions, over a link in
direction `ν ≠ μ` exactly two of the eight lower ends lie in each interior thin layer
(`1 ≤ a ≤ 4`; the first coordinates `-v₂, -v₃, v₃, v₂` twice each). -/
theorem card_lowerEnd_thinLayer_three (k : Fin 3 → ℤ) {μ ν : Fin 3} (hμν : μ ≠ ν) {a : Fin 6}
    (ha₁ : 1 ≤ (a : ℕ)) (ha₄ : (a : ℕ) ≤ 4) :
    Nat.card {g : AffineSignedPerm (Fin 3) // translationPart g = k ∧
      g.right • (Pi.single 0 1 : Fin 3 → ℤ) = Pi.single ν 1 ∧ thinLayer (n := 2) μ g = a} = 2 := by
  have hcount : ∀ μ ν : Fin 3, ∀ a : Fin 6, μ ≠ ν → 1 ≤ (a : ℕ) → (a : ℕ) ≤ 4 →
      Fintype.card {r : SignedPerm (Fin 3) // r • (Pi.single 0 1 : Fin 3 → ℤ) = Pi.single ν 1 ∧
        thinLayer (n := 2) μ (inr r : AffineSignedPerm (Fin 3)) = a} = 2 := by
    decide
  have e : {g : AffineSignedPerm (Fin 3) // translationPart g = k ∧
      g.right • (Pi.single 0 1 : Fin 3 → ℤ) = Pi.single ν 1 ∧ thinLayer (n := 2) μ g = a} ≃
      {r : SignedPerm (Fin 3) // r • (Pi.single 0 1 : Fin 3 → ℤ) = Pi.single ν 1 ∧
        thinLayer (n := 2) μ (inr r : AffineSignedPerm (Fin 3)) = a} := {
    toFun g := ⟨g.1.right, g.2.2.1, g.2.2.2⟩
    invFun r := ⟨⟨Multiplicative.ofAdd k, r.1⟩, rfl, r.2.1, r.2.2⟩
    left_inv g := by
      obtain ⟨⟨k', r⟩, hk, -⟩ := g
      subst hk
      rfl
    right_inv r := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact hcount μ ν a hμν ha₁ ha₄

/-- **The time links**: over a link in direction `μ` all eight lower ends lie in the last thin
layer `2n + 1` (first coordinate `v₀`). -/
theorem thinLayer_eq_last_of_smul_single_eq {g : AffineSignedPerm (Fin (n + 1))} {μ : Fin (n + 1)}
    (h : g.right • (Pi.single 0 1 : Fin (n + 1) → ℤ) = Pi.single μ 1) :
    (thinLayer μ g : ℕ) = 2 * n + 1 :=
  ((thinLayer_of_smul_single_eq h μ).1).2 rfl

/-! ### The thin-layer recursion -/

/-- The thin layer is the layer index modulo `2n + 2`. -/
theorem thinLayer_eq_emod (μ : Fin (n + 1)) (g : AffineSignedPerm (Fin (n + 1))) :
    ((thinLayer μ g : ℕ) : ℤ) = chamberLayerIndex μ g % (2 * n + 2) := by
  have h := (thinLayer μ g).isLt
  rw [chamberLayerIndex, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

theorem val_thinLayer_add_one (a : Fin (2 * n + 2)) :
    ((a + 1 : Fin (2 * n + 2)) : ℕ) = if (a : ℕ) = 2 * n + 1 then 0 else (a : ℕ) + 1 := by
  have h := Fin.val_add_one (n := 2 * n + 1) a
  rw [h]
  congr 1
  simp [Fin.ext_iff]

/-- **The matching neighbour lies in the next thin layer**: `x' = x s_{up}` has thin layer
`thinLayer x + 1` (modulo `2n + 2`). -/
theorem thinLayer_mul_wallReflection_upwardType (μ : Fin (n + 1))
    (g : AffineSignedPerm (Fin (n + 1))) :
    thinLayer μ (g * wallReflection (upwardType (thinLayer μ g))) = thinLayer μ g + 1 := by
  have h := chamberLayerIndex_mul_wallReflection μ g (upwardType (thinLayer μ g))
  rw [ite_eq_left rfl] at h
  have hA' := thinLayer_eq_emod μ (g * wallReflection (upwardType (thinLayer μ g)))
  rw [h] at hA'
  apply Fin.ext
  rw [val_thinLayer_add_one]
  have ha := (thinLayer μ g).isLt
  have ha' := (thinLayer μ (g * wallReflection (upwardType (thinLayer μ g)))).isLt
  have hL : chamberLayerIndex μ g = (2 * n + 2) * translationPart g μ + (thinLayer μ g : ℕ) := rfl
  rw [hL, add_assoc, Int.mul_add_emod_self_left] at hA'
  split_ifs with hlast
  · rw [hlast] at hA'
    have : ((2 * n + 1 : ℕ) : ℤ) + 1 = 2 * n + 2 := by push_cast; ring
    rw [this, Int.emod_self] at hA'
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hA'
    omega

theorem downwardType_add_one (a : Fin (2 * n + 2)) : downwardType (a + 1) = upwardType a := by
  apply Fin.ext
  have := a.isLt
  have h1 := val_thinLayer_add_one a
  rw [val_downwardType, val_upwardType]
  generalize ((a + 1 : Fin (2 * n + 2)) : ℕ) = b at *
  generalize (a : ℕ) = c at *
  subst h1
  by_cases hc : c = 2 * n + 1
  · simp only [hc, ↓reduceIte]
    split_ifs <;> omega
  · simp only [hc, ↓reduceIte]
    split_ifs <;> first | omega | contradiction

/-- **[LP1, §8.2], the recursion step**: the matching neighbour `x' = x s_{up}` of `x` has exactly
one neighbour in the thin layer of `x`, namely `x` itself; its other neighbours lie in its own
thin layer or the next one. -/
theorem chamberLayerIndex_mul_wallReflection_eq_sub_one_iff (μ : Fin (n + 1))
    (g : AffineSignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    chamberLayerIndex μ (g * wallReflection (upwardType (thinLayer μ g)) * wallReflection i) =
        chamberLayerIndex μ (g * wallReflection (upwardType (thinLayer μ g))) - 1 ↔
      i = upwardType (thinLayer μ g) := by
  set x' := g * wallReflection (upwardType (thinLayer μ g))
  have hup := thinLayer_mul_wallReflection_upwardType μ g
  have hdown : downwardType (thinLayer μ x') = upwardType (thinLayer μ g) := by
    rw [hup, downwardType_add_one]
  rw [chamberLayerIndex_mul_wallReflection, hdown]
  have hne := upwardType_ne_downwardType (thinLayer μ x')
  rw [hdown] at hne
  constructor
  · intro h
    split_ifs at h with h1 h2
    · omega
    · exact h2
    · omega
  · rintro rfl
    rw [ite_eq_right (Ne.symm hne), ite_eq_left rfl]

theorem mul_wallReflection_mul_wallReflection_self (g : AffineSignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : g * wallReflection i * wallReflection i = g := by
  rw [mul_assoc, wallReflection_mul_self, mul_one]

theorem upwardType_sub_one (a : Fin (2 * n + 2)) : upwardType (a - 1) = downwardType a := by
  rw [← downwardType_add_one, sub_add_cancel]

/-- **The downward matching neighbour lies in the preceding thin layer**: `x s_{down}` has thin
layer `thinLayer x - 1` (modulo `2n + 2`). -/
theorem thinLayer_mul_wallReflection_downwardType (μ : Fin (n + 1))
    (g : AffineSignedPerm (Fin (n + 1))) :
    thinLayer μ (g * wallReflection (downwardType (thinLayer μ g))) = thinLayer μ g - 1 := by
  have h := chamberLayerIndex_mul_wallReflection μ g (downwardType (thinLayer μ g))
  rw [ite_eq_right (upwardType_ne_downwardType _).symm, ite_eq_left rfl] at h
  have hA' := thinLayer_eq_emod μ (g * wallReflection (downwardType (thinLayer μ g)))
  rw [h] at hA'
  apply Fin.ext
  rw [Fin.coe_sub_one]
  have ha := (thinLayer μ g).isLt
  have hL : chamberLayerIndex μ g = (2 * n + 2) * translationPart g μ + (thinLayer μ g : ℕ) := rfl
  rw [hL, add_sub_assoc, Int.mul_add_emod_self_left] at hA'
  have hm : (-1 : ℤ) % (2 * n + 2) = 2 * n + 1 := by
    rw [show (-1 : ℤ) = (2 * n + 1) + (2 * n + 2) * (-1) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
  split_ifs with hzero
  · have h0 : ((thinLayer μ g : ℕ) : ℤ) = 0 := by rw [hzero]; rfl
    rw [h0, zero_sub, hm] at hA'
    omega
  · have hpos : 0 < (thinLayer μ g : ℕ) := Nat.pos_of_ne_zero fun h ↦ hzero (Fin.ext h)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hA'
    omega

/-! ### Layers of the chamber sites over a torus -/

section Torus

variable {X : Type*} [AddCommGroup X] {N : ℕ}

/-- **The layer of a chamber site `(k, r)` over `X`** in direction `μ`, modulo `N`: `H k` plus its
thin layer, for a height `H : X →+ ZMod N` with `H (p v) = (2n + 2) v_μ`
(`siteLayer_chamberNeighbor`); the image of `chamberLayerIndex`. -/
def siteLayer (H : X →+ ZMod N) (μ : Fin (n + 1)) (x : X × SignedPerm (Fin (n + 1))) : ZMod N :=
  H x.1 + ((thinLayer μ (inr x.2) : ℕ) : ZMod N)

/-- **The layer along a bond** ([LP1, §8.2]): it rises by one along the upward type of the thin
layer, falls by one along the downward type, and is unchanged along the others. -/
theorem siteLayer_chamberNeighbor {p : (Fin (n + 1) → ℤ) →+ X} {H : X →+ ZMod N}
    {μ : Fin (n + 1)} (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    siteLayer H μ (chamberNeighbor p x i) = siteLayer H μ x +
      if i = upwardType (thinLayer μ (inr x.2)) then 1
      else if i = downwardType (thinLayer μ (inr x.2)) then -1 else 0 := by
  have h := chamberLayerIndex_mul_wallReflection μ (inr x.2) i
  have hg : chamberLayerIndex μ (inr x.2 * wallReflection i) =
      (2 * n + 2) * (x.2 • translationPart (wallReflection i : AffineSignedPerm (Fin (n + 1)))) μ +
        (thinLayer μ (inr (x.2 * (wallReflection i : AffineSignedPerm (Fin (n + 1))).right)) :
          ℕ) := by
    rw [chamberLayerIndex, translationPart_mul, translationPart_inr, zero_add]
    rfl
  have h0 : chamberLayerIndex μ (inr x.2) = (thinLayer μ (inr x.2) : ℕ) := by
    rw [chamberLayerIndex, translationPart_inr]
    simp
  rw [hg, h0] at h
  have hc := congrArg (fun z : ℤ ↦ (z : ZMod N)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hc
  simp only [siteLayer, chamberNeighbor, chamberAct, map_add, hH]
  push_cast at hc ⊢
  rw [add_assoc, hc]
  split_ifs <;> ring

/-- **The upward neighbour is one layer up.** -/
theorem siteLayer_chamberNeighbor_upwardType {p : (Fin (n + 1) → ℤ) →+ X} {H : X →+ ZMod N}
    {μ : Fin (n + 1)} (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    (x : X × SignedPerm (Fin (n + 1))) :
    siteLayer H μ (chamberNeighbor p x (upwardType (thinLayer μ (inr x.2)))) =
      siteLayer H μ x + 1 := by
  rw [siteLayer_chamberNeighbor hH, ite_eq_left rfl]

/-- **The downward neighbour is one layer down.** -/
theorem siteLayer_chamberNeighbor_downwardType {p : (Fin (n + 1) → ℤ) →+ X} {H : X →+ ZMod N}
    {μ : Fin (n + 1)} (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    (x : X × SignedPerm (Fin (n + 1))) :
    siteLayer H μ (chamberNeighbor p x (downwardType (thinLayer μ (inr x.2)))) =
      siteLayer H μ x + -1 := by
  rw [siteLayer_chamberNeighbor hH, ite_eq_right (upwardType_ne_downwardType _).symm,
    ite_eq_left rfl]

/-- **Only the upward bond rises one layer** (for `N ≥ 3`). -/
theorem eq_upwardType_of_siteLayer {p : (Fin (n + 1) → ℤ) →+ X} {H : X →+ ZMod N}
    {μ : Fin (n + 1)} (hN : 3 ≤ N) (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (h : siteLayer H μ (chamberNeighbor p x i) = siteLayer H μ x + 1) :
    i = upwardType (thinLayer μ (inr x.2)) := by
  have : Fact (2 < N) := ⟨by omega⟩
  have : Fact (1 < N) := ⟨by omega⟩
  rw [siteLayer_chamberNeighbor hH] at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd (add_left_cancel h) ZMod.neg_one_ne_one
  · exact absurd (add_left_cancel h).symm (one_ne_zero (α := ZMod N))

/-- **Only the downward bond falls one layer** (for `N ≥ 3`). -/
theorem eq_downwardType_of_siteLayer {p : (Fin (n + 1) → ℤ) →+ X} {H : X →+ ZMod N}
    {μ : Fin (n + 1)} (hN : 3 ≤ N) (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (h : siteLayer H μ (chamberNeighbor p x i) = siteLayer H μ x + -1) :
    i = downwardType (thinLayer μ (inr x.2)) := by
  have : Fact (2 < N) := ⟨by omega⟩
  have : Fact (1 < N) := ⟨by omega⟩
  rw [siteLayer_chamberNeighbor hH] at h
  split_ifs at h with h1 h2
  · exact absurd (add_left_cancel h).symm ZMod.neg_one_ne_one
  · exact h2
  · exact absurd (add_left_cancel h).symm (neg_ne_zero.2 (one_ne_zero (α := ZMod N)))

/-- **The upward matching** ([LP1, §8.2], `R^+_𝕃`, for `N ≥ 3`): the upward neighbour `x'` of
`x` leaves the layer of `x`, is reached from `x` only along the upward bond, and the only bond from
`x'` back to the layer of `x` is the upward bond of `x`. -/
theorem siteLayer_matching_upwardType {p : (Fin (n + 1) → ℤ) →+ X} {H : X →+ ZMod N}
    {μ : Fin (n + 1)} (hN : 3 ≤ N) (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    (x : X × SignedPerm (Fin (n + 1))) :
    siteLayer H μ (chamberNeighbor p x (upwardType (thinLayer μ (inr x.2)))) ≠
        siteLayer H μ x ∧
      (∀ i, chamberNeighbor p x i = chamberNeighbor p x (upwardType (thinLayer μ (inr x.2))) →
        i = upwardType (thinLayer μ (inr x.2))) ∧
      ∀ i, siteLayer H μ (chamberNeighbor p
          (chamberNeighbor p x (upwardType (thinLayer μ (inr x.2)))) i) = siteLayer H μ x →
        i = upwardType (thinLayer μ (inr x.2)) := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hup := siteLayer_chamberNeighbor_upwardType (p := p) hH x
  refine ⟨fun h ↦ one_ne_zero (add_eq_left.1 (hup.symm.trans h)), fun i hi ↦
    eq_upwardType_of_siteLayer hN hH (by rw [hi, hup]), fun i hi ↦ ?_⟩
  have hthin : thinLayer μ (inr (chamberNeighbor p x (upwardType (thinLayer μ (inr x.2)))).2) =
      thinLayer μ (inr x.2) + 1 :=
    thinLayer_mul_wallReflection_upwardType μ (inr x.2)
  have h := eq_downwardType_of_siteLayer hN hH (x := chamberNeighbor p x _) (i := i)
    (by rw [hi, hup, add_neg_cancel_right])
  rwa [hthin, downwardType_add_one] at h

/-- **The downward matching** ([LP1, §8.2], `R^-_𝕃`, for `N ≥ 3`). -/
theorem siteLayer_matching_downwardType {p : (Fin (n + 1) → ℤ) →+ X} {H : X →+ ZMod N}
    {μ : Fin (n + 1)} (hN : 3 ≤ N) (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    (x : X × SignedPerm (Fin (n + 1))) :
    siteLayer H μ (chamberNeighbor p x (downwardType (thinLayer μ (inr x.2)))) ≠
        siteLayer H μ x ∧
      (∀ i, chamberNeighbor p x i = chamberNeighbor p x (downwardType (thinLayer μ (inr x.2))) →
        i = downwardType (thinLayer μ (inr x.2))) ∧
      ∀ i, siteLayer H μ (chamberNeighbor p
          (chamberNeighbor p x (downwardType (thinLayer μ (inr x.2)))) i) = siteLayer H μ x →
        i = downwardType (thinLayer μ (inr x.2)) := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hdn := siteLayer_chamberNeighbor_downwardType (p := p) hH x
  refine ⟨fun h ↦ neg_ne_zero.2 (one_ne_zero (α := ZMod N)) (add_eq_left.1 (hdn.symm.trans h)),
    fun i hi ↦ eq_downwardType_of_siteLayer hN hH (by rw [hi, hdn]), fun i hi ↦ ?_⟩
  have hthin : thinLayer μ (inr (chamberNeighbor p x (downwardType (thinLayer μ (inr x.2)))).2) =
      thinLayer μ (inr x.2) - 1 :=
    thinLayer_mul_wallReflection_downwardType μ (inr x.2)
  have h := eq_upwardType_of_siteLayer hN hH (x := chamberNeighbor p x _) (i := i)
    (by rw [hi, hdn, neg_add_cancel_right])
  rwa [hthin, upwardType_sub_one] at h

end Torus

end AffineSignedPerm
