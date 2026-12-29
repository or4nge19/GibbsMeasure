/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Relative
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.UnitCube

/-!
# Polymer gases through fixed regions

In the exponentiation of T. Bałaban, CMP 122 (1989) 355, (1.90)–(1.99), the field in the large
field regions `Y_i` is fixed while the polymer expansion is built: the operations `𝐓′_k(Y_i)` act
outside the bracket of (1.72). The polymers are localization domains `X`; two of them are
incompatible when their parts **outside** the regions touch, and two polymers sharing a region
only are compatible. The size of a polymer is the relative tree length `d_{k,∪Y_i}(X)` of (1.67)
(`EuclideanSpace.torusTreeLengthRel`): a tree inside `X` must meet the cubes of `X` outside the
regions, and pays for its length inside them too. The regions carry no budget: "there are no
summations over these domains, they are fixed" (p. 391).

For a set `𝒴` of regions on the torus `(ℤ/N)ᵈ`, with union `R`:

* `SimpleGraph.regionHull G 𝒴 S`: `S` together with the regions it touches. A localization domain
  meets `Z̃` in whole components (p. 377), so a domain is the hull of its part outside the regions,
  `X = regionHull 𝒴 (X \ R)`; the hull commutes with unions (`regionHull_union`).
* `SimpleGraph.regionOverlapGraph G R`: the incompatibility, the overlap graph read on `X \ R`.
* The Kotecký–Preiss supports are the stars of the parts outside, `starFinset (X \ R)`; the size
  of a support `T` is `regionSize 𝒴 T = d_rel(regionHull 𝒴 T.toLeft)`.
* `EuclideanSpace.card_starFinset_sdiff_le_regionSize` (G1),
  `EuclideanSpace.sum_exp_neg_mul_regionSize_le` (G2: the count through an outside cube, twice
  `EuclideanSpace.sum_exp_neg_mul_torusTreeLengthRel_le`), and
  `EuclideanSpace.regionSize_biUnion_le` (G3: the composition through cubes outside `R`).
* `EuclideanSpace.indepPartitionFunction_regionOverlapGraph_eq_exp` and
  `EuclideanSpace.norm_localClusterSum_regionOverlapGraph_le`: for activities
  `‖w X‖ ≤ ε e^{-κ d_rel(X)}`, the partition function is `exp ∑_T P(T)` and
  `‖P(T)‖ ≤ ε K₀ e^{c₁} e^{-κ′ d_rel(regionHull 𝒴 T.toLeft)}` (CMP 122 (1.98)–(1.99)), with
  `c₁ = (2d + 1) 3ᵈ`, `K₀ = 2 K_d`, `κ ≥ κ′ + κ_d + c₁` and `ε K₀ e^{c₁ + κ′ √(d + 3)} ≤ 1`.
  The activities are data; the bound on them is the hypothesis.
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

open Classical in
/-- **The polymer with outside part `S`**: `S` together with the regions of `𝒴` that it touches
(shares a vertex with, or contains a vertex adjacent to). -/
def regionHull (𝒴 : Finset (Finset V)) (S : Finset V) : Finset V :=
  S ∪ (𝒴.filter fun Y => ∃ y ∈ Y, ∃ s ∈ S, y = s ∨ G.Adj y s).biUnion id

variable {G}

theorem subset_regionHull (𝒴 : Finset (Finset V)) (S : Finset V) : S ⊆ G.regionHull 𝒴 S :=
  subset_union_left

/-- The hull commutes with unions. -/
theorem regionHull_union (𝒴 : Finset (Finset V)) (S T : Finset V) :
    G.regionHull 𝒴 (S ∪ T) = G.regionHull 𝒴 S ∪ G.regionHull 𝒴 T := by
  classical
  ext v
  simp only [regionHull, mem_union, mem_biUnion, mem_filter, id]
  constructor
  · rintro ((hv | hv) | ⟨Y, ⟨hY, y, hy, s, hs | hs, hys⟩, hvY⟩)
    · exact Or.inl (Or.inl hv)
    · exact Or.inr (Or.inl hv)
    · exact Or.inl (Or.inr ⟨Y, ⟨hY, y, hy, s, hs, hys⟩, hvY⟩)
    · exact Or.inr (Or.inr ⟨Y, ⟨hY, y, hy, s, hs, hys⟩, hvY⟩)
  · rintro ((hv | ⟨Y, ⟨hY, y, hy, s, hs, hys⟩, hvY⟩) |
      (hv | ⟨Y, ⟨hY, y, hy, s, hs, hys⟩, hvY⟩))
    · exact Or.inl (Or.inl hv)
    · exact Or.inr ⟨Y, ⟨hY, y, hy, s, Or.inl hs, hys⟩, hvY⟩
    · exact Or.inl (Or.inr hv)
    · exact Or.inr ⟨Y, ⟨hY, y, hy, s, Or.inr hs, hys⟩, hvY⟩

/-- The hull is monotone. -/
theorem regionHull_mono (𝒴 : Finset (Finset V)) {S T : Finset V} (h : S ⊆ T) :
    G.regionHull 𝒴 S ⊆ G.regionHull 𝒴 T := by
  rw [← union_eq_right.2 h, regionHull_union]
  exact subset_union_left

@[simp]
theorem regionHull_empty (𝒴 : Finset (Finset V)) : G.regionHull 𝒴 ∅ = ∅ := by
  simp [regionHull]

theorem regionHull_biUnion (𝒴 : Finset (Finset V)) {ι : Type*} (s : Finset ι)
    (S : ι → Finset V) :
    G.regionHull 𝒴 (s.biUnion S) = s.biUnion fun i => G.regionHull 𝒴 (S i) := by
  rw [← sup_eq_biUnion, ← sup_eq_biUnion]
  exact apply_sup_eq_sup_comp _ (regionHull_union 𝒴) (regionHull_empty 𝒴)

/-- **Polymers equal to the hull of their outside parts are determined by them.** -/
theorem injOn_sdiff_of_eq_regionHull {𝒴 : Finset (Finset V)} {R : Finset V}
    {Λ : Finset (Finset V)} (hΛ : ∀ X ∈ Λ, X = G.regionHull 𝒴 (X \ R)) :
    Set.InjOn (· \ R) (Λ : Set (Finset V)) :=
  fun X hX Y hY h => by rw [hΛ X hX, hΛ Y hY]; exact congrArg _ h

variable (G)

/-- **The incompatibility of polymers through fixed regions** (CMP 122 (1.90)): two vertex sets
are incompatible when their parts outside `R` touch. Polymers sharing a region only are
compatible: the field in the regions is fixed. -/
def regionOverlapGraph (R : Finset V) : SimpleGraph (Finset V) :=
  G.overlapGraph.comap (· \ R)

instance [DecidableRel G.Adj] (R : Finset V) : DecidableRel (G.regionOverlapGraph R).Adj :=
  fun X Y => inferInstanceAs (Decidable (G.overlapGraph.Adj (X \ R) (Y \ R)))

variable {G}

theorem regionOverlapGraph_adj {R X Y : Finset V} :
    (G.regionOverlapGraph R).Adj X Y ↔ G.overlapGraph.Adj (X \ R) (Y \ R) :=
  Iff.rfl

/-- Incompatible polymers have overlapping stars of their outside parts. -/
theorem not_disjoint_starFinset_of_regionOverlapGraph_adj [G.LocallyFinite] {R X Y : Finset V}
    (h : (G.regionOverlapGraph R).Adj X Y) :
    ¬ Disjoint (G.starFinset (X \ R)) (G.starFinset (Y \ R)) :=
  (overlapGraph_adj_iff_not_disjoint_starFinset.1 h).2

end SimpleGraph

namespace EuclideanSpace

open SimpleGraph
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The rate `κ_d = 2·3ᵈ (2 log (2·3ᵈ) + 1 + log 2)` of the count through an outside cube
(`sum_exp_neg_mul_torusTreeLengthRel_le`). -/
def relativeCountRate (d : ℕ) : ℝ :=
  2 * 3 ^ d * (2 * Real.log (2 * 3 ^ d) + 1 + Real.log 2)

/-- The constant `K_d = 2^{2·3ᵈ} e^{2·3ᵈ (2 log (2·3ᵈ) + 1)} / ((2·3ᵈ)² (e - 1))` of the count
through an outside cube (`sum_exp_neg_mul_torusTreeLengthRel_le`). -/
def relativeCountConst (d : ℕ) : ℝ :=
  Real.exp (2 * 3 ^ d * Real.log 2) *
    (Real.exp (2 * 3 ^ d * (2 * Real.log (2 * 3 ^ d) + 1)) / ((2 * 3 ^ d) ^ 2 * (Real.exp 1 - 1)))

theorem relativeCountConst_nonneg (d : ℕ) : 0 ≤ relativeCountConst d := by
  have : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  unfold relativeCountConst
  positivity

/-- **The size of a Kotecký–Preiss support** in the gas through the regions `𝒴` (union `R`): the
relative tree length of the polymer whose outside part is the vertex part of the support. -/
def regionSize (N : ℕ) (𝒴 : Finset (Finset (ι → ZMod N))) (R : Finset (ι → ZMod N))
    (T : Finset ((ι → ZMod N) ⊕ Sym2 (ι → ZMod N))) : ℝ :=
  (torusTreeLengthRel N ((cubeWallGraph ι (ZMod N)).regionHull 𝒴 T.toLeft) R).toReal

variable {𝒴 : Finset (Finset (ι → ZMod N))} {R : Finset (ι → ZMod N)}

theorem regionSize_nonneg (T : Finset ((ι → ZMod N) ⊕ Sym2 (ι → ZMod N))) :
    0 ≤ regionSize N 𝒴 R T :=
  ENNReal.toReal_nonneg

/-- The size of the support of a polymer is its relative tree length. -/
theorem regionSize_starFinset_sdiff {X : Finset (ι → ZMod N)}
    (hX : X = (cubeWallGraph ι (ZMod N)).regionHull 𝒴 (X \ R)) :
    regionSize N 𝒴 R ((cubeWallGraph ι (ZMod N)).starFinset (X \ R)) =
      (torusTreeLengthRel N X R).toReal := by
  rw [regionSize, toLeft_starFinset, ← hX]

/-- A wall-connected set has finite relative size. -/
theorem torusTreeLengthRel_ne_top {X : Finset (ι → ZMod N)}
    (hX : ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected) :
    torusTreeLengthRel N X R ≠ ⊤ :=
  ne_top_of_le_ne_top (ne_top_of_le_ne_top (ENNReal.natCast_ne_top X.card)
    (le_self_add.trans (torusTreeLength_add_one_le_card hX))) (torusTreeLengthRel_le X R)

/-- **(G1) for the gas through fixed regions**: the star of the outside part of a set of finite
relative size has at most `(2d + 1) 3ᵈ (1 + d_rel)` cubes and walls. -/
theorem card_starFinset_sdiff_le {X : Finset (ι → ZMod N)}
    (hX : torusTreeLengthRel N X R ≠ ⊤) :
    ((cubeWallGraph ι (ZMod N)).starFinset (X \ R)).card ≤
      (2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι * (1 + (torusTreeLengthRel N X R).toReal) := by
  have hvol : ((X \ R).card : ℝ) ≤
      3 ^ Fintype.card ι * ((torusTreeLengthRel N X R).toReal + 1) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ENNReal.add_ne_top.2 ⟨hX, ENNReal.one_ne_top⟩))
      (card_sdiff_le_three_pow_mul_torusTreeLengthRel_add_one (N := N) X R)
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_add hX ENNReal.one_ne_top,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at h
  have h := card_starFinset_le_mul (G := cubeWallGraph ι (ZMod N))
    (fun v => degree_addCayley_range_single_le v) hvol
  push_cast at h
  exact h

/-- **(G1) on the supports**: `#star(X \ R) ≤ (2d + 1) 3ᵈ (1 + regionSize (star(X \ R)))` for a
polymer equal to the hull of its outside part, of finite relative size. -/
theorem card_starFinset_sdiff_le_regionSize {X : Finset (ι → ZMod N)}
    (hX : X = (cubeWallGraph ι (ZMod N)).regionHull 𝒴 (X \ R))
    (hfin : torusTreeLengthRel N X R ≠ ⊤) :
    (((cubeWallGraph ι (ZMod N)).starFinset (X \ R)).card : ℝ) ≤
      (2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι *
        (1 + regionSize N 𝒴 R ((cubeWallGraph ι (ZMod N)).starFinset (X \ R))) := by
  rw [regionSize_starFinset_sdiff hX]
  exact card_starFinset_sdiff_le hfin

variable {Λ : Finset (Finset (ι → ZMod N))}

/-- **(G2) for the gas through fixed regions** (CMP 122 (1.97)–(1.98)): for polymers equal to the
hull of their outside parts and of finite relative size, the supports through a cube or a wall
`b` satisfy `∑ e^{-κ₀ d_rel(X)} ≤ 2 K_d` for `κ₀ ≥ κ_d`. Through a cube this is the count of
`sum_exp_neg_mul_torusTreeLengthRel_le`; a wall lies in the stars of the polymers through either
of its cubes. -/
theorem sum_exp_neg_mul_regionSize_le
    (hhull : ∀ X ∈ Λ, X = (cubeWallGraph ι (ZMod N)).regionHull 𝒴 (X \ R))
    (hfin : ∀ X ∈ Λ, torusTreeLengthRel N X R ≠ ⊤) {κ₀ : ℝ}
    (hκ₀ : relativeCountRate (Fintype.card ι) ≤ κ₀)
    (b : (ι → ZMod N) ⊕ Sym2 (ι → ZMod N)) :
    ∑ X ∈ Λ with b ∈ (cubeWallGraph ι (ZMod N)).starFinset (X \ R),
        Real.exp (-κ₀ * regionSize N 𝒴 R ((cubeWallGraph ι (ZMod N)).starFinset (X \ R))) ≤
      2 * relativeCountConst (Fintype.card ι) := by
  set W := cubeWallGraph ι (ZMod N)
  have hinj := injOn_sdiff_of_eq_regionHull hhull
  set size : Finset (ι → ZMod N) → ℝ := fun S => (torusTreeLengthRel N (W.regionHull 𝒴 S) R).toReal
  have hsum : ∀ p : Finset (ι → ZMod N) → Prop, [DecidablePred p] →
      ∑ X ∈ Λ with p (X \ R), Real.exp (-κ₀ * regionSize N 𝒴 R (W.starFinset (X \ R))) =
        ∑ S ∈ Λ.image (· \ R) with p S, Real.exp (-κ₀ * size S) := by
    intro p _
    rw [Finset.filter_image, Finset.sum_image (hinj.mono fun X hX => (Finset.mem_filter.1 hX).1)]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [size, regionSize, toLeft_starFinset]
    rfl
  have h := sum_exp_neg_mul_starFinset_le_of_count (G := W) size (Λ := Λ.image (· \ R))
    (κ₀ := κ₀) (K₀ := relativeCountConst (Fintype.card ι)) (fun v => ?_) b
  · rw [hsum (b ∈ W.starFinset ·)]
    exact h
  rw [← hsum (v ∈ ·)]
  have hc := sum_exp_neg_mul_torusTreeLengthRel_le (𝒮 := Λ.filter (v ∈ · \ R))
    (hinj.mono fun X hX => (Finset.mem_filter.1 hX).1) (x := v)
    (fun X hX => (Finset.mem_filter.1 hX).2) (fun X hX => hfin X (Finset.mem_filter.1 hX).1)
    hκ₀
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun X hX => ?_)) hc
  rw [regionSize_starFinset_sdiff (hhull X (Finset.mem_filter.1 hX).1)]

/-- **(G3) for the gas through fixed regions** (CMP 116 (2.27) for the relative size): along a
connected cluster of polymers, incompatible through their outside parts,
`d_rel(⋃ Xᵢ) ≤ ∑ d_rel(Xᵢ) + √(d + 3) n` for `n + 1` polymers. -/
theorem regionSize_biUnion_le
    (hhull : ∀ X ∈ Λ, X = (cubeWallGraph ι (ZMod N)).regionHull 𝒴 (X \ R))
    (hfin : ∀ X ∈ Λ, torusTreeLengthRel N X R ≠ ⊤) (n : ℕ) (X : Fin (n + 1) → Finset (ι → ZMod N))
    (hXΛ : ∀ i, X i ∈ Λ)
    (hX : (((cubeWallGraph ι (ZMod N)).regionOverlapGraph R).clusterGraph X).Connected) :
    regionSize N 𝒴 R (Finset.univ.biUnion fun i =>
        (cubeWallGraph ι (ZMod N)).starFinset (X i \ R)) ≤
      ∑ i, regionSize N 𝒴 R ((cubeWallGraph ι (ZMod N)).starFinset (X i \ R)) +
        √(Fintype.card ι + 3) * n := by
  classical
  set W := cubeWallGraph ι (ZMod N)
  set D := Finset.univ.image X
  have hDU : D.biUnion id = Finset.univ.biUnion X := by
    ext v
    simp [D]
  have hsd : Finset.univ.biUnion X \ R = Finset.univ.biUnion fun i => X i \ R := by
    ext v
    simp
  have hU : (Finset.univ.biUnion fun i => W.starFinset (X i \ R)) =
      W.starFinset (D.biUnion id \ R) := by
    rw [hDU, hsd, starFinset_biUnion]
  have hhullU : W.regionHull 𝒴 (D.biUnion id \ R) = D.biUnion id := by
    rw [hDU, hsd, regionHull_biUnion]
    exact Finset.biUnion_congr rfl fun i _ => (hhull _ (hXΛ i)).symm
  rw [hU, regionSize, toLeft_starFinset, hhullU]
  simp_rw [regionSize_starFinset_sdiff (hhull _ (hXΛ _))]
  set H := SimpleGraph.fromRel fun Y Y' : Finset (ι → ZMod N) => ∃ y ∈ Y \ R, ∃ y' ∈ Y' \ R,
    y = y' ∨ W.Adj y y'
  have hD : (H.induce (D : Set (Finset (ι → ZMod N)))).Connected := by
    have hc := ((SimpleGraph.induceUnivIso _).connected_iff.2 hX).induce_image_of_forall_adj
      (H := H) (f := X) fun i j _ _ hij => by
        obtain ⟨-, hij | hij⟩ := (clusterGraph_adj _ _ _ _).1 hij
        · exact Or.inl hij
        by_cases he : X i = X j
        · exact Or.inl he
        obtain ⟨-, y, hy, y', hy', hyy'⟩ := overlapGraph_adj.1 (regionOverlapGraph_adj.1 hij)
        exact Or.inr ((fromRel_adj _ _ _).2 ⟨he, Or.inl ⟨y, hy, y', hy', hyy'⟩⟩)
    rwa [Set.image_univ, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] at hc
  have hcomp := torusTreeLengthRel_biUnion_add_le hD (a := ENNReal.ofReal √(Fintype.card ι + 3))
    le_rfl
  have hreal := ENNReal.toReal_add_le_sum_toReal_add (Real.sqrt_nonneg _)
    (ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun Y hY => ENNReal.add_ne_top.2
      ⟨by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hY; exact hfin _ (hXΛ i),
        ENNReal.ofReal_ne_top⟩) (le_self_add.trans hcomp))
    (fun Y hY => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hY; exact hfin _ (hXΛ i)) hcomp
  have himg : ∑ Y ∈ D, ((torusTreeLengthRel N Y R).toReal + √(Fintype.card ι + 3)) ≤
      ∑ i, ((torusTreeLengthRel N (X i) R).toReal + √(Fintype.card ι + 3)) :=
    Finset.sum_image_le_of_nonneg fun Y _ => add_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have hsum : ∑ i, ((torusTreeLengthRel N (X i) R).toReal + √(Fintype.card ι + 3)) =
      ∑ i, (torusTreeLengthRel N (X i) R).toReal + (n + 1) * √(Fintype.card ι + 3) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  linarith

section Expansion

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸]
  {ε κ κ' : ℝ} {w : Finset (ι → ZMod N) → 𝔸}

/-- **The cluster expansion of a polymer gas through fixed regions** (CMP 122 (1.90), (1.98)):
let the polymers `X ∈ Λ` be wall-connected sets of torus cubes, equal to the hull of their
nonempty parts outside `R`, with activities `‖w X‖ ≤ ε e^{-κ d_rel(X)}`. If
`κ ≥ κ′ + κ_d + (2d + 1) 3ᵈ` and `ε (2 K_d) e^{(2d + 1) 3ᵈ + κ′ √(d + 3)} ≤ 1`, the partition
function of the gas, incompatibility being the touching of the parts outside `R`, is
`exp ∑_T P(T)`, the local terms `P(T)` grouping the clusters by the union `T` of the stars of the
outside parts. -/
theorem indepPartitionFunction_regionOverlapGraph_eq_exp [CompleteSpace 𝔸]
    (hΛ : ∀ X ∈ Λ, ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected)
    (hhull : ∀ X ∈ Λ, X = (cubeWallGraph ι (ZMod N)).regionHull 𝒴 (X \ R))
    (hout : ∀ X ∈ Λ, (X \ R).Nonempty) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hκ : κ' + relativeCountRate (Fintype.card ι) +
      (2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι ≤ κ)
    (hA : ε * (2 * relativeCountConst (Fintype.card ι)) *
      Real.exp ((2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι + κ' * √(Fintype.card ι + 3)) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * (torusTreeLengthRel N X R).toReal)) :
    ((cubeWallGraph ι (ZMod N)).regionOverlapGraph R).indepPartitionFunction w Λ =
      NormedSpace.exp (∑ T ∈ (Λ.biUnion fun X =>
          (cubeWallGraph ι (ZMod N)).starFinset (X \ R)).powerset,
        ((cubeWallGraph ι (ZMod N)).regionOverlapGraph R).localClusterSum
          (fun X => (cubeWallGraph ι (ZMod N)).starFinset (X \ R)) w Λ T) := by
  have hfin := fun X hX => torusTreeLengthRel_ne_top (R := R) (hΛ X hX)
  have hne : ∀ X ∈ Λ, ((cubeWallGraph ι (ZMod N)).starFinset (X \ R)).Nonempty := fun X hX =>
    let ⟨v, hv⟩ := hout X hX; ⟨Sum.inl v, inl_mem_starFinset.2 hv⟩
  have hG1 := fun X hX => card_starFinset_sdiff_le_regionSize (hhull X hX) (hfin X hX)
  have hw' : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * regionSize N 𝒴 R
      ((cubeWallGraph ι (ZMod N)).starFinset (X \ R))) := fun X hX => by
    rw [regionSize_starFinset_sdiff (hhull X hX)]
    exact hw X hX
  rw [indepPartitionFunction_eq_normedSpaceExp_of_size hne
    (fun X _ Y _ h => not_disjoint_starFinset_of_regionOverlapGraph_adj h) hε hκ'
    (Real.sqrt_nonneg _) regionSize_nonneg hG1 (sum_exp_neg_mul_regionSize_le hhull hfin le_rfl)
    hκ hA hw', tsum_clusterTerm_eq_sum_localClusterSum_of_size hne
    (fun X _ Y _ h => not_disjoint_starFinset_of_regionOverlapGraph_adj h) hε hκ'
    (Real.sqrt_nonneg _) regionSize_nonneg hG1 (sum_exp_neg_mul_regionSize_le hhull hfin le_rfl)
    hκ hA hw']

/-- **The local terms of a polymer gas through fixed regions** (CMP 122 (1.99)): under the
hypotheses of `indepPartitionFunction_regionOverlapGraph_eq_exp`, every local term satisfies
`‖P(T)‖ ≤ ε (2 K_d) e^{(2d + 1) 3ᵈ} e^{-κ′ d_rel(X_T)}`, `X_T = regionHull 𝒴 T.toLeft` the
polymer whose outside part is the vertex part of `T`, and through every cube or wall `b`,
`∑_{T ∋ b} ‖P(T)‖ e^{κ′ d_rel(X_T)} ≤ ε (2 K_d) e^{(2d + 1) 3ᵈ}`. -/
theorem norm_localClusterSum_regionOverlapGraph_le
    (hΛ : ∀ X ∈ Λ, ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected)
    (hhull : ∀ X ∈ Λ, X = (cubeWallGraph ι (ZMod N)).regionHull 𝒴 (X \ R))
    (hout : ∀ X ∈ Λ, (X \ R).Nonempty) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hκ : κ' + relativeCountRate (Fintype.card ι) +
      (2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι ≤ κ)
    (hA : ε * (2 * relativeCountConst (Fintype.card ι)) *
      Real.exp ((2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι + κ' * √(Fintype.card ι + 3)) ≤ 1)
    (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * (torusTreeLengthRel N X R).toReal)) :
    (∀ T, ‖((cubeWallGraph ι (ZMod N)).regionOverlapGraph R).localClusterSum
        (fun X => (cubeWallGraph ι (ZMod N)).starFinset (X \ R)) w Λ T‖ ≤
      ε * (2 * relativeCountConst (Fintype.card ι)) *
        Real.exp ((2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι) *
          Real.exp (-(κ' * regionSize N 𝒴 R T))) ∧
    ∀ b, ∑ T ∈ (Λ.biUnion fun X =>
        (cubeWallGraph ι (ZMod N)).starFinset (X \ R)).powerset with b ∈ T,
      ‖((cubeWallGraph ι (ZMod N)).regionOverlapGraph R).localClusterSum
        (fun X => (cubeWallGraph ι (ZMod N)).starFinset (X \ R)) w Λ T‖ *
          Real.exp (κ' * regionSize N 𝒴 R T) ≤
      ε * (2 * relativeCountConst (Fintype.card ι)) *
        Real.exp ((2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι) := by
  have hfin := fun X hX => torusTreeLengthRel_ne_top (R := R) (hΛ X hX)
  have hne : ∀ X ∈ Λ, ((cubeWallGraph ι (ZMod N)).starFinset (X \ R)).Nonempty := fun X hX =>
    let ⟨v, hv⟩ := hout X hX; ⟨Sum.inl v, inl_mem_starFinset.2 hv⟩
  have hG1 := fun X hX => card_starFinset_sdiff_le_regionSize (hhull X hX) (hfin X hX)
  have hw' : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * regionSize N 𝒴 R
      ((cubeWallGraph ι (ZMod N)).starFinset (X \ R))) := fun X hX => by
    rw [regionSize_starFinset_sdiff (hhull X hX)]
    exact hw X hX
  have hG3 := fun n X hXΛ hX => regionSize_biUnion_le hhull hfin n X hXΛ hX
  refine ⟨fun T => ?_, fun b => ?_⟩
  · rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [localClusterSum_empty_eq_zero _ _ _ hne, norm_zero]
      have := relativeCountConst_nonneg (Fintype.card ι)
      positivity
    · exact norm_localClusterSum_le_of_size hne
        (fun X _ Y _ h => not_disjoint_starFinset_of_regionOverlapGraph_adj h) hε hκ'
        (Real.sqrt_nonneg _) regionSize_nonneg hG1
        (sum_exp_neg_mul_regionSize_le hhull hfin le_rfl) hG3 hκ hA hw' hT
  · have h := sum_norm_localClusterSum_mul_exp_le_of_size_of_forall_mem hne
      (fun X _ Y _ h => not_disjoint_starFinset_of_regionOverlapGraph_adj h) hε hκ'
      (Real.sqrt_nonneg _) regionSize_nonneg hG1
      (sum_exp_neg_mul_regionSize_le hhull hfin le_rfl) hG3 hκ hA hw' b
    refine h.trans (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_neg]
    field_simp

end Expansion

end EuclideanSpace
