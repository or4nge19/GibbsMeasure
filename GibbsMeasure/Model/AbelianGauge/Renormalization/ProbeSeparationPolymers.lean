/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedComponentBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellCopies
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerGeometry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationRecovery
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusDiameter

/-!
# The separation of the cell copies and the anchored polymer sum

QED3.tex 31a47c5, proof of prop:interacting-mixed-logarithm (l.18997–19007): "Such a polymer has
`d_M(X) ≥ d_sep/M - 2 ≥ 1`. Use eq:interacting-P-bound, sum the polymers anchored at one of at
most `p_β` cubes, and keep `e^{-2 d_M(X)}` from `κ - κ₀ ≥ 2`." The sets `P_c` are "the unit-block
centers whose blocks contain an endpoint of a supporting bond of `ĉ_c`" (l.17271–17273), the unit
blocks are `Δ_z = {c : |c - z|_∞ < 1/2}` (l.4294), and
`d_sep = min_{c ≠ c'} d(P_c, P_{c'})` (l.17279–17280) is a periodic sup distance (a separating
coordinate, l.17245–17250). At the carrier objects the unit block of a fine site `x` of the stop
torus is `torusCoarse (L^k) _ x` (side `L^k`), its polymer cube is `cubeIndex (L^m) (L K'_k)` of the
block, which is `cubeIndex (L^k L^m) (L K'_k) x` (`cubeIndex_torusCoarse`): a polymer meets the
block centers of `P_c` if and only if it meets their cubes, and `d(P_c, P_{c'})` is
`ZMod.setTorusSupDist` of the two sets of blocks.

* `Polymer.div_sub_two_le_size_of_not_disjoint`: a wall-connected polymer meeting the cubes of two
  sets of sites `A`, `B` has `d(A, B)/s - 2 ≤ d_M(X)`.
* `Polymer.sum_exp_neg_mul_size_filter_not_disjoint_le`: the anchored sum
  `∑ e^{-κ d_M(X)} ≤ e⁴ K₀ p_β e^{-ϑ₀ d}` over the polymers meeting both.
* `image_cubeIndex_mul_eq_image_image_torusCoarse`: the cubes of the sites are the cubes of their
  unit blocks.
* `card_probeCubes_referenceCellForm_le`: the anchors of one cell copy number at most
  `p_β = ((2r + 4)/a_* + 2M + 4)³`.
* `exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_separation`: the bound of
  the components of at least two cells, with the geometric factor derived from the separation.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge.Polymer

/-- **The free-net size of a wall-connected set of torus cubes is finite**: it is at most the
tree length, which is at most the number of cubes minus one (`torusTreeLength_add_one_le_card`). -/
theorem torusFreeTreeLength_ne_top_of_connected {N : ℕ} {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected) :
    torusFreeTreeLength N X ≠ ⊤ := by
  have h := torusTreeLength_add_one_le_card hX
  have htop : torusTreeLength N X ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top X.card) (le_self_add.trans h)
  exact ne_top_of_le_ne_top htop (torusFreeTreeLength_le_torusTreeLength X)

/-- **A polymer that meets the cubes of two sets of sites is at least as long as their distance**
(QED3.tex 31a47c5 l.18999–19000: "Such a polymer has `d_M(X) ≥ d_sep/M - 2`", with `d_M` of
l.7466–7468 and the periodic sup distance of l.17245–17250, l.17279–17280), a THEOREM. For the
cubes of side `s` of `(ℤ/n)³`, `s N = n`, and a wall-connected set `X` of cubes of `(ℤ/N)³` that
contains the cube of a point of `A` and the cube of a point of `B`: `d(A, B)/s - 2 ≤ d_M(X)`, with
`d(A, B) = ZMod.setTorusSupDist A B` the least periodic sup distance of a point of `A` and a point
of `B`. Proof: a coordinate realises the sup distance of the two points; the points differ by at
most `s` times their cubes' offset plus `s - 1`; the offset of two cubes of `X` is at most
`d_M(X) + 1` (`abs_valMinAbs_sub_le_of_torusFreeTreeLength_le`). -/
theorem div_sub_two_le_size_of_not_disjoint {s N n : ℕ} [NeZero s] [NeZero N] (hn : s * N = n)
    {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {A B : Finset (Fin 3 → ZMod n)} (hA : ¬Disjoint X (A.image (LatticeGauge.cubeIndex s N)))
    (hB : ¬Disjoint X (B.image (LatticeGauge.cubeIndex s N))) :
    (ZMod.setTorusSupDist A B : ℝ) / s - 2 ≤ size N X := by
  obtain ⟨q, hqX, hqA⟩ := Finset.not_disjoint_iff.1 hA
  obtain ⟨q', hq'X, hq'B⟩ := Finset.not_disjoint_iff.1 hB
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hqA
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hq'B
  obtain ⟨μ, hμ⟩ := ZMod.exists_eq_torusSupDist y y'
  have h1 := Extraction.natAbs_valMinAbs_sub_le_cubeIndex hn y y' μ
  have hfin : torusFreeTreeLength N X ≤ ENNReal.ofReal (size N X) := by
    rw [size, ENNReal.ofReal_toReal (torusFreeTreeLength_ne_top_of_connected hX)]
  have h2 := abs_valMinAbs_sub_le_of_torusFreeTreeLength_le (size_nonneg X) hfin hqX hq'X μ
  have h3 : (ZMod.setTorusSupDist A B : ℝ) ≤ ZMod.torusSupDist y y' := by
    exact_mod_cast ZMod.setTorusSupDist_le hy hy'
  rw [← hμ] at h3
  rw [Nat.cast_natAbs] at h1 h3
  rw [Nat.cast_natAbs] at h1
  push_cast at h1 h3
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have h4 := mul_le_mul_of_nonneg_left h2 hs.le
  rw [sub_le_iff_le_add, div_le_iff₀ hs]
  linarith

/-- **The anchored polymer sum** (QED3.tex 31a47c5 l.19001–19004: "sum the polymers anchored at
one of at most `p_β` cubes, and keep `e^{-2 d_M(X)}` from `κ - κ₀ ≥ 2`"), a THEOREM. GENERALISATION
(said first): any family `𝒮` of wall-connected polymers, any two sets of sites, `ϑ₀ s ≤ 2` in the
place of the print's `0 < ϑ₀ ≤ 1/M` (l.17788). For the cubes of side `s` of `(ℤ/n)³`, `s N = n`,
with `κ ≥ κ₀ + 2` (`κ₀ = 54 log 72`), `ϑ₀ s ≤ 2`, `0 ≤ d ≤ d(A, B)` and at most `p_β` cubes
meeting `A`: `∑_{X ∈ 𝒮 meets the cubes of A and of B} e^{-κ d_M(X)} ≤ e⁴ K₀ p_β e^{-ϑ₀ d}`
(`K₀ = count₀`, the polymer count of l.7473 in [RN1, eq:polymer-counting]). -/
theorem sum_exp_neg_mul_size_filter_not_disjoint_le {s N n : ℕ} [NeZero s] [NeZero N]
    (hn : s * N = n) (𝒮 : Finset (Finset (Fin 3 → ZMod N)))
    (h𝒮 : ∀ X ∈ 𝒮,
      ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    (A B : Finset (Fin 3 → ZMod n)) {κ ϑ₀ d pβ : ℝ} (hκ : decay₀ + 2 ≤ κ)
    (hϑs : ϑ₀ * s ≤ 2) (hd0 : 0 ≤ d) (hd : d ≤ ZMod.setTorusSupDist A B)
    (hpβ : ((A.image (LatticeGauge.cubeIndex s N)).card : ℝ) ≤ pβ) :
    ∑ X ∈ 𝒮 with ¬Disjoint X (A.image (LatticeGauge.cubeIndex s N)) ∧
        ¬Disjoint X (B.image (LatticeGauge.cubeIndex s N)),
      Real.exp (-(κ * size N X)) ≤ Real.exp 4 * count₀ * pβ * Real.exp (-(ϑ₀ * d)) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hκ' : decay₀ ≤ κ - 2 := by linarith
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  have hterm : ∀ X ∈ 𝒮.filter (fun X ↦ ¬Disjoint X (A.image (LatticeGauge.cubeIndex s N)) ∧
      ¬Disjoint X (B.image (LatticeGauge.cubeIndex s N))),
      Real.exp (-(κ * size N X)) ≤ Real.exp 4 * Real.exp (-(ϑ₀ * d)) *
        ∑ q ∈ A.image (LatticeGauge.cubeIndex s N),
          if q ∈ X then Real.exp (-(κ - 2) * size N X) else 0 := by
    intro X hX
    obtain ⟨hX𝒮, hA, hB⟩ := mem_filter.1 hX
    have h7 := div_sub_two_le_size_of_not_disjoint hn (h𝒮 X hX𝒮) hA hB
    obtain ⟨q, hqX, hqA⟩ := Finset.not_disjoint_iff.1 hA
    have h1 := single_le_sum
      (f := fun q ↦ if q ∈ X then Real.exp (-(κ - 2) * size N X) else 0)
      (fun q _ ↦ by positivity) hqA
    simp only [hqX, ↓reduceIte] at h1
    have hϑd : ϑ₀ * d ≤ 2 * ((ZMod.setTorusSupDist A B : ℝ) / s) := by
      have e1 : ϑ₀ * d = ϑ₀ * s * (d / s) := by field_simp
      rw [e1]
      calc ϑ₀ * s * (d / s) ≤ 2 * (d / s) :=
            mul_le_mul_of_nonneg_right hϑs (div_nonneg hd0 hs.le)
        _ ≤ 2 * ((ZMod.setTorusSupDist A B : ℝ) / s) := by
            gcongr
    have hexp : Real.exp (-(κ * size N X)) ≤
        Real.exp 4 * Real.exp (-(ϑ₀ * d)) * Real.exp (-(κ - 2) * size N X) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e2 : 4 + -(ϑ₀ * d) + -(κ - 2) * size N X =
          -(κ * size N X) + (4 + 2 * size N X - ϑ₀ * d) := by ring
      rw [e2]
      linarith
    exact hexp.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  calc ∑ X ∈ 𝒮 with ¬Disjoint X (A.image (LatticeGauge.cubeIndex s N)) ∧
          ¬Disjoint X (B.image (LatticeGauge.cubeIndex s N)), Real.exp (-(κ * size N X))
      ≤ ∑ X ∈ 𝒮 with ¬Disjoint X (A.image (LatticeGauge.cubeIndex s N)) ∧
          ¬Disjoint X (B.image (LatticeGauge.cubeIndex s N)),
          Real.exp 4 * Real.exp (-(ϑ₀ * d)) *
            ∑ q ∈ A.image (LatticeGauge.cubeIndex s N),
              if q ∈ X then Real.exp (-(κ - 2) * size N X) else 0 := sum_le_sum hterm
    _ = Real.exp 4 * Real.exp (-(ϑ₀ * d)) * ∑ q ∈ A.image (LatticeGauge.cubeIndex s N),
          ∑ X ∈ 𝒮 with ¬Disjoint X (A.image (LatticeGauge.cubeIndex s N)) ∧
              ¬Disjoint X (B.image (LatticeGauge.cubeIndex s N)),
            if q ∈ X then Real.exp (-(κ - 2) * size N X) else 0 := by
        rw [← mul_sum, sum_comm]
    _ ≤ Real.exp 4 * Real.exp (-(ϑ₀ * d)) *
          ∑ _q ∈ A.image (LatticeGauge.cubeIndex s N), count₀ := by
        gcongr with q hq
        rw [← sum_filter]
        exact sum_exp_neg_mul_size_le q _ (fun X hX ↦ ⟨(mem_filter.1 hX).2,
          h𝒮 X (mem_filter.1 (mem_filter.1 hX).1).1⟩) hκ'
    _ = Real.exp 4 * count₀ * ((A.image (LatticeGauge.cubeIndex s N)).card : ℝ) *
          Real.exp (-(ϑ₀ * d)) := by
        rw [sum_const, nsmul_eq_mul]
        ring
    _ ≤ Real.exp 4 * count₀ * pβ * Real.exp (-(ϑ₀ * d)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpβ
          (mul_nonneg (Real.exp_pos 4).le hc0)) (Real.exp_pos _).le

end AbelianGauge.Polymer

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section Separation

/-- **The cubes of the sites are the cubes of their unit blocks** (QED3.tex 31a47c5 l.17271–17273
with l.4294): for the blocks of side `ℓ` (`torusCoarse ℓ N'`) and the cubes of side `M` of the
block torus, the cubes of side `ℓ M` met by a set of sites are the cubes of its blocks. -/
theorem image_cubeIndex_mul_eq_image_image_torusCoarse {ℓ N' M K : ℕ} [NeZero ℓ] [NeZero N']
    (Q : Finset (Fin 3 → ZMod (ℓ * N'))) :
    Q.image (cubeIndex (ℓ * M) K) = (Q.image (torusCoarse ℓ N')).image (cubeIndex M K) := by
  rw [image_image]
  exact image_congr fun x _ ↦ (cubeIndex_torusCoarse x).symm

/-- **(T7a) A polymer that meets the cubes of two copies is at least `d_sep/M - 2` long**
(QED3.tex 31a47c5 l.18999–19000, with `P_c` the unit blocks of l.17271–17273 and `d_sep` of
l.17279–17280), a THEOREM. For sets `Q_c` of sites of the fine torus `(ℤ/ℓN')³`, their unit blocks
`P_c = torusCoarse ℓ N' (Q_c)` (side `ℓ`) and the cubes of side `M` of the block torus, `M K = N'`:
a polymer `X ∈ 𝒫` that meets the cubes of `Q_c` for every `c ∈ S` has, for `c, c' ∈ S` and
`d ≤ d(P_c, P_{c'})`, `d/M - 2 ≤ d_M(X)`. -/
theorem div_sub_two_le_size_of_forall_not_disjoint_image_cubeIndex {ℓ N' M K : ℕ} [NeZero ℓ]
    [NeZero N'] [NeZero M] [NeZero K] (hMK : M * K = N') {ι : Type*}
    (Q : ι → Finset (Fin 3 → ZMod (ℓ * N'))) {S : Finset ι} {c c' : ι} (hc : c ∈ S)
    (hc' : c' ∈ S) {d : ℝ}
    (hd : d ≤ ZMod.setTorusSupDist ((Q c).image (torusCoarse ℓ N'))
      ((Q c').image (torusCoarse ℓ N')))
    {X : Finset (Fin 3 → ZMod K)} (hX : X ∈ connectedPolymers K)
    (hXS : ∀ c ∈ S, ¬Disjoint X ((Q c).image (cubeIndex (ℓ * M) K))) :
    d / M - 2 ≤ size K X := by
  have hA := hXS c hc
  have hB := hXS c' hc'
  rw [image_cubeIndex_mul_eq_image_image_torusCoarse] at hA hB
  have h := div_sub_two_le_size_of_not_disjoint hMK (mem_connectedPolymers.1 hX) hA hB
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have := div_le_div_of_nonneg_right hd hM.le
  linarith

/-- **(T7a), the second inequality** (QED3.tex 31a47c5 l.18999–19000: "`≥ 1`", from
`d_sep ≥ 6M + 8`, l.18973), a THEOREM. GENERALISATION (said first): `3M ≤ d` in the place of
`6M + 8 ≤ d_sep`. As `div_sub_two_le_size_of_forall_not_disjoint_image_cubeIndex`, with
`3M ≤ d`: `1 ≤ d_M(X)`. -/
theorem one_le_size_of_forall_not_disjoint_image_cubeIndex {ℓ N' M K : ℕ} [NeZero ℓ]
    [NeZero N'] [NeZero M] [NeZero K] (hMK : M * K = N') {ι : Type*}
    (Q : ι → Finset (Fin 3 → ZMod (ℓ * N'))) {S : Finset ι} {c c' : ι} (hc : c ∈ S)
    (hc' : c' ∈ S) {d : ℝ}
    (hd : d ≤ ZMod.setTorusSupDist ((Q c).image (torusCoarse ℓ N'))
      ((Q c').image (torusCoarse ℓ N'))) (h3 : 3 * (M : ℝ) ≤ d)
    {X : Finset (Fin 3 → ZMod K)} (hX : X ∈ connectedPolymers K)
    (hXS : ∀ c ∈ S, ¬Disjoint X ((Q c).image (cubeIndex (ℓ * M) K))) :
    1 ≤ size K X := by
  have h := div_sub_two_le_size_of_forall_not_disjoint_image_cubeIndex hMK Q hc hc' hd hX hXS
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have : 3 ≤ d / M := by rw [le_div_iff₀ hM]; linarith
  linarith

/-- **(T7b) The anchored sum over the polymers that meet every copy** (QED3.tex 31a47c5
l.19001–19004), a THEOREM. GENERALISATION (said first): `ϑ₀ M ≤ 2` in the place of the print's
`0 < ϑ₀ ≤ 1/M` (l.17788); any sets `Q_c` of sites. With the blocks and cubes of
`div_sub_two_le_size_of_forall_not_disjoint_image_cubeIndex`, `c, c' ∈ S`, `κ ≥ κ₀ + 2`,
`ϑ₀ M ≤ 2`, `0 ≤ d ≤ d(P_c, P_{c'})` and at most `p_β` cubes meeting `Q_c`:
`∑_{X ∈ 𝒫 meets the cubes of every Q_c, c ∈ S} e^{-κ d_M(X)} ≤ e⁴ K₀ p_β e^{-ϑ₀ d}`. -/
theorem sum_exp_neg_mul_size_filter_forall_not_disjoint_le {ℓ N' M K : ℕ} [NeZero ℓ]
    [NeZero N'] [NeZero M] [NeZero K] (hMK : M * K = N') {ι : Type*}
    (Q : ι → Finset (Fin 3 → ZMod (ℓ * N'))) {S : Finset ι} {c c' : ι} (hc : c ∈ S)
    (hc' : c' ∈ S) {κ ϑ₀ d pβ : ℝ} (hκ : decay₀ + 2 ≤ κ) (hϑM : ϑ₀ * M ≤ 2)
    (hd0 : 0 ≤ d)
    (hd : d ≤ ZMod.setTorusSupDist ((Q c).image (torusCoarse ℓ N'))
      ((Q c').image (torusCoarse ℓ N')))
    (hpβ : (((Q c).image (cubeIndex (ℓ * M) K)).card : ℝ) ≤ pβ) :
    ∑ X ∈ connectedPolymers K with ∀ c ∈ S, ¬Disjoint X ((Q c).image (cubeIndex (ℓ * M) K)),
      Real.exp (-(κ * size K X)) ≤ Real.exp 4 * count₀ * pβ * Real.exp (-(ϑ₀ * d)) := by
  have hsub : (connectedPolymers K).filter
        (fun X ↦ ∀ c ∈ S, ¬Disjoint X ((Q c).image (cubeIndex (ℓ * M) K))) ⊆
      (connectedPolymers K).filter
        (fun X ↦ ¬Disjoint X (((Q c).image (torusCoarse ℓ N')).image (cubeIndex M K)) ∧
          ¬Disjoint X (((Q c').image (torusCoarse ℓ N')).image (cubeIndex M K))) := by
    refine monotone_filter_right _ fun X _ hX ↦ ?_
    rw [← image_cubeIndex_mul_eq_image_image_torusCoarse,
      ← image_cubeIndex_mul_eq_image_image_torusCoarse]
    exact ⟨hX c hc, hX c' hc'⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun X _ _ ↦ (Real.exp_pos _).le).trans ?_
  rw [image_cubeIndex_mul_eq_image_image_torusCoarse] at hpβ
  exact sum_exp_neg_mul_size_filter_not_disjoint_le hMK (connectedPolymers K)
    (fun X hX ↦ mem_connectedPolymers.1 hX) _ _ hκ hϑM hd0 hd hpβ

/-- Label RV133-h. THE ANCHOR COUNT, NOT eq:interacting-support-number. QED3.tex 31a47c5
l.19001–19003 ('the polymers anchored at one of at most p_β cubes'): the cubes of the stop polymers
that contain an endpoint of a link with ĉ_c ≠ 0 number at most p_β = ((2r + 4)/a_* + 2M + 4)³,
D_β^buf read as 2r + 4 (l.15869–15870, l.16140–16142; η ≤ 1), a_* = ηL^k. NOT STATED: |P_c^+| ≤ p_β
for the (M+1)-neighbourhood of the unit-block centres (l.17271–17274, l.17283–17293). The count of
cubes serves the sums over polymers meeting P_c (l.18258, l.18646–18647, l.19001–19004); it does not
give the count of unit sites that l.18227 and l.18633–18639 take from p_β.

**The anchors of one cell copy** (QED3.tex 31a47c5 eq:interacting-support-number
l.17283–17284, `|P_c^+| ≤ p_β = (D_β^buf/a_* + 2M + 4)³`, at the cubes of the stop polymers), a
THEOREM. WEAKER than the print, said first: the cubes of the stop polymers that contain an endpoint
(not the `(M+1)`-neighbourhood `P_c^+` of the block centers); `D_β^buf` read as `2r + 4` for a
probe supported in the ball of radius `r` (the forward box of side `⌊2R/η⌋ + 1`, `R = r + 3η/2`,
of `forall_val_sub_le_of_mul_periodizedSource_referenceCellForm`, and `η ≤ 1`). For the stop probe
`ĉ = e⁻¹ L^{-k/2} â_c` of the copy in the cell `c` (`â_c` the periodized source of
`referenceCellForm p η v β c`): the cubes `cubeIndex (L^k M) (L K'_k)` containing an endpoint of a
link with `ĉ ≠ 0` number at most `((2r + 4)/(η L^k) + 2M + 4)³`, `M = L^m`. -/
theorem card_probeCubes_referenceCellForm_le (L m T K k : ℕ) [NeZero L] {η r e : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (p : ℕ) (v : ProbeSpace)
    (c : Fin 3 → ℕ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ)
    (hĉ : ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) :
    ((((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter
        fun x ↦ ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
          (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k))).card : ℝ) ≤
      ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 := by
  have hbox := forall_val_sub_le_of_mul_periodizedSource_referenceCellForm
    (n := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) hη hβz p v c
    (e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹)
  have hB := fun (x : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
      (μ : Fin 3) (hx : ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0) ↦
    hbox x μ (by simpa only [hĉ] using hx)
  have hL0 : 0 < L := NeZero.pos L
  have hw := cast_div_pow_mul_le_of_mul_le (L := L) (M := L ^ m) (k := k) (D := 2 * r + 4)
    hL0 (pow_pos hL0 m) hη rfl ((cast_floor_add_one_mul_le hη hr).trans (by linarith))
  have haj : 0 < η * (L : ℝ) ^ k := mul_pos hη (pow_pos (Nat.cast_pos.2 hL0) k)
  have hn : L ^ k * L ^ m * (L * chamberFlowSide L m T K k) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) := by ring
  have h := (card_probeCubes_le hn ĉ _ hB (D := 2 * r + 4) (M := ((L ^ m : ℕ) : ℝ))
    (Λ := 1) (by linarith) (Nat.one_le_cast.2 (pow_pos hL0 m)) haj le_rfl (mul_one _) hw).2
  simpa only [one_pow, one_mul] using h

/-- **(T7a) at the flow** (QED3.tex 31a47c5 l.18999–19000 with l.17271–17273, l.17279–17280), a
THEOREM, in the premise form of `exists_fermionThreshold_norm_component_accumulatedDeterminant_le`.
GENERALISATION (said first): `3M ≤ dsep` in the place of `6M + 8 ≤ d_sep` (l.18973). For real link
fields `ĉ_c` on the stop torus, `c, c' ∈ S`, `dsep ≤ d(P_c, P_{c'})` (`P_c` the unit blocks
`torusCoarse (L^k) _` of the endpoints of the links where `ĉ_c ≠ 0`) and `3M ≤ dsep`, `M = L^m`:
every polymer of `𝒫_k` that meets the cubes `cubeIndex (L^k M) (L K'_k)` of those endpoints for
every `c ∈ S` has `d_M(X) ≥ 1`. -/
theorem one_le_size_of_forall_not_disjoint_probeCubes (L m T K k : ℕ) [NeZero L]
    (ĉ : (Fin 3 → ℕ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ)
    {S : Finset (Fin 3 → ℕ)} {c c' : Fin 3 → ℕ} (hc : c ∈ S) (hc' : c' ∈ S) {dsep : ℝ}
    (h3 : 3 * ((L ^ m : ℕ) : ℝ) ≤ dsep)
    (hsep : dsep ≤ ZMod.setTorusSupDist
      (((univ : Finset (Fin 3 →
          ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
        ∃ μ : Fin 3, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))))
      (((univ : Finset (Fin 3 →
          ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
        ∃ μ : Fin 3, ĉ c' ⟨x, μ⟩ ≠ 0 ∨ ĉ c' ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))))) :
    ∀ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
      (∀ c ∈ S, ¬Disjoint X
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k)))) →
        1 ≤ Polymer.size (L * chamberFlowSide L m T K k) X := by
  intro X hX hXS
  have hMK : L ^ m * (L * chamberFlowSide L m T K k) =
      L * (L ^ m * chamberFlowSide L m T K k) := by ring
  have e1 := image_cubeIndex_mul_eq_image_image_torusCoarse (ℓ := L ^ k)
    (N' := L * (L ^ m * chamberFlowSide L m T K k)) (M := L ^ m)
    (K := L * chamberFlowSide L m T K k)
    ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter
      fun x ↦ ∃ μ : Fin 3, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0)
  have e2 := image_cubeIndex_mul_eq_image_image_torusCoarse (ℓ := L ^ k)
    (N' := L * (L ^ m * chamberFlowSide L m T K k)) (M := L ^ m)
    (K := L * chamberFlowSide L m T K k)
    ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter
      fun x ↦ ∃ μ : Fin 3, ĉ c' ⟨x, μ⟩ ≠ 0 ∨ ĉ c' ⟨x - Pi.single μ 1, μ⟩ ≠ 0)
  have hA := hXS c hc
  have hB := hXS c' hc'
  rw [e1] at hA
  rw [e2] at hB
  have h := Polymer.div_sub_two_le_size_of_not_disjoint hMK (mem_connectedPolymers.1 hX) hA hB
  have hM : (0 : ℝ) < ((L ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) m
  have h5 := div_le_div_of_nonneg_right hsep hM.le
  have h6 : 3 ≤ dsep / ((L ^ m : ℕ) : ℝ) := by
    rw [le_div_iff₀ hM]
    linarith
  linarith

/-- **(T7b) at the flow** (QED3.tex 31a47c5 l.19001–19004 with eq:interacting-support-number
l.17283–17284), a THEOREM, in the premise form of
`exists_fermionThreshold_norm_component_accumulatedDeterminant_le`. WEAKER than the print, said
first: `p_β = ((2r + 4)/a_* + 2M + 4)³` (`D_β^buf` read as `2r + 4`, the counted cubes contain a
supporting bond endpoint). GENERALISATION: `ϑ₀ M ≤ 2` in the place of `0 < ϑ₀ ≤ 1/M` (l.17788), `3M
≤ dsep` in the place of `6M + 8 ≤ d_sep`. For the cell copies `ĉ_c = e⁻¹ L^{-k/2} â_c` at an
admitted placement (`η ≤ 1`, a probe supported in the ball of radius `r`), `c, c' ∈ S`, `3M ≤ dsep ≤
d(P_c, P_{c'})`, `κ ≥ κ₀ + 2`, `ϑ₀ M ≤ 2`: `∑_{X ∈ 𝒫_k meets every P_c} e^{-κ d_M(X)} ≤ e⁴ K₀ p_β
e^{-ϑ₀ dsep}`. -/
theorem sum_exp_neg_mul_size_filter_probeCubes_le (L m T K k : ℕ) [NeZero L] {η r e : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (p : ℕ) (v : ProbeSpace)
    (ĉ : (Fin 3 → ℕ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    {S : Finset (Fin 3 → ℕ)} {c c' : Fin 3 → ℕ} (hc : c ∈ S) (hc' : c' ∈ S) {κ ϑ₀ dsep : ℝ}
    (hκ : decay₀ + 2 ≤ κ) (hϑM : ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2) (h3 : 3 * ((L ^ m : ℕ) : ℝ) ≤ dsep)
    (hsep : dsep ≤ ZMod.setTorusSupDist
      (((univ : Finset (Fin 3 →
          ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
        ∃ μ : Fin 3, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))))
      (((univ : Finset (Fin 3 →
          ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
        ∃ μ : Fin 3, ĉ c' ⟨x, μ⟩ ≠ 0 ∨ ĉ c' ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))))) :
    ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k) with
        ∀ c ∈ S, ¬Disjoint X
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k))),
        Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K k) X)) ≤
      Real.exp 4 * count₀ * ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
        Real.exp (-(ϑ₀ * dsep)) := by
  have hMK : L ^ m * (L * chamberFlowSide L m T K k) =
      L * (L ^ m * chamberFlowSide L m T K k) := by ring
  have hM0 : (0 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcard := card_probeCubes_referenceCellForm_le L m T K k hη hη1 hr hβz p v c (ĉ c) (hĉ c)
  exact sum_exp_neg_mul_size_filter_forall_not_disjoint_le
    (ℓ := L ^ k) (N' := L * (L ^ m * chamberFlowSide L m T K k)) (M := L ^ m)
    (K := L * chamberFlowSide L m T K k) hMK
    (fun (c : Fin 3 → ℕ) ↦ (univ : Finset (Fin 3 →
          ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
        ∃ μ : Fin 3, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0)
    hc hc' hκ hϑM (by linarith) hsep hcard

/-- Label RV133-i. THE DETERMINANT PART OF THE COMPONENTS OF TWO OR MORE CELLS, THE SEPARATION A
HYPOTHESIS. QED3.tex 31a47c5 l.18997–19007 (proof of prop:interacting-mixed-logarithm), every
sentence: for S ⊆ F, |S| ≥ 2 and G(C) = Σ_{X∈𝒫_k} 𝔓_k(X, Σ_{c∈C} t_c ĉ_c), (i) ‖G_S‖ ≤
2^{|S|}·2C_dM³·Σ_{X meets every P_c, c∈S} e^{−κ d_M(X)}; (ii) for κ ≥ κ₀ + 2 and ϑ₀M ≤ 2, ‖G_S‖ ≤
2^{|S|}·2e⁴C_dM³K_pol p_β e^{−ϑ₀ dsep}. P_c: the unit blocks (side L^k, cornered) containing an
endpoint of a link with ĉ_c ≠ 0 (l.17271–17273, l.4293–4294) and their polymer cubes; d(P_c, P_{c′})
the periodic sup distance (l.17245–17250, l.17277–17281); p_β as label RV133-h. HYPOTHESIS, not
derived: dsep is a number with 3M ≤ dsep ≤ d(P_c, P_{c′}) for distinct c, c′ in S; that an admitted
placement gives d_sep ≥ Mr_*/(8L) − 1 (l.17279–17281, used at l.19022–19024) is not stated. The
print's d_sep ≥ 6M + 8 (l.18973) and ϑ₀ ≤ 1/M (l.17788) give the hypotheses here when no copy in S
vanishes; at a vanishing copy the set distance is 0 (the print: d_sep = ∞, l.17293–17294) and the
statement is void there, a case the print treats apart (l.19025–19027). NOT WITNESSED: no compiled
statement applies it at a datum. The marks: ‖t_c‖ ≤ τ, τ√h C_β < e_*^{3ε}, which contains |t|_∞ ≤
t_x/2 of l.18976. Otherwise as label RV133-f (sup balls, real characters, cornered cubes, the
constants not identified, e_* ≤ 1, ε ≤ 1, η ≤ 1, one bound B). BINDER ORDER: as label RV133-f up to
the marks; then ∀ S ⊆ F with |S| ≥ 2; ∀ dsep with the separation; ∀ G; in (ii) ∀ ϑ₀. a and ē₀ do not
depend on the cells, the marks, the placement, the torus, the levels, S or dsep.

**The components of at least two cells of the accumulated determinant at the marked field,
with the geometric factor derived** (QED3.tex 31a47c5 l.18997–19007; the proof of
prop:interacting-mixed-logarithm, whose determinant part is the bound
`2^{|S|} 2 e⁴ C_d M³ K_pol p_β e^{-ϑ₀ d_sep}`), a THEOREM: no premise is another statement's
conclusion. Alongside `exists_fermionThreshold_norm_component_accumulatedDeterminant_le`, whose
premises (T7a) and (T7b) are discharged here from the separation of the copies. WEAKER than the
print, said first: as `exists_fermionThreshold_norm_accumulatedDeterminant_markedField_le` (sup
balls, real characters, the existential `a` and `ē₀`, `‖t_c‖ ≤ τ` on
`F` with `τ √h C_β < e_*^{3ε}`, `e_* ≤ 1`, `ε ≤ 1`, one bound `B`, `η ≤ 1`); `d_sep` is any lower
bound `dsep` of the distances `d(P_c, P_{c'})` of the unit blocks of distinct copies in `S`
(the print: the minimum over all distinct cells, l.17279–17280); `p_β` is
`((2r + 4)/a_* + 2M + 4)³` (`D_β^buf` read as `2r + 4`, the cubes containing an endpoint).
GENERALISATION: `3M ≤ dsep` in the place of `6M + 8 ≤ d_sep` (l.18973) and `ϑ₀ M ≤ 2` in the
place of `0 < ϑ₀ ≤ 1/M` (l.17788); `κ ≥ κ₀ + 2` is the print's `κ - κ₀ ≥ 2` (l.19003). For
`S ⊆ F` with `|S| ≥ 2` and `G(C) = ∑_{X ∈ 𝒫_k} 𝔓_k(X, ∑_{c ∈ C} t_c ĉ_c)`: (i)
`‖G_S‖ ≤ 2^{|S|} 2 C_d M³ ∑_{X meets every P_c} e^{-κ d_M(X)}`; (ii)
`‖G_S‖ ≤ 2^{|S|} 2 e⁴ C_d M³ K₀ p_β e^{-ϑ₀ dsep}` (l.19005–19007, `K_pol = count₀`). SENTENCE TABLE
(l.18997–19007): l.18997–18998 "zero unless `X` meets every `P_c`" =
`sum_powerset_zsmul_sum_accumulatedDeterminant_flow_eq_sum_meets`; l.18999–19000 "`d_M(X) ≥
d_sep/M - 2 ≥ 1`" = `div_sub_two_le_size_of_forall_not_disjoint_image_cubeIndex` and
`one_le_size_of_forall_not_disjoint_probeCubes`; l.19001 "Use eq:interacting-P-bound" =
`exists_fermionThreshold_norm_accumulatedDeterminant_markedField_le` at every `C ⊆ S`; the factor
`2^{|S|}` = `Finset.norm_sum_powerset_neg_one_pow_card_sdiff_zsmul_le`; l.19001–19004 the anchors,
`p_β`, `e^{-2 d_M}`, `κ - κ₀ ≥ 2` = `sum_exp_neg_mul_size_filter_probeCubes_le` (with
`card_probeCubes_referenceCellForm_le`); l.19005–19007 the total = conclusion (ii). BINDER ORDER:
as `exists_fermionThreshold_norm_component_accumulatedDeterminant_le` up to `∀ S ⊆ F`; then
`|S| ≥ 2`; `∀ dsep` with `3M ≤ dsep` and the separation; `∀ G` with its equation; in (ii) `∀ ϑ₀`
with `κ ≥ κ₀ + 2`, `ϑ₀ M ≤ 2`: `a` and `ē₀` are uniform in the cells, the marks, the
placement, the torus, the levels, `S` and `dsep`. -/
theorem exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_separation {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ τ h e es : ℝ, 0 ≤ τ → 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ t : (Fin 3 → ℕ) → ℂ, (∀ c ∈ F, ‖t c‖ ≤ τ) →
      ∀ S : Finset (Fin 3 → ℕ), S ⊆ F → 1 < #S →
      ∀ dsep : ℝ, 3 * ((L ^ m : ℕ) : ℝ) ≤ dsep →
      (∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → dsep ≤ ZMod.setTorusSupDist
        (((univ : Finset (Fin 3 →
            ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
          ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))))
        (((univ : Finset (Fin 3 →
            ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
          ∃ μ, ĉ c' ⟨x, μ⟩ ≠ 0 ∨ ĉ c' ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))))) →
      ∀ G : Finset (Fin 3 → ℕ) → ℂ,
      (∀ C, G C = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
          accumulatedDeterminant
              (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
              (A := fun j ↦ LatticeLink
                (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
              (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
              (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
                else ∅)
              (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                  ((fun l : LatticeLink
                      (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                    c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                      (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
              (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
                (ej j) (αχ j))
          k X (fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ))) →
      ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C‖ ≤
        2 ^ #S * (2 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3) *
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k) with
            ∀ c ∈ S, ¬Disjoint X 
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k))),
            Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K k) X))) ∧
      ∀ ϑ₀ : ℝ, decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
        ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C‖ ≤
          2 ^ #S * 2 * Real.exp 4 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
            ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
            Real.exp (-(ϑ₀ * dsep)) := by
  obtain ⟨a, ha, H⟩ := exists_fermionThreshold_norm_component_accumulatedDeterminant_le hρ hρ1 L
    hL hL5 hε hε1 hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah
    hpoly hej ĉ hĉ t ht S hSF hS2 dsep h3 hsep G hG ↦ ?_⟩
  obtain ⟨c, hc, c', hc', hcc'⟩ := Finset.one_lt_card.1 hS2
  have hT7a := one_le_size_of_forall_not_disjoint_probeCubes L m T K k ĉ hc hc' h3
    (hsep c hc c' hc' hcc')
  have key := H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah
    hpoly hej ĉ hĉ t ht S hSF hT7a G hG
  refine ⟨key.1, fun ϑ₀ hκ2 hϑM ↦ key.2 _ ϑ₀ dsep ?_⟩
  exact sum_exp_neg_mul_size_filter_probeCubes_le L m T K k hη hη1 hr hβz p v ĉ hĉ hc hc' hκ2
    hϑM h3 (hsep c hc c' hc' hcc')

end Separation

end AbelianGauge
