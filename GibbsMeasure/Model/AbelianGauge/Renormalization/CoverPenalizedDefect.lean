/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPerturbationDefect
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPenalizedOperatorWitness
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.WalkImage

/-!
# Theorem F at the operators of the chain: the defects and the walk products

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054). At the chain's operators
(`penalizedOperatorC` at the signed pullback data of the cover, `chartPenalizedOperatorC` as the
local operators) and under the deeper window `3 s_c + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J_c`, this file proves
the single factor of the DEFECTS and, with the single factor of the pieces, the walk level,
without premise.

* `AffineSignedPerm.interior_of_torusSupDist_chartSite_le`: a site of the chamber within `r` of a
  deep site lies in the interior of the chamber under the window `3 s_c + 4 r + 3 ≤ 4 a J`.
* `OddCover.penalizedOperatorC_signedPullback_chartIndex_eq_of_interior`: `hF` at every interior
  row of the chamber (the rows of the cutoff of `penalizedOperatorC_signedPullback_chartIndex_eq`
  are interior rows).
* `OddCover.penalizedOperatorC_signedPullback_chartIndex_eq_of_cutoff`: `hF` at every pair of the
  window with one end under the cutoff: a row within `L ℓ₁` of a deep column is interior, and at
  a row farther away both entries vanish (sup range `L ℓ₁`).
* `OddCover.isWeightedImage_sum_perturbedParametrixDefect_penalizedOperatorC`: the single factor
  of the defects at the chain's operators.
* `OddCover.isWeightedImage_sum_walkProd_penalizedOperatorC`: the walk level at the chain's
  operators: for every walk of corners of the smaller torus, the sum over its lifts of the walk
  products of the cover is the `fermionSign`-weighted image of its walk product.
* `OddCover.isWeightedImage_sum_perturbedParametrixDefect_penalizedOperatorC_torusCoarse`: the
  hypotheses are inhabited at a cover of degree three with the deeper window (`L = 3`, `ℓ₁ = 2`,
  `J_c = 2`, `s_c = 6`, `K = 6`, `N = 36`).

Not compiled here (owed for theorem F): the polymer kernels (a `tsum` over walks grouped by the
projection of their supports) and their summability at the chain.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm

namespace AffineSignedPerm

/-- **A site within `r` of a deep site is interior**: for sites `y`, `z` of the chamber of a
corner with `z` deep (`4 |d(z)| < 3 s_c`) and the images within sup distance `r`, the window
`3 s_c + 4 r + 3 ≤ 4 a J` gives `|d(y)| + 1 ≤ a J`, so `y` lies in the interior of the chamber. -/
theorem interior_of_torusSupDist_chartSite_le {n N K a J sc r : ℕ} [NeZero N] [NeZero a]
    {k : Fin (n + 1) → ZMod K} (hE : 2 * (a * (J + 1)) ≤ N)
    (hwin : 3 * sc + 4 * r + 3 ≤ 4 * (a * J)) {y z : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : y ∈ chartWindow N a J) (hz : z ∈ chartWindow N a J)
    (hzd : ∀ ν, 4 * |chartOffset a J sc k z ν| < 3 * sc)
    (hd : ZMod.torusSupDist (chartSite (ZMod.torusCast N) a J sc k y)
      (chartSite (ZMod.torusCast N) a J sc k z) ≤ r) (ν : Fin (n + 1)) :
    1 ≤ (y ν).val ∧ (y ν).val + 1 < chartWidth a J := by
  refine interior_of_abs_chartOffset_add_le (s := sc) (k := k) (fun μ ↦ ?_) ν
  have h1 := circleDist_sub_le (chartSite (ZMod.torusCast N) a J sc k y μ)
    (chartSite (ZMod.torusCast N) a J sc k z μ) (cubeCorner sc N (k μ) + ((sc / 2 : ℕ) : ZMod N))
  rw [circleDist_chartSite_sub_cubeCorner_add hE hy μ,
    circleDist_chartSite_sub_cubeCorner_add hE hz μ] at h1
  have h2 : circleDist (chartSite (ZMod.torusCast N) a J sc k y μ -
      chartSite (ZMod.torusCast N) a J sc k z μ) ≤ r :=
    (ZMod.natAbs_valMinAbs_le_torusSupDist _ _ μ).trans hd
  have h3 : ((chartOffset a J sc k y μ).natAbs : ℤ) ≤ r + (chartOffset a J sc k z μ).natAbs := by
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
  rw [Int.natCast_natAbs, Int.natCast_natAbs] at h3
  have h4 := Int.add_one_le_of_lt (hzd μ)
  have h5 : ((3 * sc + 4 * r + 3 : ℕ) : ℤ) ≤ ((4 * (a * J) : ℕ) : ℤ) := by exact_mod_cast hwin
  push_cast at h5 ⊢
  linarith

end AffineSignedPerm

namespace AbelianGauge.OddCover

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁] {Jc sc : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ) {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq Bc] [Finite Bc] [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₂]
  [Finite Bc₂] {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}

/-- **`hF` of theorem F at every interior row** (ROUTE NOTE: theorem F is not in the print): at
the data of `penalizedOperatorC_signedPullback_chartIndex_eq`, for a lift `k` of a corner `k₁`, a
row `x` over the interior of the chamber and a column `y` over the chamber, the entry of the
penalized operator of the cover at the images under the chart of `k` is `σ̄(x) F₁(x, y) σ(y)`.
The rows of the cutoff are interior rows under `3 s_c + 3 ≤ 4 L ℓ₁ J_c`; no window hypothesis is
needed here. -/
theorem penalizedOperatorC_signedPullback_chartIndex_eq_of_interior (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁) (hs₂ : Surjective β₂)
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂))
    (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x))) (hN : sc * K = N)
    (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k₁ : Fin (n + 1) → ZMod K) (k : Fin (n + 1) → ZMod (J * K)) (hk : siteProj J K k = k₁)
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N (L * ℓ₁) Jc)
    (hint : ∀ ν, 1 ≤ (x.1.1 ν).val ∧ (x.1.1 ν).val + 1 < chartWidth (L * ℓ₁) Jc)
    (hy : y.1.1 ∈ chartWindow N (L * ℓ₁) Jc) :
    penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf
        (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) x)
        (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) y) =
      star (fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k x.1.1) :
          ℂ) *
        penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) y) *
        fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k y.1.1) := by
  subst hk
  have hJN : 2 * (L * ℓ₁ * (Jc + 1)) ≤ J * N :=
    hE.trans (Nat.le_mul_of_pos_left N (NeZero.pos J))
  have hyJ : y.1.1 ∈ chartWindow (J * N) (L * ℓ₁) Jc :=
    (mem_chartWindow_iff_of_le (n := n) (J := Jc) hE hJN y.1.1).1 hy
  rw [penalizedOperatorC_chartIndex_eq_chartPenalizedOperatorC γ w ρ hπ₂ M hJN Γ ψL₂ _ _ cf k
      hint hyJ,
    chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂
      hψL hN hE z₁ ψ₁ cf k,
    penalizedOperatorC_chartIndex_eq_chartPenalizedOperatorC γ w ρ hπ₁ M hE Γ ψL₁ z₁ ψ₁ cf
      (siteProj J K k) hint hy]
  simp only [gaugeDiag, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply,
    Function.comp_apply, chartFold_of_mem hy, chartFold_of_mem hx]

/-- **`hF` of theorem F at the pairs that touch the cutoff** (ROUTE NOTE: theorem F is not in
the print): at the data of `penalizedOperatorC_signedPullback_chartIndex_eq` and the deeper
window `3 s_c + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J_c`, for a lift `k` of a corner `k₁` and two spinors `x`,
`z` over the chamber with `x` or `z` under the cutoff of `k₁`, the entry of the penalized operator
of the cover at their images under the chart of `k` is `σ̄(x) F₁(x, z) σ(z)`. A row under the
cutoff is interior; a row within `L ℓ₁` of a column under the cutoff is interior
(`interior_of_torusSupDist_chartSite_le`); at the other rows both entries vanish, both operators
having sup range `L ℓ₁` (`torusSupDist_le_of_penalizedOperatorC_ne_zero`). -/
theorem penalizedOperatorC_signedPullback_chartIndex_eq_of_cutoff (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁) (hs₂ : Surjective β₂)
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂))
    (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x))) (hN : sc * K = N)
    (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N) (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k₁ : Fin (n + 1) → ZMod K) (k : Fin (n + 1) → ZMod (J * K)) (hk : siteProj J K k = k₁)
    {x z : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N (L * ℓ₁) Jc) (hz : z.1.1 ∈ chartWindow N (L * ℓ₁) Jc)
    (hc : cosCubePartition sc k₁ (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁ x.1.1) ≠ 0 ∨
      cosCubePartition sc k₁ (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁ z.1.1) ≠ 0) :
    penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf
        (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) x)
        (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) z) =
      star (fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k x.1.1) :
          ℂ) *
        penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) z) *
        fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k z.1.1) := by
  have hsc : 0 < sc := Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hN, h, zero_mul])
  by_cases hint : ∀ ν, 1 ≤ (x.1.1 ν).val ∧ (x.1.1 ν).val + 1 < chartWidth (L * ℓ₁) Jc
  · exact penalizedOperatorC_signedPullback_chartIndex_eq_of_interior γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂
      hπ₁ hπ₂ hψL hN hE z₁ ψ₁ cf k₁ k hk hx hint hz
  · subst hk
    have hcz : cosCubePartition sc (siteProj J K k)
        (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k) z.1.1) ≠ 0 :=
      hc.resolve_left fun hcx ↦ hint fun ν ↦ interior_of_deep (R := L * ℓ₁)
        (k := siteProj J K k) hwin (deep_of_cosCubePartition_ne_zero hsc hE hx hcx) ν
    have hzd := deep_of_cosCubePartition_ne_zero hsc hE hz hcz
    have hJN : 2 * (L * ℓ₁ * (Jc + 1)) ≤ J * N :=
      hE.trans (Nat.le_mul_of_pos_left N (NeZero.pos J))
    have hoff : chartOffset (L * ℓ₁) Jc sc (siteProj J K k) = chartOffset (L * ℓ₁) Jc sc k :=
      chartOffset_eq_of_mod_eq fun ν ↦ chartResidue_siteProj hN hπ₁.1 k ν
    have hzd₂ : ∀ ν, 4 * |chartOffset (L * ℓ₁) Jc sc k z.1.1 ν| < 3 * sc := fun ν ↦ by
      rw [← hoff]
      exact hzd ν
    have h₁ : penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k)) x)
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k)) z) = 0 := by
      by_contra h
      exact hint fun ν ↦ interior_of_torusSupDist_chartSite_le hE hwin hx hz hzd
        (torusSupDist_le_of_penalizedOperatorC_ne_zero L ℓ₁ γ w ρ M Γ hπ₁ ψL₁ z₁ ψ₁ cf h) ν
    have h₂ : penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf
        (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) x)
        (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) z) = 0 := by
      by_contra h
      exact hint fun ν ↦ interior_of_torusSupDist_chartSite_le hJN hwin
        ((mem_chartWindow_iff_of_le (n := n) (J := Jc) hE hJN _).1 hx)
        ((mem_chartWindow_iff_of_le (n := n) (J := Jc) hE hJN _).1 hz) hzd₂
        (torusSupDist_le_of_penalizedOperatorC_ne_zero L ℓ₁ γ w ρ M Γ hπ₂ ψL₂ _ _ cf h) ν
    rw [h₁, h₂, mul_zero, zero_mul]

/-- **Theorem F, single factor of the DEFECTS, at the chain's operators** (ROUTE NOTE: theorem F
is not in the print; ALTERNATIVE PROOF of the fermion half of prop:rgcov-projected-system,
narrower than the print). NOT COMPILED: the polymer kernels and their summability. For
`sc K = N`, `2 L ℓ₁ (J_c + 1) ≤ N`, the deeper window `3 s_c + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J_c`,
surjective aligned unit blocks of side `ℓ₁` and coarse blocks of side `L ℓ₁` of each torus and
coarse phases with `ψL₂ ∘ β₂ = ψL₁ ∘ β₁ ∘ p`, at the signed pullback link field `(z₁ ∘ p) · dσ`
and the signed phases `(ψ₁ ∘ p) σ` of the cover: the sum over the lifts of a corner `k₁` of the
defects `⁅h_k, F⁆ S_k h_k` of the penalized operator of the cover with its local operators is the
`fermionSign`-weighted image of the defect of the penalized operator of the smaller torus at
`k₁`. The premises of `isWeightedImage_sum_perturbedParametrixDefect` are
`chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks` (`hR`),
`penalizedOperatorC_signedPullback_chartIndex_eq_of_cutoff` (`hF`) and the sup range `L ℓ₁` of
both operators (`torusSupDist_le_of_penalizedOperatorC_ne_zero`). -/
theorem isWeightedImage_sum_perturbedParametrixDefect_penalizedOperatorC
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k₁ : Fin (n + 1) → ZMod K) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ k ∈ univ.filter (fun k ↦ siteProj J K k = k₁),
        perturbedParametrixDefect L ℓ₁ Jc sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
            ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
            ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) k)
      (perturbedParametrixDefect L ℓ₁ Jc sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) k₁) :=
  isWeightedImage_sum_perturbedParametrixDefect hN hπ₁.1 hE hwin
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_ne_zero L ℓ₁ γ w ρ M Γ hπ₁ ψL₁ z₁ ψ₁ cf h)
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_ne_zero L ℓ₁ γ w ρ M Γ hπ₂ ψL₂ _ _ cf h)
    k₁
    (fun k hk ↦ by
      subst hk
      exact chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂
        hπ₁ hπ₂ hψL hN hE z₁ ψ₁ cf k)
    fun k hk _ _ hx hz hc ↦ penalizedOperatorC_signedPullback_chartIndex_eq_of_cutoff γ w ρ M Γ
      hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf k₁ k hk hx hz hc

/-- **Theorem F at the walk level, at the chain's operators** (ROUTE NOTE: theorem F is not in the
print; ALTERNATIVE PROOF of the fermion half of prop:rgcov-projected-system, narrower than the
print). NOT COMPILED: the polymer kernels (the walks grouped by the projection of their supports)
and their summability. At the data of
`isWeightedImage_sum_perturbedParametrixDefect_penalizedOperatorC` (the deeper window included),
for every walk `ω` of corners of the smaller torus, the sum over the lifts `ω'` of `ω`
(`p ∘ ω' = ω`) of the walk products `P_{ω'₀} T_{ω'₁} ⋯ T_{ω'ₘ}` of the pieces and defects of the
chain's operators of the cover is the `fermionSign`-weighted image of the walk product of the
smaller torus (`IsWeightedImage.sum_walkProd` with the single factors of the pieces,
`isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC`, and of the defects). -/
theorem isWeightedImage_sum_walkProd_penalizedOperatorC
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (m : ℕ) (ω : Fin (m + 1) → Fin (n + 1) → ZMod K) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ ω' ∈ univ.filter (fun ω' : Fin (m + 1) → Fin (n + 1) → ZMod (J * K) ↦
          siteProj J K ∘ ω' = ω),
        walkProd
          (perturbedParametrixPiece L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf))
          (perturbedParametrixDefect L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)) ω')
      (walkProd
        (perturbedParametrixPiece L ℓ₁ Jc sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf))
        (perturbedParametrixDefect L ℓ₁ Jc sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)) ω) :=
  IsWeightedImage.sum_walkProd (siteProj J K)
    (fun k₁ ↦ isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC γ w ρ M Γ hβ₁ hβ₂
      hs₁ hs₂ hπ₁ hπ₂ hψL hN hE (by omega) z₁ ψ₁ cf k₁)
    (fun k₁ ↦ isWeightedImage_sum_perturbedParametrixDefect_penalizedOperatorC γ w ρ M Γ hβ₁ hβ₂
      hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf k₁) m ω

/-- **Witness of the defect level at a cover of degree three with the deeper window**
(ROUTE NOTE: theorem F is not in the print): at `L = 3`, `ℓ₁ = 2`, `J_c = 2`, `s_c = 6`, `K = 6`,
`N = 36` (`2 L ℓ₁ (J_c + 1) = 36 ≤ N`, `3 s_c + 4 L ℓ₁ + 3 = 45 ≤ 48 = 4 L ℓ₁ J_c`,
`6 · 6 = 36`), unit blocks of side `2` and coarse blocks of side `6` (`torusCoarse`) of
`(ℤ/36)^{n+1}` and of its three-sheeted cover `(ℤ/108)^{n+1}`, coarse phases of the cover read
through `ℤ/18 ← ℤ/54`, every hypothesis of
`isWeightedImage_sum_perturbedParametrixDefect_penalizedOperatorC` holds, for every link field,
fine and coarse phases and penalty coefficients of `(ℤ/36)^{n+1}` (the walk level
`isWeightedImage_sum_walkProd_penalizedOperatorC` has the same hypotheses). The window of
`isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC_torusCoarse` (`J_c = 1`) is not
deep enough for the defects: `3 · 6 + 4 · 6 + 3 = 45 > 24`. -/
theorem isWeightedImage_sum_perturbedParametrixDefect_penalizedOperatorC_torusCoarse
    {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod 36) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod 36) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (ψL₁ : (Fin (n + 1) → ZMod 18) → ℂˣ) (cf : Bool × Bool → ℂ) (k₁ : Fin (n + 1) → ZMod 6) :
    IsWeightedImage (chamberProj 3 36) (fun a ↦ fermionSign 3 36 a.1.1)
      (∑ k ∈ univ.filter (fun k : Fin (n + 1) → ZMod (3 * 6) ↦ siteProj 3 6 k = k₁),
        perturbedParametrixDefect 3 2 2 6
          (chartPenalizedOperatorC γ w ρ 3 2
            (EuclideanSpace.torusCoarse 2 54 :
              (Fin (n + 1) → ZMod (3 * 36)) → Fin (n + 1) → ZMod 54) M 2 6 Γ
            (EuclideanSpace.torusCoarse 3 18 : (Fin (n + 1) → ZMod 54) → Fin (n + 1) → ZMod 18)
            (fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 18))
            ((fun c ↦ z₁ (linkEquiv (siteProj 3 36 (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (3 * 36))
                (fermionSignCircle (J := 3) (N := 36)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj 3 36 v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := 3) (N := 36) v.1)) cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (3 * 36))
            (EuclideanSpace.torusCoarse 2 54 :
              (Fin (n + 1) → ZMod (3 * 36)) → Fin (n + 1) → ZMod 54) M Γ
            (EuclideanSpace.torusCoarse 3 18 : (Fin (n + 1) → ZMod 54) → Fin (n + 1) → ZMod 18)
            (fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 18))
            ((fun c ↦ z₁ (linkEquiv (siteProj 3 36 (linkEquiv.symm c).1,
                (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (3 * 36))
                (fermionSignCircle (J := 3) (N := 36)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj 3 36 v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := 3) (N := 36) v.1)) cf) k)
      (perturbedParametrixDefect 3 2 2 6
        (chartPenalizedOperatorC γ w ρ 3 2
          (EuclideanSpace.torusCoarse 2 18 : (Fin (n + 1) → ZMod 36) → Fin (n + 1) → ZMod 18)
          M 2 6 Γ
          (EuclideanSpace.torusCoarse 3 6 : (Fin (n + 1) → ZMod 18) → Fin (n + 1) → ZMod 6)
          ψL₁ z₁ ψ₁ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast 36)
          (EuclideanSpace.torusCoarse 2 18 : (Fin (n + 1) → ZMod 36) → Fin (n + 1) → ZMod 18)
          M Γ
          (EuclideanSpace.torusCoarse 3 6 : (Fin (n + 1) → ZMod 18) → Fin (n + 1) → ZMod 6)
          ψL₁ z₁ ψ₁ cf) k₁) := by
  refine isWeightedImage_sum_perturbedParametrixDefect_penalizedOperatorC (J := 3) (N := 36)
    (K := 6) (L := 3) (ℓ₁ := 2) (Jc := 2) (sc := 6) γ w ρ M Γ
    (β₁ := EuclideanSpace.torusCoarse 2 18) (β₂ := EuclideanSpace.torusCoarse 2 54)
    (π₁ := EuclideanSpace.torusCoarse 3 6) (π₂ := EuclideanSpace.torusCoarse 3 18)
    (ψL₂ := fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 18))
    (isTorusBlocks_torusCoarse 2 18) (isTorusBlocks_torusCoarse 2 54)
    (surjective_torusCoarse 2 18) (surjective_torusCoarse 2 54)
    (isTorusBlocks_torusCoarse_torusCoarse 2 3 6) (isTorusBlocks_torusCoarse_torusCoarse 2 3 18)
    (fun x ↦ congrArg ψL₁ (funext fun ν ↦ ?_)) rfl (by norm_num) (by norm_num) z₁ ψ₁ cf k₁
  simp only [EuclideanSpace.torusCoarse, ZMod.val_natCast, val_siteProj]
  rw [ZMod.natCast_eq_natCast_iff']
  omega

end AbelianGauge.OddCover
