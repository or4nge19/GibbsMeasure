/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartLinkAveraging
public import GibbsMeasure.Mathlib.Analysis.Calculus.LineDeriv.Constant

/-!
# The kernel of the derivative of the nonlinear part of the averages, in layered units

T. Bałaban, CMP 102 (1985) 277, §C, (68)–(73): the kernel bound (73) of the derivative `𝔇` of
the linearising map comes from the equation (68) for `𝔇` once the derivative of the NONLINEAR
part `C_j` of the averages (C.md:3) is a local averaging with a constant independent of the
depth, (72). This file states that input in the form of the hypothesis `hC'` of
`norm_fderiv_linearizingChange_single_apply_le` (`Mathlib/Analysis/Analytic/
LinearizingChangeKernel`): `‖C′(z) v (j, c)‖ ≤ γ Σ_l q((j, c), l) ‖v l‖` with `q ≥ 0`,
`Σ_l q ≤ 1`, at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background
form is owed.

The units. The derivative is taken on the layered space `ScaledSup (layerCurlScaling …)`, and the
direction `v` is measured in the LAYERED coordinates: the field `l ↦ ℓ(l)⁻¹ v(l)`, `ℓ = layerScale`
(the field of layered norm `sup ‖v‖` when its curl is small). In these units the row `(j, c)`
(block side `m = L^{K-j}`) reads at most `2 d m^d` links (its cone `B(c₋) ∪ B(c₊)`), each with the
weight `C ‖z‖ m^{1-d} ℓ(l)⁻¹ ≤ C L ‖z‖ m^{-d}` (T2 and `ℓ(l)⁻¹ ≤ L/m` on the cone,
`layerScale_inv_le_of_mem_cone`), so `γ = 2 d L C ‖z‖` and `q = (2 d m^d)⁻¹ 1_cone`, uniformly in
the depth: the constant `γ = 2 d L · C ‖B′‖` of the tower route. In the plain coordinates the
same row has `γ = 2 d C ‖z‖ m`, not uniform in the depth.

## Main statements

* `card_filter_towerIndex_site_le`: the links of the finest torus starting in two cells of level
  `j` number at most `2 d L^{(K-j) d}`.
* `sum_ite_inv_le_one`: the weights `a⁻¹ 1_p` of a set of at most `a` points have total mass at
  most `1`.
* `IsLayeredLinkAveraging.norm_fderiv_sub_apply_le`: from (72) (`IsLayeredLinkAveraging`), the
  locality of the derivative off a cone and the scale bound on the cone, the kernel bound of the
  full derivative difference in layered units.
* `exists_norm_fderiv_sub_structureNewCoordC_apply_le`: **its instance at the new averages of
  (0.4)** (constants before the volume, the depth and the domain sequence; no hypothesis on the
  chart), with the cone and its count (`card_filter_towerCone_le`); witness
  `exists_norm_fderiv_sub_structureNewCoordC_apply_le_univ`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

section Count

/-- **The links starting in two cells of level `j`**: on the finest torus of the tower, the links
whose site lies in the cell of `y` or of `y'` (level `j ≤ K`) number at most
`2 d L^{(K - j) d}` (`L^{d (K - j)}` sites per cell, `card_filter_towerIndex_eq`, and `d`
directions per site). -/
theorem card_filter_towerIndex_site_le {N K j : ℕ} [NeZero N] (hj : j ≤ K)
    (y y' : ι → ZMod (towerSize L N j)) :
    ((univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      towerIndex L N K j l.site = y ∨ towerIndex L N K j l.site = y').card : ℝ) ≤
      2 * Fintype.card ι * (L : ℝ) ^ ((K - j) * Fintype.card ι) := by
  have hsub : (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      towerIndex L N K j l.site = y ∨ towerIndex L N K j l.site = y') ⊆
      ((univ.filter fun x ↦ towerIndex L N K j x = y ∨ towerIndex L N K j x = y') ×ˢ
        (univ : Finset ι)).map LatticeLink.equivProd.symm.toEmbedding := by
    intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    simp only [mem_map, mem_product, mem_filter, mem_univ, true_and, and_true,
      Equiv.coe_toEmbedding, Prod.exists]
    exact ⟨l.site, l.dir, hl, rfl⟩
  have h1 := card_le_card hsub
  rw [card_map, card_product, card_univ] at h1
  have h2 : (univ.filter fun x : ι → ZMod (towerSize L N K) ↦
      towerIndex L N K j x = y ∨ towerIndex L N K j x = y').card ≤
      (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ towerIndex L N K j x = y).card +
        (univ.filter fun x : ι → ZMod (towerSize L N K) ↦ towerIndex L N K j x = y').card := by
    rw [filter_or]
    exact card_union_le _ _
  have hy := card_filter_towerIndex_eq (L := L) (N := N) (K := K) hj y
  have hy' := card_filter_towerIndex_eq (L := L) (N := N) (K := K) hj y'
  have h3 : ((univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      towerIndex L N K j l.site = y ∨ towerIndex L N K j l.site = y').card : ℝ) ≤
      (((univ.filter fun x : ι → ZMod (towerSize L N K) ↦ towerIndex L N K j x = y).card : ℝ) +
        ((univ.filter fun x : ι → ZMod (towerSize L N K) ↦
          towerIndex L N K j x = y').card : ℝ)) * Fintype.card ι := by
    have h4 := h1.trans (Nat.mul_le_mul_right (Fintype.card ι) h2)
    exact_mod_cast h4
  rw [hy, hy', mul_comm (Fintype.card ι) (K - j)] at h3
  linarith

/-- **The cone of a link `c` of level `j`** (the links of the finest torus both of whose end
points lie in the cells of `c₋` and `c₊`, CMP 98 §D Proposition 4, `B^{K-j}(c₋) ∪ B^{K-j}(c₊)`)
number at most `2 d L^{(K - j) d}`. -/
theorem card_filter_towerCone_le {N K j : ℕ} [NeZero N] (hj : j ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
    ((univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      (towerIndex L N K j l.site = c.site ∨
        towerIndex L N K j l.site = c.site + Pi.single c.dir 1) ∧
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1)).card :
      ℝ) ≤ 2 * Fintype.card ι * (L : ℝ) ^ ((K - j) * Fintype.card ι) := by
  refine le_trans ?_ (card_filter_towerIndex_site_le hj c.site (c.site + Pi.single c.dir 1))
  refine Nat.cast_le.2 (card_le_card fun l hl ↦ ?_)
  rw [mem_filter] at hl ⊢
  exact ⟨hl.1, hl.2.1⟩

end Count

/-- **Weights of total mass at most one**: if a predicate holds at at most `a` points (`a > 0`),
the weights `a⁻¹ 1_p` sum to at most `1`. -/
theorem sum_ite_inv_le_one {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] {a : ℝ}
    (ha : 0 < a) (hp : ((univ.filter p).card : ℝ) ≤ a) :
    ∑ x, (if p x then a⁻¹ else 0) ≤ 1 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  exact (div_le_one ha).2 hp

section Kernel

variable {K N : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The kernel bound `hC′` from (72), in layered units** (CMP 102b (68)–(72); the input of
`norm_fderiv_linearizingChange_single_apply_le`): let `Φ` satisfy (72)
(`IsLayeredLinkAveraging Φ ρ C`, `C ≥ 0`), let the row `(j, c)` not depend on the links outside a
cone `cone j c` (`hloc`: the derivative in the direction of such a link is `0`; assumed at every
field; read at `0` and at one field of the ball), and let every link of the cone have
`ℓ(l)⁻¹ ≤ L L^{-(K-j)}` (`hscale`). Then for `z` in the layered ball of radius `ρ` and every field
`w`, in the layered direction `l ↦ ℓ(l)⁻¹ w(l)`, `‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l
q(l) ‖w l‖`, `q(l) = (2 d L^{(K-j) d})⁻¹ 1[l ∈ cone j c]`: `γ = 2 d L C ‖z‖` uniform in the depth.
The statement holds trivially for families nowhere differentiable on the ball (no T1). -/
theorem IsLayeredLinkAveraging.norm_fderiv_sub_apply_le [Nonempty ι]
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
      retainedBonds L N K Ω j → A}
    {ρ C : ℝ} (hΦ : IsLayeredLinkAveraging Φ ρ C) (hC : 0 ≤ C)
    (cone : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
      Finset (LatticeLink (ι → ZMod (towerSize L N K)) ι))
    (hloc : ∀ (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      l ∉ cone j c → fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0)
    (hscale : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι), l ∈ cone j c →
      (Multiscale.layerScale L K Ω l.site)⁻¹ ≤ L * levelSpacing L (K - j))
    {z : ScaledSup (layerCurlScaling A L K N Ω)} (hz : z ∈ ball 0 ρ)
    (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ‖(fderiv ℂ Φ z - fderiv ℂ Φ 0) (ScaledSup.ofFun _ fun l ↦
        (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
      2 * Fintype.card ι * L * C * ‖z‖ *
        ∑ l, (if l ∈ cone j c then
          (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
          ‖w l‖ := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨s, hs⟩ : ∃ s : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℂ,
      ∀ l, s l = (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) := ⟨_, fun _ ↦ rfl⟩
  have hfun : (fun l ↦ (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) =
      fun l ↦ s l • w l := funext fun l ↦ by rw [hs]
  let e : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →+
      ScaledSup (layerCurlScaling A L K N Ω) :=
    { toFun := ScaledSup.ofFun _, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hsum : ScaledSup.ofFun (layerCurlScaling A L K N Ω) (fun l ↦ s l • w l) =
      ∑ l, ScaledSup.ofFun (layerCurlScaling A L K N Ω) (Pi.single l (s l • w l)) := by
    have h := map_sum e (fun l ↦ Pi.single l (s l • w l)) univ
    rw [univ_sum_single] at h
    exact h
  rw [hfun, hsum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ ↦ ?_
  by_cases hl : l ∈ cone j c
  · rw [ite_eq_left hl]
    have h1 := hΦ z hz j c l (s l • w l)
    have hP : (fderiv ℂ Φ z - fderiv ℂ Φ 0)
        (ScaledSup.ofFun (layerCurlScaling A L K N Ω) (Pi.single l (s l • w l))) j c =
        fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l (s l • w l))) j c -
          fderiv ℂ Φ 0 (ScaledSup.ofFun _ (Pi.single l (s l • w l))) j c := rfl
    rw [hP]
    refine h1.trans ?_
    have hℓ : 0 ≤ (Multiscale.layerScale L K Ω l.site)⁻¹ :=
      inv_nonneg.2 (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le
    have hsw : ‖s l • w l‖ = (Multiscale.layerScale L K Ω l.site)⁻¹ * ‖w l‖ := by
      rw [norm_smul, hs, Complex.norm_real, Real.norm_of_nonneg hℓ]
    have hsc := hscale j c l hl
    rw [levelSpacing] at hsc
    have hpos : 0 ≤ C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) /
        (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) := by positivity
    rw [hsw]
    calc C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) / (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) *
          ((Multiscale.layerScale L K Ω l.site)⁻¹ * ‖w l‖)
        ≤ C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) / (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) *
          ((L * ((L : ℝ) ^ (K - (j : ℕ)))⁻¹) * ‖w l‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc (norm_nonneg _)) hpos
      _ = 2 * Fintype.card ι * L * C * ‖z‖ *
          ((2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ * ‖w l‖) := by
        have hd0 : (Fintype.card ι : ℝ) ≠ 0 := hd.ne'
        have hL0' : (L : ℝ) ≠ 0 := hL0.ne'
        field_simp
        try ring
  · rw [ite_eq_right hl, zero_mul, mul_zero]
    have h0 : (fderiv ℂ Φ z - fderiv ℂ Φ 0)
        (ScaledSup.ofFun (layerCurlScaling A L K N Ω) (Pi.single l (s l • w l))) j c = 0 := by
      change fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l (s l • w l))) j c -
        fderiv ℂ Φ 0 (ScaledSup.ofFun _ (Pi.single l (s l • w l))) j c = 0
      rw [hloc z j c l _ hl, hloc 0 j c l _ hl, sub_zero]
    rw [h0, norm_zero]

end Kernel

/-- **The rows of (0.4) do not see the links off their cone** (CMP 98 §D Proposition 4 for the
composite, T2-0, at the flat background): for every tower with `2 (R + 1) ≤ L N`, the derivative
of the retained rows `structureNewCoordC contourFamily 1 (retainedBonds …)` at any field, in the
direction of a fine link `l` that does not have both end points in the cells of `c₋`, `c₊` (level
`j`), vanishes at the row `(j, c)`: the row is constant along that direction
(`IsStepChart.towerStepUnits_apply_congr` at `isStepChart_stepNewAverageUnits`). -/
theorem fderiv_structureNewCoordC_single_apply_eq_zero [FiniteDimensional ℂ A] (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (hN : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N)
    (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A)
    (hl : ¬ ((towerIndex L N K j l.site = c.1.site ∨
        towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1))) :
    fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z
        (ScaledSup.ofFun _ (Pi.single l u)) j c = 0 := by
  obtain ⟨r, -, B, -, H⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  refine fderiv_apply_apply_eq_zero_of_forall_add_smul_eq fun t ↦ ?_
  have hW : towerStepUnits (fun M ↦ stepNewAverageUnits contourFamily L M 1)
      (expField (ScaledSup.toFun (z + t • ScaledSup.ofFun _ (Pi.single l u)))) j c =
      towerStepUnits (fun M ↦ stepNewAverageUnits contourFamily L M 1)
        (expField (ScaledSup.toFun z)) j c := by
    refine (H N hN).towerStepUnits_apply_congr le_rfl _ _ j.is_le c.1 fun l' h1 h2 ↦ ?_
    have hne : l' ≠ l := fun h ↦ hl (by subst h; exact ⟨h1, h2⟩)
    simp only [expField, ScaledSup.toFun_add, ScaledSup.toFun_smul, ScaledSup.toFun_ofFun,
      Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, add_zero]
  have e1 := congrFun (congrFun (structureNewCoordC_one_eq_towerStepUnits contourFamily
    (retainedBonds L N K Ω) (ScaledSup.toFun (z + t • ScaledSup.ofFun _ (Pi.single l u))))
      j) c
  have e2 := congrFun (congrFun (structureNewCoordC_one_eq_towerStepUnits contourFamily
    (retainedBonds L N K Ω) (ScaledSup.toFun z)) j) c
  change structureNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (retainedBonds L N K Ω)
      (ScaledSup.toFun (z + t • ScaledSup.ofFun _ (Pi.single l u))) j c =
    structureNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (retainedBonds L N K Ω)
      (ScaledSup.toFun z) j c
  rw [e1, e2, hW]

/-- **The kernel bound `hC′` at the new averages of (0.4) on one tower, from (72)** (a REDUCTION
to T2 at (0.4), `isLayeredLinkAveraging_structureNewCoordC`, whose conclusion is the premise
`hT`; discharged in `exists_norm_fderiv_sub_structureNewCoordC_apply_le`): on a tower with
`2 (R + 1) ≤ L N` and a domain sequence with separation `(d (d + 3) + 2) L ≤ ϱ`, if the retained
rows `Φ` of (0.4) satisfy `IsLayeredLinkAveraging Φ ρ C` (`C ≥ 0`), then at every `z` of the
layered ball of radius `ρ`, `‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`,
`q(l) = (2 d L^{(K-j) d})⁻¹` on the cone of `c` and `0` off it. -/
theorem norm_fderiv_sub_structureNewCoordC_apply_le [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (hN : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N) {ρ C : ℝ}
    (hT : IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρ C) (hC : 0 ≤ C)
    {z : ScaledSup (layerCurlScaling A L K N Ω)} (hz : z ∈ ball 0 ρ)
    (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z -
              fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
        (ScaledSup.ofFun _ fun l ↦
          (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
      2 * Fintype.card ι * L * C * ‖z‖ *
        ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                  (towerIndex L N K j l.site = c.1.site ∨
                    towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                  (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                    towerIndex L N K j (l.site + Pi.single l.dir 1) =
                      c.1.site + Pi.single c.1.dir 1)) then
          (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
          ‖w l‖ := by
  obtain ⟨cone, hcone⟩ : ∃ cone : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
      Finset (LatticeLink (ι → ZMod (towerSize L N K)) ι), ∀ j c, cone j c =
        univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          (towerIndex L N K j l.site = c.1.site ∨
            towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
          (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
            towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hloc : ∀ (z' : ScaledSup (layerCurlScaling A L K N Ω)) (j' : Fin (K + 1))
      (c' : retainedBonds L N K Ω j') (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      l ∉ cone j' c' → fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z'
        (ScaledSup.ofFun _ (Pi.single l u)) j' c' = 0 := by
    intro z' j' c' l u hl
    refine fderiv_structureNewCoordC_single_apply_eq_zero hL Ω hN z' j' c' l u fun h ↦ hl ?_
    rw [hcone, mem_filter]
    exact ⟨mem_univ _, h⟩
  have hscale : ∀ (j' : Fin (K + 1)) (c' : retainedBonds L N K Ω j')
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι), l ∈ cone j' c' →
      (Multiscale.layerScale L K Ω l.site)⁻¹ ≤ L * levelSpacing L (K - j') := by
    intro j' c' l hl
    rw [hcone, mem_filter] at hl
    exact layerScale_inv_le_of_mem_cone hΩ hϱ j'.is_le (mem_retainedBonds.1 c'.2).1 hl.2.1
  have key := IsLayeredLinkAveraging.norm_fderiv_sub_apply_le hT hC cone hloc hscale hz w j c
  rw [hcone] at key
  exact key

/-- **The kernel bound `hC′` at the new averages of (0.4), at the flat background** (CMP 102b
(72) in the form of the hypothesis of `norm_fderiv_linearizingChange_single_apply_le`; the §F
use, the regular-background form is owed): there are `ρ > 0`, `C ≥ 0` and `ϱ₀`, depending on
`d`, `L ≥ 2` and `A` only, such that for every tower with `2 (R + 1) ≤ L N`, every depth and
every domain sequence with separation `ϱ ≥ ϱ₀`, the retained rows `Φ` of
`structureNewCoordC contourFamily 1 (retainedBonds …)` satisfy, at every `z` of the layered ball
of radius `ρ`, for every field `w` and row `(j, c)`,
`‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`, with
`q(l) = (2 d L^{(K-j) d})⁻¹` on the cone of `c` (both end points of `l` in the cells of `c₋`,
`c₊`) and `0` off it; the weights have total mass at most `1` (`card_filter_towerCone_le`,
`sum_ite_inv_le_one`). No hypothesis on the chart: T2 (`isLayeredLinkAveraging_structureNewCoordC`),
T2-0 (`fderiv_structureNewCoordC_single_apply_eq_zero`) and T2-0b
(`layerScale_inv_le_of_mem_cone`). -/
theorem exists_norm_fderiv_sub_structureNewCoordC_apply_le [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
        ∀ (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
          ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z -
              fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
              (ScaledSup.ofFun _ fun l ↦
                (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
            2 * Fintype.card ι * L * C * ‖z‖ *
              ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                  (towerIndex L N K j l.site = c.1.site ∨
                    towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                  (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                    towerIndex L N K j (l.site + Pi.single l.dir 1) =
                      c.1.site + Pi.single c.1.dir 1)) then
                (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
                ‖w l‖ := by
  obtain ⟨ρ, hρ, C, hC, ϱ₁, HT⟩ := isLayeredLinkAveraging_structureNewCoordC (ι := ι) (A := A) hL
  refine ⟨ρ, hρ, C, hC, max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN z hz w j c ↦ ?_⟩
  exact norm_fderiv_sub_structureNewCoordC_apply_le hL hΩ (le_of_max_le_right hϱ) hN
    (HT ϱ (le_of_max_le_left hϱ) N K Mc Ω hΩ hN) hC hz w j c

/-- **Witness of `exists_norm_fderiv_sub_structureNewCoordC_apply_le`**: on the constant domain
sequence `Ω_j = (ℤ/n)^ι` (every site of layer `K`, `ℓ ≡ L^K`; the retained rows are the coarsest
links, with cones of depth `K` and `2 d L^{K d}`-link double blocks), at every tower with
`2 (R + 1) ≤ L N` and every depth. -/
theorem exists_norm_fderiv_sub_structureNewCoordC_apply_le_univ [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N fun _ ↦ univ)) ρ,
        ∀ (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
          (c : retainedBonds L N K (fun _ ↦ univ) j),
          ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N fun _ ↦ univ) ↦
                structureNewCoordC contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (retainedBonds L N K fun _ ↦ univ) (ScaledSup.toFun Z)) z -
              fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N fun _ ↦ univ) ↦
                structureNewCoordC contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (retainedBonds L N K fun _ ↦ univ) (ScaledSup.toFun Z)) 0)
              (ScaledSup.ofFun _ fun l ↦
                (((Multiscale.layerScale L K (fun _ ↦ univ) l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
            2 * Fintype.card ι * L * C * ‖z‖ *
              ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                  (towerIndex L N K j l.site = c.1.site ∨
                    towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                  (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                    towerIndex L N K j (l.site + Pi.single l.dir 1) =
                      c.1.site + Pi.single c.1.dir 1)) then
                (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
                ‖w l‖ := by
  obtain ⟨ρ, hρ, C, hC, ϱ₀, H⟩ :=
    exists_norm_fderiv_sub_structureNewCoordC_apply_le (ι := ι) (A := A) hL
  exact ⟨ρ, hρ, C, hC, fun N K _ hN ↦ H ϱ₀ le_rfl N K 1
    (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
    hN⟩

end LatticeGauge
