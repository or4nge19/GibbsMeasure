/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHGradient
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapSeparated

/-!
# CMP 102b P5a for every chart of the retained rows

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, (90) (D.md:107–112) and (55) (C.md:13): the size of
`Z = A′ − H D(A′)` and of its gradient. The present statement of P5a
(`exists_norm_sub_towerFlatVariationalH_linearizingMap_le`) takes its constants from the (0.4)
chart (`isLayeredChart_structureNewCoordC`), existential after the algebra; the radius of that
chart is bounded by the radius of the local logarithm `localLog`, a choice of the inverse
function theorem. Here P5a is stated for EVERY chart `Φ` of the retained rows, i.e. every `Φ` with
the fields (1)–(2) of the bundle `IsLayeredChart Φ H ρ M η` (T1) reviewed by RV89,
`D = linearizingMap (Φ - Φ′(0)) H`: the radius and the constant
are explicit in the chart constants `(ρ, M, η)`, and the constants of `H` are chosen before the
algebra. The (0.4) chart is one instance; a chart whose constants depend on `d` and `L` only (the
same chart after the series logarithm replaces `localLog`, a ruling) will be another.

* `exists_norm_towerFlatVariationalH_apply_le_uniform`: the value and the gradient of `H w`, with
  `B` and `ϱ₀` chosen BEFORE the algebra (the constants of (161) involve no algebra);
* `exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart` (P5a for every
  chart, a REDUCTION to T1, premise `IsLayeredChart`): for `‖A′‖ < min (ρ/8) (1/(4 K η + 1))`,
  `K = 24 M / ρ²`, the bounds of P5a with `B = B_H · 2 K`;
* `exists_norm_sub_towerFlatVariationalH_linearizingMap_le_via_isLayeredChart`: the present
  statement of P5a re-derived as the instance at the (0.4) chart;
* `exists_norm_sub_towerFlatVariationalH_linearizingMap_le_via_isLayeredChart_separated`: witness
  on the domain sequence with a non-vacuous separation, the premise `IsLayeredChart` included.
-/

@[expose] public section

open Finset

universe uA

namespace LatticeGauge

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The value and the gradient of `H w`, with the constants chosen before the algebra** (CMP
102b C.md:13 and (161) at `U = 1`, the second half of (46); at the flat background (U₀ = 1), the
§F use of CMP 102b; the regular-background form is owed): there are `B ≥ 0` and `ϱ₀`, depending
on `d` and `L ≥ 2` only, such that for every finite-dimensional C⋆-algebra `A`, every domain
sequence with `ϱ ≥ ϱ₀`, every complete axial order and every datum `w` of the retained rows,
`‖(H w)(x, ν)‖ ≤ B ℓ(x)⁻¹ ‖w‖` and `‖(H w)(x + e_μ, ν) − (H w)(x, ν)‖ ≤ B ℓ(x)⁻² ‖w‖`. The proof
of `exists_norm_towerFlatVariationalH_apply_le` (whose statement chooses the constants after the
algebra) with the algebra quantified after the constants. -/
theorem exists_norm_towerFlatVariationalH_apply_le_uniform [Nonempty ι] (hL : 2 ≤ L) :
    ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
        (x : ι → ZMod (towerSize L N K)) (ν μ : ι),
        ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x, ν⟩‖ ≤
            B * (Multiscale.layerScale L K Ω x)⁻¹ * ‖w‖ ∧
          ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x + Pi.single μ 1, ν⟩ -
            ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x, ν⟩‖ ≤
            B * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ * ‖w‖ := by
  obtain ⟨B₀, δ₀, ϱ₁, hB₀, hδ₀, H⟩ := Multiscale.exists_norm_flatVariationalH_le ι hL
  obtain ⟨ϱ₂, hϱ₂⟩ := Filter.eventually_atTop.1 (Multiscale.eventually_le_mul_sub_one
    (2 * Fintype.card ι * Real.log L) (by positivity : (0 : ℝ) < δ₀ / 4 / 2))
  have hS := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₀ / 4) (by positivity)
  have h12 : 0 ≤ 1 + 2 / δ₀ := by have := div_pos two_pos hδ₀; linarith
  have hC : 0 ≤ 2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 4)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h12) hS.le)
  refine ⟨B₀ * (2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 4))), mul_nonneg hB₀ hC,
    max ϱ₁ (max ϱ₂ 2), fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' w x ν μ ↦ ?_⟩
  have hϱ1 : ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ3 : (1 : ℝ) < ϱ := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
    linarith
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  obtain ⟨-, -, hker⟩ := H ϱ hϱ1 (towerSize L N K) K Ω o hgeom ho ho' hsep
  refine norm_towerFlatVariationalH_apply_le_of_kernel hΩ o hB₀ _ (fun _ _ ↦ (Real.exp_pos _).le)
    (fun x ν c ↦ (hker x ν c).1) (fun x ν μ c ↦ (hker x ν c).2 μ) (fun x ↦ ?_) w x ν μ
  refine le_trans (Finset.sum_le_sum fun c _ ↦ ?_)
    (Multiscale.sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale hgeom hϱ3 hsep hδ₀
      (hϱ₂ ϱ hϱ2) x)
  refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
    (by positivity)
  exact le_add_of_nonneg_left (Multiscale.layerDist_nonneg (Nat.cast_nonneg L) _ _)

/-- **CMP 102b P5a for every chart of the retained rows** (D.md:107–112, (90); (55), C.md:13; at the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; uniformity in
`N`, `K`, `Ω` is not asserted here: the chart constants are bound after the tower). A REDUCTION to
T1: the premise is `IsLayeredChart Φ H ρ M η` (for the (0.4) chart it is
`isLayeredChart_structureNewCoordC`). There are `B_H ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2`
only (chosen before the algebra and the chart), such that for every finite-dimensional C⋆-algebra,
every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order, every `Φ` with the fields (1)–(2)
of the bundle `IsLayeredChart Φ H ρ M η` reviewed by RV89 (`H` the flat `H`) and every `A′` with
`‖A′‖ < min (ρ / 8) (1 / (4 K η + 1))`, `K = 24 M / ρ²`, with `D = linearizingMap (Φ - Φ′(0)) H` and
`Z = A′ − H D(A′)`: `‖Z(x, ν)‖ ≤ (1 + B ‖A′‖) ‖A′‖ ℓ(x)⁻¹` and `‖Z(x + e_μ, ν) − Z(x, ν)‖ ≤ ‖A′(x +
e_μ, ν) − A′(x, ν)‖ + B ‖A′‖² ℓ(x)⁻²`, `B = B_H · 2 K`: the radius and the constant are explicit in
`d`, `L` and the chart constants `(ρ, M, η)`. -/
theorem exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ BH ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling A L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ρ M η : ℝ),
        IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρ M η →
      ∀ A' : ScaledSup (layerCurlScaling A L K N Ω),
        ‖A'‖ < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν μ : ι),
        ‖ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
            (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
              (towerFlatVariationalH A L K N Ω o) A')) ⟨x, ν⟩‖ ≤
          (1 + BH * (2 * (24 * M / ρ ^ 2)) * ‖A'‖) * ‖A'‖ *
            (Multiscale.layerScale L K Ω x)⁻¹ ∧
        ‖ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
            (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
              (towerFlatVariationalH A L K N Ω o) A')) ⟨x + Pi.single μ 1, ν⟩ -
          ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
            (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
              (towerFlatVariationalH A L K N Ω o) A')) ⟨x, ν⟩‖ ≤
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ +
            BH * (2 * (24 * M / ρ ^ 2)) * ‖A'‖ ^ 2 *
              (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by
  obtain ⟨BH, hBH, ϱH, HH⟩ := exists_norm_towerFlatVariationalH_apply_le_uniform (ι := ι) hL
  refine ⟨BH, hBH, ϱH, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρ M η hch A' hA' x ν μ ↦ ?_⟩
  obtain ⟨-, hDB⟩ := hch.linearizingMap_spec
  have hA'b : A' ∈ Metric.ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) := mem_ball_zero_iff.2 hA'
  have hDle := (hDB A' hA'b).2.1
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 24 * M / ρ ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ScaledSup (layerCurlScaling A L K N Ω) →
      (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
      D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) :=
    ⟨_, rfl⟩
  rw [← hKc, ← hD] at hDle ⊢
  obtain ⟨h1, h2⟩ := HH ϱ hϱ A N K Mc Ω hΩ o ho ho' (D A') x ν μ
  have hX : ‖ScaledSup.toFun A' ⟨x, ν⟩‖ ≤ ‖A'‖ * (Multiscale.layerScale L K Ω x)⁻¹ :=
    ((CurlNorm.norm_le_iff (norm_nonneg A')).1 le_rfl).1 ⟨x, ν⟩
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) x
  have hA0 := norm_nonneg A'
  have hi1 : 0 ≤ BH * (Multiscale.layerScale L K Ω x)⁻¹ := by positivity
  have hi2 : 0 ≤ BH * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by positivity
  simp only [ScaledSup.toFun_sub, Pi.sub_apply]
  constructor
  · calc ‖ScaledSup.toFun A' ⟨x, ν⟩ - ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
          (D A')) ⟨x, ν⟩‖
        ≤ ‖A'‖ * (Multiscale.layerScale L K Ω x)⁻¹ + BH * (Multiscale.layerScale L K Ω x)⁻¹ *
            (2 * Kc * ‖A'‖ ^ 2) :=
          (norm_sub_le _ _).trans (add_le_add hX (h1.trans
            (mul_le_mul_of_nonneg_left hDle hi1)))
      _ = (1 + BH * (2 * Kc) * ‖A'‖) * ‖A'‖ * (Multiscale.layerScale L K Ω x)⁻¹ := by ring
  · have e : ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ -
          ScaledSup.toFun (towerFlatVariationalH A L K N Ω o (D A')) ⟨x + Pi.single μ 1, ν⟩ -
          (ScaledSup.toFun A' ⟨x, ν⟩ -
            ScaledSup.toFun (towerFlatVariationalH A L K N Ω o (D A')) ⟨x, ν⟩) =
        (ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩) -
          (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o (D A')) ⟨x + Pi.single μ 1, ν⟩ -
            ScaledSup.toFun (towerFlatVariationalH A L K N Ω o (D A')) ⟨x, ν⟩) := by abel
    rw [e]
    calc _ ≤ ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ +
          BH * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ * (2 * Kc * ‖A'‖ ^ 2) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (h2.trans
            (mul_le_mul_of_nonneg_left hDle hi2)))
      _ = _ := by ring

end Uniform

section Instance

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b P5a at the (0.4) chart, as an instance of P5a for every chart** (at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). WEAKER THAN THE
PRINT IN THE CONSTANTS, as the present statement: `a`, `B`, `ϱ₀` depend on `d`, `L` and the
algebra `A`, the last ONLY through the constants `(ρ, M, η)` of T1 at `A`
(`isLayeredChart_structureNewCoordC`, existential after `A`). The statement of
`exists_norm_sub_towerFlatVariationalH_linearizingMap_le`, re-derived from
`exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart` with
`a = min (ρ / 8) (1 / (4 K η + 1))`, `B = B_H · 2 K`, `K = 24 M / ρ²`. -/
theorem exists_norm_sub_towerFlatVariationalH_linearizingMap_le_via_isLayeredChart [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν μ : ι),
          ‖ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A')) ⟨x, ν⟩‖ ≤
            (1 + B * ‖A'‖) * ‖A'‖ * (Multiscale.layerScale L K Ω x)⁻¹ ∧
          ‖ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A')) ⟨x + Pi.single μ 1, ν⟩ -
            ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A')) ⟨x, ν⟩‖ ≤
            ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ +
              B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by
  obtain ⟨BH, hBH, ϱH, HH⟩ :=
    exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart (ι := ι) (L := L) hL
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  refine ⟨min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)), lt_min (by linarith) (by positivity),
    BH * (2 * (24 * M / ρ ^ 2)), by positivity, max ϱH ϱc,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' x ν μ ↦ ?_⟩
  have hch := (Hc ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho').1
  exact HH ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' _ ρ M η hch A' hA' x ν μ

/-- **Witness of P5a for every chart, at the (0.4) chart, on a domain sequence with a non-vacuous
separation** (at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form
is owed): with the constants `(ρ, M, η)` of T1 and `B_H`, `ϱ₀` of
`exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart`, for EVERY `ϱ ≥ ϱ₀`
the domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site
outside `Ω₀`, a site of `Ω₀ ∖ Ω₁`, a site of `Ω₁`, retained rows on both levels, the guard, a
complete axial order) carries the premise `IsLayeredChart` of the (0.4) chart and the bounds of
P5a for `D = towerFlatLinearizingMap`. -/
theorem exists_norm_sub_towerFlatVariationalH_linearizingMap_le_via_isLayeredChart_separated
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ BH ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N, ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
        IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
        (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
        (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
        ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        IsLayeredChart (fun Z : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
              (retainedBonds L N 1 Ω) (ScaledSup.toFun Z))
          (towerFlatVariationalH A L 1 N Ω o) ρ M η ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω),
          ‖A'‖ < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) →
        ∀ (x : ι → ZMod (towerSize L N 1)) (ν μ : ι),
          ‖ScaledSup.toFun (A' - towerFlatVariationalH A L 1 N Ω o
              (towerFlatLinearizingMap A L 1 N Ω o A')) ⟨x, ν⟩‖ ≤
            (1 + BH * (2 * (24 * M / ρ ^ 2)) * ‖A'‖) * ‖A'‖ *
              (Multiscale.layerScale L 1 Ω x)⁻¹ ∧
          ‖ScaledSup.toFun (A' - towerFlatVariationalH A L 1 N Ω o
              (towerFlatLinearizingMap A L 1 N Ω o A')) ⟨x + Pi.single μ 1, ν⟩ -
            ScaledSup.toFun (A' - towerFlatVariationalH A L 1 N Ω o
              (towerFlatLinearizingMap A L 1 N Ω o A')) ⟨x, ν⟩‖ ≤
            ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ +
              BH * (2 * (24 * M / ρ ^ 2)) * ‖A'‖ ^ 2 *
                (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹ := by
  obtain ⟨BH, hBH, ϱH, HH⟩ :=
    exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart (ι := ι) (L := L) hL
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  refine ⟨ρ, hρ, M, hM, η, hη, BH, hBH, max ϱH ϱc, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  have hch := (Hc ϱ ((le_max_right _ _).trans hϱ) N 1 1 Ω hΩ hNg o ho ho').1
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', hch,
    HH ϱ ((le_max_left _ _).trans hϱ) A N 1 1 Ω hΩ o ho ho' _ ρ M η hch⟩

end Instance

end LatticeGauge
