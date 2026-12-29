/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapRate
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartLayeredChartOfLe

/-!
# CMP 102b (73) for every chart of the retained rows, and at every step with the bundle

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, (73) (Proposition 3, C.md:205; the input of (85)–(86) and of P4c,
P6): the derivative of the linearising map `D` in the direction of one fine link. The present
statements (`norm_fderiv_towerFlatLinearizingMap_single_le_of_rate`, the counted form
`exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel`) are at the (0.4) chart only. Here
the per-tower statement is proved for EVERY chart `Φ` of the retained rows with three properties
— T1 (`IsLayeredChart Φ H ρc M η`), T2 (`IsLayeredLinkAveraging Φ ρT C`, CMP 102b (72)) and the
locality of the rows on the cone of their link (the derivative of the row `(j, c)` in the
direction of a fine link off the cone of `c` vanishes; T2-0 in derivative form) — with
`D = linearizingMap (Φ - Φ′(0)) H`; nothing of the (0.4) chart is unfolded. The (0.4) statement is
its instance; at every normalised step with the one-step bundle the three properties are theorems
(T1 `isLayeredChart_towerStepUnits_of_le`, T2 `isLayeredLinkAveraging_towerStepUnits`, the
locality `IsStepChart.fderiv_chart_towerStepUnits_single_apply_eq_zero` from T2-0), so the counted
form holds at every step, on every tower `M₀ ≤ N` (the guard `2 (R + 1) ≤ L N` of (0.4) is not
needed), with constants depending on `d`, `L`, the bundle constants and the algebra (S4 COMPILED
AT A FIXED GROUP (a READING); PART against "depend on d and L only").

* `IsStepChart.fderiv_chart_towerStepUnits_single_apply_eq_zero`: the locality at every step;
* `IsLayeredLinkAveraging.norm_fderiv_sub_apply_le_of_towerCone`: the kernel bound `hC′` from T2
  and the locality, for every chart;
* `norm_fderiv_linearizingMap_single_le_of_rate` (73) at a rate for every chart (a REDUCTION to T1,
  T2, the locality and (161));
* `norm_fderiv_towerFlatLinearizingMap_single_le_of_rate_via_isLayeredChart`: the present
  per-tower statement re-derived as the instance at the (0.4) chart;
* `exists_norm_fderiv_linearizingMap_single_le_of_kernel_towerStepUnits`: the counted form of (73)
  at every step with the bundle (a REDUCTION to (161) only, as the present counted form).
-/

@[expose] public section

open Complex Metric Finset NormedSpace Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The rows of the composite of a step with the bundle do not see the links off their cone**
(CMP 98 §D Proposition 4 for the composite, T2-0 in derivative form; at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): for every normalised step
`S` with `IsStepChart L M₀ S r B` and every tower `M₀ ≤ N`, the derivative of the retained rows
`z ↦ -i log towerStepUnits S (exp (i z)) j c`, at any field, in the direction of a fine link `l`
that does not have both end points in the cells of `c₋`, `c₊` (level `j`), vanishes at the row
`(j, c)`: the row is constant along that direction (`IsStepChart.towerStepUnits_apply_congr`). The
statement of `fderiv_structureNewCoordC_single_apply_eq_zero` (the (0.4) step under the guard
`2 (R + 1) ≤ L N`) for every step with the bundle, on every tower `M₀ ≤ N`. -/
theorem IsStepChart.fderiv_chart_towerStepUnits_single_apply_eq_zero {M₀ : ℕ}
    {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
    {r B : ℝ} (hS : IsStepChart L M₀ S r B) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A)
    (hl : ¬ ((towerIndex L N K j l.site = c.1.site ∨
        towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1))) :
    fderiv ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j) ↦
      -(Complex.I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) z
        (ScaledSup.ofFun _ (Pi.single l u)) j c = 0 := by
  refine fderiv_apply_apply_eq_zero_of_forall_add_smul_eq fun t ↦ ?_
  have hW : towerStepUnits S
      (expField (ScaledSup.toFun (z + t • ScaledSup.ofFun _ (Pi.single l u)))) j c =
      towerStepUnits S (expField (ScaledSup.toFun z)) j c := by
    refine hS.towerStepUnits_apply_congr hN _ _ j.is_le c.1 fun l' h1 h2 ↦ ?_
    have hne : l' ≠ l := fun h ↦ hl (by subst h; exact ⟨h1, h2⟩)
    simp only [expField, ScaledSup.toFun_add, ScaledSup.toFun_smul, ScaledSup.toFun_ofFun,
      Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, add_zero]
  exact congrArg (fun W : Aˣ ↦ -(Complex.I • localLog ℂ A (W : A))) hW

/-- **The kernel bound `hC′` from (72) and the locality, for every chart** (CMP 102b (68)–(72); at
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed;
uniformity in `N`, `K`, `Ω` is not asserted here: the chart constants are bound after the tower):
the statement of `norm_fderiv_sub_structureNewCoordC_apply_le` for every chart `Φ` of the retained
rows, a REDUCTION to T2 (premise `hT`; premise `IsLayeredLinkAveraging`: CERTIFIED WITH LABEL by
review RV122 as a premise only together with T1) and to the locality of the rows on the cone of
their link (premise `hloc`, assumed at every field; read at `0` and at one field of the ball; at
(0.4) it is `fderiv_structureNewCoordC_single_apply_eq_zero`, at a step with the bundle
`IsStepChart.fderiv_chart_towerStepUnits_single_apply_eq_zero`). On a domain sequence with
separation `(d (d + 3) + 2) L ≤ ϱ`, at every `z` of the layered ball of radius `ρ`, for every field
`w` and row `(j, c)`, `‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`,
`q(l) = (2 d L^{(K-j) d})⁻¹` on the cone of `c` (both end points of `l` in the cells of `c₋`, `c₊`)
and `0` off it. No volume bound. The statement holds trivially for families nowhere differentiable
on the ball (no T1). -/
theorem IsLayeredLinkAveraging.norm_fderiv_sub_apply_le_of_towerCone [Nonempty ι] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
      retainedBonds L N K Ω j → A}
    {ρ C : ℝ} (hT : IsLayeredLinkAveraging Φ ρ C) (hC : 0 ≤ C)
    (hloc : ∀ (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ¬ ((towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0)
    {z : ScaledSup (layerCurlScaling A L K N Ω)} (hz : z ∈ ball 0 ρ)
    (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ‖(fderiv ℂ Φ z - fderiv ℂ Φ 0) (ScaledSup.ofFun _ fun l ↦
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
  have hloc' : ∀ (z' : ScaledSup (layerCurlScaling A L K N Ω)) (j' : Fin (K + 1))
      (c' : retainedBonds L N K Ω j') (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      l ∉ cone j' c' → fderiv ℂ Φ z' (ScaledSup.ofFun _ (Pi.single l u)) j' c' = 0 := by
    intro z' j' c' l u hl
    refine hloc z' j' c' l u fun h ↦ hl ?_
    rw [hcone, mem_filter]
    exact ⟨mem_univ _, h⟩
  have hscale : ∀ (j' : Fin (K + 1)) (c' : retainedBonds L N K Ω j')
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι), l ∈ cone j' c' →
      (Multiscale.layerScale L K Ω l.site)⁻¹ ≤ L * levelSpacing L (K - j') := by
    intro j' c' l hl
    rw [hcone, mem_filter] at hl
    exact layerScale_inv_le_of_mem_cone hΩ hϱ j'.is_le (mem_retainedBonds.1 c'.2).1 hl.2.1
  have key := IsLayeredLinkAveraging.norm_fderiv_sub_apply_le hT hC cone hloc' hscale hz w j c
  rw [hcone] at key
  exact key

section Rate

variable {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **CMP 102b (73) at `U₀ = 1` on one tower at a rate `δ` and a gap `g`, for every chart** (a
REDUCTION to T2, premise `hT` (premise `IsLayeredLinkAveraging`: CERTIFIED WITH LABEL by review
RV122 as a premise only together with T1); to T1, premise `hch`; to the locality of the rows,
premise `hloc` (assumed at every field; read at `0` and at one field of the ball); and to the kernel
bound (161) of the flat `H`, premise `hker`. At the flat background (U₀ = 1), the §F use of CMP
102b; the regular-background form is owed; uniformity in `N`, `K`, `Ω` is not asserted here: the
chart constants are bound after the tower): the statement of
`norm_fderiv_towerFlatLinearizingMap_single_le_of_rate` for every chart `Φ` of the retained rows,
with `D = linearizingMap (Φ - Φ′(0)) H` (`H` the flat `H`) in place of the (0.4) linearising map and
without the guard `2 (R + 1) ≤ L N` (used at (0.4) for the locality only): for `δ ≥ 0`, `g > 0` with
`log L / (ϱ - 1) ≤ δ₀ - (δ + g)`, `log L / (ϱ - 1) ≤ g / 2`, the counting condition at `g` and the
smallness conditions on `a`, for `‖A′‖ < a`, `‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C e^{δ r₀} ‖A′‖
ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`, `r₀ = 2 (d + 1) L + d`. The proof of the (0.4) statement, with the
kernel `hC′` of `IsLayeredLinkAveraging.norm_fderiv_sub_apply_le_of_towerCone`. -/
theorem norm_fderiv_linearizingMap_single_le_of_rate [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (o : List ι)
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
      retainedBonds L N K Ω j → A}
    {ρT C ρc M η B₀ δ₀ δ g a : ℝ}
    (hT : IsLayeredLinkAveraging Φ ρT C) (hC : 0 ≤ C)
    (hch : IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η)
    (hloc : ∀ (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ¬ ((towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0)
    (hB₀ : 0 ≤ B₀) (hδ : 0 ≤ δ) (hg : 0 < g)
    (hker : ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
      (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
      ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
        B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω x)
            (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (hϱ1 : 1 < ϱ) (hϱ' : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (hϱR : 2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L ≤ ϱ)
    (hθ : Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g))
    (hθg : Real.log L / (ϱ - 1) ≤ g / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1))
    (ha1 : a ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))
    (ha2 : 2 * (24 * M / ρc ^ 2) * η * a ≤ 1) (ha3 : 2 * a ≤ ρT) (ha4 : 2 * a ≤ ρc)
    (ha5 : 2 * Fintype.card ι * L * C * (2 * a) *
        Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) ≤ 1 / 2)
    {A' : ScaledSup (layerCurlScaling A L K N Ω)} (hA' : ‖A'‖ < a)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ‖fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o))
        A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
          Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
        Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
          (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S =
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4)))) := ⟨_, rfl⟩
  rw [← hS] at ha5
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = 2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι :=
    ⟨_, rfl⟩
  rw [← hr₀] at ha5 ⊢
  set H := towerFlatVariationalH A L K N Ω o with hHdef
  set D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H with hDdef
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hM : 0 ≤ M := (norm_nonneg _).trans (hch.norm_le 0 (mem_ball_self hch.pos))
  have hη : 0 ≤ η := (norm_nonneg _).trans hch.norm_H_le
  have hK0 : 0 ≤ 24 * M / ρc ^ 2 := by have := hch.pos; positivity
  obtain ⟨hDan, hDB⟩ := hch.linearizingMap_spec
  have hDan' : AnalyticOnNhd ℂ D
      (ball 0 (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))) := hDan
  have hA'b : A' ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))) :=
    mem_ball_zero_iff.2 (hA'.trans_le ha1)
  have hDle : ‖D A'‖ ≤ 2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2 := (hDB A' hA'b).2.1
  -- the point `z = A′ − H D(A′)` of the derivative of the chart
  have hz : ‖A' - H (D A')‖ ≤ 2 * ‖A'‖ := by
    have h1 := norm_sub_le A' (H (D A'))
    have h2 := H.le_opNorm (D A')
    have h3 : ‖H‖ * ‖D A'‖ ≤ η * (2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2) :=
      mul_le_mul hch.norm_H_le hDle (norm_nonneg _) hη
    have hA0 := norm_nonneg A'
    have h4 : 2 * (24 * M / ρc ^ 2) * η * ‖A'‖ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hA'.le (by positivity)) ha2
    have h5 : η * (2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2) ≤ ‖A'‖ := by nlinarith
    linarith
  have hza : ‖A' - H (D A')‖ ≤ 2 * a := hz.trans (by linarith)
  have hzT : A' - H (D A') ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρT :=
    mem_ball_zero_iff.2 (by linarith)
  have hzc : A' - H (D A') ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρc :=
    mem_ball_zero_iff.2 (by linarith)
  have hΦz : DifferentiableAt ℂ Φ (A' - H (D A')) :=
    (hch.analyticOnNhd _ hzc).differentiableAt
  -- the fixed-point identity (49) for the nonlinear part
  have hfix : ∀ B ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))),
      D B = (fun Z ↦ Φ Z - fderiv ℂ Φ 0 Z) (B - H (D B)) := by
    intro B hB
    have h1 : Φ (B - H (D B)) = fderiv ℂ Φ 0 B := (hDB B hB).1
    change _ = Φ (B - H (D B)) - fderiv ℂ Φ 0 (B - H (D B))
    rw [h1, map_sub, hch.fderiv_apply_H, sub_sub_cancel]
  -- coordinates
  obtain ⟨e₁, he₁, he₁'⟩ := exists_layerRescale A (L := L) (N := N) (K := K) Ω
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ≃L[ℂ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A),
      (∀ X, e₂ X = fun j b ↦ X ⟨j, b⟩) ∧ ∀ Y p, e₂.symm Y p = Y p.1 p.2 :=
    ⟨(LinearEquiv.piCurry ℂ fun (j : Fin (K + 1)) (_ : retainedBonds L N K Ω j) ↦
      A).toContinuousLinearEquiv, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  -- the weights of the averaging
  obtain ⟨q, hq⟩ : ∃ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ, ∀ p l, q p l =
        if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          (towerIndex L N K p.1 l.site = p.2.1.site ∨
            towerIndex L N K p.1 l.site = p.2.1.site + Pi.single p.2.1.dir 1) ∧
          (towerIndex L N K p.1 (l.site + Pi.single l.dir 1) = p.2.1.site ∨
            towerIndex L N K p.1 (l.site + Pi.single l.dir 1) =
              p.2.1.site + Pi.single p.2.1.dir 1)) then
          (2 * Fintype.card ι * (L : ℝ) ^ ((K - (p.1 : ℕ)) * Fintype.card ι))⁻¹
        else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hq0 : ∀ p l, 0 ≤ q p l := fun p l ↦ by
    rw [hq]
    split_ifs
    · positivity
    · exact le_rfl
  have hq1 : ∀ p, ∑ l, q p l ≤ 1 := fun p ↦ by
    simp only [hq]
    refine sum_ite_inv_le_one _ (by positivity) ?_
    rw [filter_mem_eq_inter, univ_inter]
    exact card_filter_towerCone_le p.1.is_le p.2.1
  have hqr : ∀ p l, q p l ≠ 0 →
      Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω l.site) ≤ r₀ := by
    intro p l hql
    rw [hq] at hql
    have hl : l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        (towerIndex L N K p.1 l.site = p.2.1.site ∨
            towerIndex L N K p.1 l.site = p.2.1.site + Pi.single p.2.1.dir 1) ∧
          (towerIndex L N K p.1 (l.site + Pi.single l.dir 1) = p.2.1.site ∨
            towerIndex L N K p.1 (l.site + Pi.single l.dir 1) =
              p.2.1.site + Pi.single p.2.1.dir 1)) := by
      by_contra h
      exact hql (ite_eq_right h)
    rw [mem_filter] at hl
    rw [hr₀]
    exact layerDist_anchor_layerCorner_le_of_mem_cone hΩ hϱR p.1 p.2 hl.2.1
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hq₀ : ∀ p, q p l ≤ (2 * Fintype.card ι * Multiscale.layerScale L K Ω l.site ^
      Fintype.card ι)⁻¹ := by
    intro p
    rw [hq]
    split_ifs with hl
    · rw [mem_filter] at hl
      have h1 := layerScale_le_of_mem_retainedBonds_cone hΩ p.1 p.2 hl.2.1
      refine inv_anti₀ (by positivity) ?_
      rw [pow_mul]
      gcongr
    · positivity
  have hC' : ∀ (v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ‖e₂.symm (fderiv ℂ (fun Z ↦ Φ Z - fderiv ℂ Φ 0 Z) (A' - H (D A')) (e₁ v)) p‖ ≤
        2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ * ∑ l, q p l * ‖v l‖ := by
    intro v p
    have hCd : fderiv ℂ (fun Z ↦ Φ Z - fderiv ℂ Φ 0 Z) (A' - H (D A')) =
        fderiv ℂ Φ (A' - H (D A')) - fderiv ℂ Φ 0 := by
      rw [fderiv_fun_sub hΦz (fderiv ℂ Φ 0).differentiableAt, ContinuousLinearMap.fderiv]
    rw [he₂.2, hCd, he₁]
    simp only [hq]
    exact hT.norm_fderiv_sub_apply_le_of_towerCone hΩ hϱ' hC hloc hzT v p.1 p.2
  have hh : ∀ (X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖e₁.symm (H (e₂ X)) l‖ ≤
        B₀ * L * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          Real.exp (-((δ + g) * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) * ‖X p‖ := by
    intro X l
    rw [he₁', he₂.1]
    exact norm_layerScale_smul_towerFlatVariationalH_le_of_rate hΩ hϱ1 o hB₀ hθ hker X l
  have hSsum : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-((δ + g - δ) * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ)
          K Ω (Multiscale.layerCorner L K Ω l.site)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) ≤ S := by
    intro l
    rw [hS, add_sub_cancel_left]
    exact sum_exp_neg_layerDist_retainedAnchor_le hΩ hϱ1 hg hθg hcond l.site
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
      (a := g / 2 / 4) (by linarith)
    have h2 : 0 ≤ 1 + 2 / (g / 2) := by
      have : 0 < g / 2 := by linarith
      positivity
    positivity
  have hγ : 0 ≤ 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ := by positivity
  have hsmall : 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ * Real.exp (δ * r₀) *
      (B₀ * L * S) ≤ 1 / 2 := by
    refine le_trans ?_ ha5
    have hE : 0 ≤ Real.exp (δ * r₀) * (B₀ * L * S) := by positivity
    have h1 : 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ ≤
        2 * Fintype.card ι * L * C * (2 * a) :=
      mul_le_mul_of_nonneg_left hza (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hE
    linarith [h2]
  have htri : ∀ x y z : ι → ZMod (towerSize L N K),
      Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω x z ≤
        Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω x y +
          Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω y z :=
    fun x y z ↦ Multiscale.layerDist_triangle Multiscale.torus_connected hL0.le x y z
  have key := norm_fderiv_linearizingChange_single_apply_le_of_equiv (𝕜 := ℂ)
    (dP := Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω)
    (posF := fun l ↦ Multiscale.layerCorner L K Ω l.site)
    (posB := fun p ↦ (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))
    e₁ e₂ H (C := fun Z ↦ Φ Z - fderiv ℂ Φ 0 Z) (D := D) isOpen_ball hDan'.differentiableOn
    hfix hA'b (hΦz.sub (fderiv ℂ Φ 0).differentiableAt) htri
    hδ hγ (by positivity : 0 ≤ B₀ * L) hS0 (q := q) hq0 hq1 hqr
    hC' hh hSsum hsmall l hq₀ (((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • u) ⟨j, c⟩
  have hsingle : e₁ (Pi.single l (((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • u)) =
      ScaledSup.ofFun _ (Pi.single l u) := by
    rw [he₁]
    congr 1
    funext l'
    by_cases h : l' = l
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hℓ.ne', Complex.ofReal_one, one_smul]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, smul_zero]
  rw [hsingle, he₂.2] at key
  have hnu : ‖(((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • u)‖ =
      Multiscale.layerScale L K Ω l.site * ‖u‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
  rw [hnu] at key
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = Real.exp (-(δ *
      Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω l.site))) := ⟨_, rfl⟩
  have key' : ‖fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      2 * (2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ * Real.exp (δ * r₀) *
        (2 * Fintype.card ι * Multiscale.layerScale L K Ω l.site ^ Fintype.card ι)⁻¹ *
        (Multiscale.layerScale L K Ω l.site * ‖u‖)) * X₀ := by
    rw [hX₀]
    exact key
  rw [← hX₀]
  refine key'.trans ?_
  have hE1 := Real.exp_pos (δ * r₀)
  have hX0 : 0 < X₀ := by rw [hX₀]; exact Real.exp_pos _
  have hu := norm_nonneg u
  have hℓd : 0 < Multiscale.layerScale L K Ω l.site ^ Fintype.card ι := pow_pos hℓ _
  have h1 : 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ ≤
      2 * Fintype.card ι * L * C * (2 * ‖A'‖) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  have hw : 0 ≤ Real.exp (δ * r₀) *
      (2 * Fintype.card ι * Multiscale.layerScale L K Ω l.site ^ Fintype.card ι)⁻¹ *
      (Multiscale.layerScale L K Ω l.site * ‖u‖) := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hw
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 zero_le_two) hX0.le
  refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
  field_simp
  try ring

/-- **CMP 102b (73) at the (0.4) chart on one tower at a rate, as an instance of (73) for every
chart** (at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed; a REDUCTION to T2 at (0.4) (premise `IsLayeredLinkAveraging`: CERTIFIED WITH LABEL by review
RV122 as a premise only together with T1), T1 at (0.4) and (161), as the present statement): the
statement of `norm_fderiv_towerFlatLinearizingMap_single_le_of_rate`, re-derived from
`norm_fderiv_linearizingMap_single_le_of_rate` with the locality
`fderiv_structureNewCoordC_single_apply_eq_zero` (the guard `2 (R + 1) ≤ L N` is used there). -/
theorem norm_fderiv_towerFlatLinearizingMap_single_le_of_rate_via_isLayeredChart [Nonempty ι]
    [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hN : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N) (o : List ι)
    {ρT C ρc M η B₀ δ₀ δ g a : ℝ}
    (hT : IsLayeredLinkAveraging
      (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρT C) (hC : 0 ≤ C)
    (hch : IsLayeredChart
      (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) (ScaledSup.toFun Z))
      (towerFlatVariationalH A L K N Ω o) ρc M η)
    (hB₀ : 0 ≤ B₀) (hδ : 0 ≤ δ) (hg : 0 < g)
    (hker : ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
      (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
      ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
        B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω x)
            (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (hϱ1 : 1 < ϱ) (hϱ' : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (hϱR : 2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L ≤ ϱ)
    (hθ : Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g))
    (hθg : Real.log L / (ϱ - 1) ≤ g / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1))
    (ha1 : a ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))
    (ha2 : 2 * (24 * M / ρc ^ 2) * η * a ≤ 1) (ha3 : 2 * a ≤ ρT) (ha4 : 2 * a ≤ ρc)
    (ha5 : 2 * Fintype.card ι * L * C * (2 * a) *
        Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) ≤ 1 / 2)
    {A' : ScaledSup (layerCurlScaling A L K N Ω)} (hA' : ‖A'‖ < a)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ‖fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
          Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
        Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
          (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  exact norm_fderiv_linearizingMap_single_le_of_rate hL hΩ o hT hC hch
    (fun z j c l u hl ↦ fderiv_structureNewCoordC_single_apply_eq_zero hL Ω hN z j c l u hl)
    hB₀ hδ hg hker hϱ1 hϱ' hϱR hθ hθg hcond ha1 ha2 ha3 ha4 ha5 hA' l u j c

end Rate

/-- **The counted form of CMP 102b (73) at every step with the bundle** (Proposition 3, C.md:205; at
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). WEAKER
THAN THE PRINT IN THE CONSTANTS: `a`, `K₄`, `ϱ₀` depend on `d`, `L ≥ 2`, `δ`, the constants of
(161), the bundle constants `(rS, BS)` and the algebra `A` (through T1 and T2 for a variable step;
S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L only"). A REDUCTION
to the kernel bound (161) of the flat `H` at `(B₀, δ₀, ϱH)`, premise `hH`,
as `exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel` (whose statement this is for
every step in place of the (0.4) chart): for every rate `δ ∈ (0, δ₀)` there are `a > 0`, `K₄ ≥ 0`
and `ϱ₀` such that for every normalised step `S` with `IsStepChart L M₀ S rS BS` (every `M₀`), every
tower `M₀ ≤ N` (no guard `2 (R + 1) ≤ L N`), every depth, every domain sequence with `ϱ ≥ ϱ₀`,
every complete axial order and every `A′` of the layered ball of radius `a`, with `Φ` the retained
rows of the composite of `S` and `D = linearizingMap (Φ - Φ′(0)) H`,
`‖D′(A′) (δ_l u) (j, c)‖ ≤ K₄ ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`,
`K₄ = 4 L C e^{δ (2 (d + 1) L + d)}`,
`C` the constant of T2 for a variable step. The three chart properties are discharged by
`isLayeredChart_towerStepUnits_of_le`, `isLayeredLinkAveraging_towerStepUnits` and
`IsStepChart.fderiv_chart_towerStepUnits_single_apply_eq_zero`. A member of `IsBlockAverage`
enters through the step of `IsBlockAverage.exists_isStepChart` (LABEL 6). -/
theorem exists_norm_fderiv_linearizingMap_single_le_of_kernel_towerStepUnits [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) {rS BS : ℝ} (hrS : 0 < rS) (hBS : 0 ≤ BS)
    {B₀ δ₀ ϱH : ℝ} (hB₀ : 0 ≤ B₀)
    (hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {δ : ℝ} (hδ : 0 < δ) (hδδ₀ : δ < δ₀) :
    ∃ a > 0, ∃ K₄ ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S rS BS → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ Φ : ScaledSup (layerCurlScaling A L K N Ω) →
            (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          Φ = (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
              (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ A
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
          ‖fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
              (towerFlatVariationalH A L K N Ω o)) A'
              (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
            K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨ρT, hρT, C, hC, ϱT, HT⟩ :=
    isLayeredLinkAveraging_towerStepUnits (ι := ι) (A := A) hL hrS hBS
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ :=
    isLayeredChart_towerStepUnits_of_le (ι := ι) A L hL hrS hBS
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (δ₀ - δ) / 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S =
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4)))) :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
      (a := g / 2 / 4) (by linarith)
    have h2 : 0 ≤ 1 + 2 / (g / 2) := by
      have : 0 < g / 2 := by linarith
      positivity
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 24 * M / ρc ^ 2 := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Fintype.card ι * L * C * E * (B₀ * L * S) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min (min (min (ρc / 8) (1 / (4 * Kc * η + 1)))
      (1 / (2 * Kc * η + 1))) (min (min ρT ρc / 2) (1 / (8 * X + 1))) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    refine lt_min (lt_min (lt_min (by linarith) (by positivity)) (by positivity))
      (lt_min (by have := lt_min hρT hρc; linarith) (by positivity))
  have ha1 : a ≤ min (ρc / 8) (1 / (4 * Kc * η + 1)) := by
    rw [ha]; exact (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : 2 * Kc * η * a ≤ 1 := by
    have h : a ≤ 1 / (2 * Kc * η + 1) := by
      rw [ha]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hp : 0 ≤ 2 * Kc * η := by positivity
    have h' := mul_le_mul_of_nonneg_left h hp
    have h'' : 2 * Kc * η * (1 / (2 * Kc * η + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  have ha34 : 2 * a ≤ min ρT ρc := by
    have h : a ≤ min ρT ρc / 2 := by
      rw [ha]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have ha5 : 2 * Fintype.card ι * L * C * (2 * a) * E * (B₀ * L * S) ≤ 1 / 2 := by
    have h : a ≤ 1 / (8 * X + 1) := by
      rw [ha]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h' : 4 * X * a ≤ 4 * X * (1 / (8 * X + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
    have h'' : 4 * X * (1 / (8 * X + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have e : 2 * Fintype.card ι * L * C * (2 * a) * E * (B₀ * L * S) = 4 * X * a := by
      rw [hX]; ring
    linarith
  refine ⟨a, ha0, 4 * L * C * E, by positivity,
    max (max (max ϱT ϱc) (max ϱH (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L)))
      (max (max (2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L) 2)
        (max (1 + 2 * Real.log L / g) (1 + 32 * Fintype.card ι * Real.log L / g))),
    fun M₀ St hSt ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ A' hA' l u j c ↦ ?_⟩
  subst hΦ
  have hϱT : ϱT ≤ ϱ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hϱ
  have hϱc : ϱc ≤ ϱ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hϱ
  have hϱH : ϱH ≤ ϱ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hϱ
  have hϱ' : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hϱ
  have hϱR : 2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hϱ
  have hϱa : 1 + 2 * Real.log L / g ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱb : 1 + 32 * Fintype.card ι * Real.log L / g ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱ1 : 1 < ϱ := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hθg : Real.log L / (ϱ - 1) ≤ g / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h := (le_sub_iff_add_le'.2 hϱa)
    rw [div_le_iff₀ hg0] at h
    nlinarith
  have hθ : Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) := by
    have e : δ₀ - (δ + g) = g := by rw [hg]; ring
    rw [e]
    linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) := by
    have h := (le_sub_iff_add_le'.2 hϱb)
    rw [div_le_iff₀ hg0] at h
    nlinarith
  have hch := Hc M₀ St hSt ϱ hϱc N K Mc Ω hΩ hN o ho ho'
  have hT := HT M₀ St hSt ϱ hϱT N K Mc Ω hΩ hN
  rw [hKc] at ha1 ha2
  rw [hE] at ha5
  rw [hS] at ha5
  rw [hE]
  exact norm_fderiv_linearizingMap_single_le_of_rate hL hΩ o hT hC hch
    (fun z j c l u hl ↦ hSt.fderiv_chart_towerStepUnits_single_apply_eq_zero hN Ω z j c l u hl)
    hB₀ hδ.le hg0
    (hH ϱ hϱH N K Mc Ω hΩ o ho ho') hϱ1 hϱ' hϱR hθ hθg hcond ha1 (by linarith)
    (ha34.trans (min_le_left _ _)) (ha34.trans (min_le_right _ _)) ha5 hA' l u j c

end LatticeGauge
