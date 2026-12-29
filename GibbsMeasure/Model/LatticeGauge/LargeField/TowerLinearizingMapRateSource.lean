/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapRateChart

/-!
# CMP 102b (73) for every chart and every source `H` with a kernel bound

T. Bałaban, CMP 102 (1985) 277, (73) (Proposition 3, PDF p. 289): the derivative of the
linearising map `D = linearizingMap (Φ - Φ′(0)) H` in the direction of one fine link, here for
every chart `Φ` of the retained rows and EVERY source `H` (CMP 102b (45)–(46): `Φ′(0) H = 1`,
`‖H‖ ≤ η`) whose kernel decays exponentially. NO BACKGROUND IS FIXED in these statements: the
flat statement `norm_fderiv_linearizingMap_single_le_of_rate` is the case of the flat `H`
(`towerFlatVariationalH`); the form at a background `U₀` with the plaquette bound (52) is the
case of the chart and the source at `U₀`, and needs T1, T2, the locality and the kernel bound
there, none of which is stated here.

WEAKER THAN THE PRINT, said first (as in the flat statement): one tower, the chart constants
bound after it (no uniformity in `N`, `K`, `Ω`); the rate `δ` and the gap `g` with
`log L / (ϱ - 1) ≤ δ₀ - (δ + g)` in the place of the print's `½ δ₀`; the bound
`4 L C e^{δ r₀} ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖` in the place of
`O(1) C₃ ε₃ (Lʲη)^{-d+1} e^{-½ δ₀ d(c₋, y)}`, with the chart constants `C`, `ρT`, `ρc`, `M`, `η`
left free.

* `norm_layerScale_smul_toFun_le_of_rate_of_entry` — the kernel bound of `H` in layered units at
  a rate `δ₁` from the bound of its entries at a rate `δ₀ ≥ δ₁ + log L / (ϱ - 1)`, for every `H`;
* `norm_fderiv_linearizingMap_single_le_of_rate_of_source` — (73) for every chart and every `H`,
  a REDUCTION to T1, T2, the locality and the kernel bound of `H` in layered units;
* `norm_fderiv_linearizingMap_single_le_of_rate_of_entry` — the same with the bound of the
  entries of `H` (the two statements above composed).
-/

@[expose] public section

open Complex Metric Finset NormedSpace Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Rate

variable {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The kernel bound of a source `H` in layered units, from the bound of its entries** (for
every `H`; no background is fixed; the case of the flat `H` is
`norm_layerScale_smul_towerFlatVariationalH_le_of_rate`). For a domain sequence with `ϱ > 1` and
`log L / (ϱ - 1) ≤ δ₀ - δ₁`: if every entry of `H` (the value at a fine link `l` of `H` applied to
the datum `w` on one retained row `p = (j, c)`) is at most `B₀ e^{-δ₀ D(l̄, p₋)} (L^{K-j})⁻¹ ‖w‖`
(`l̄` the layer corner of `l`, `p₋` the anchor of `p`, `D` the layered distance), then
`ℓ(l) ‖H X (l)‖ ≤ B₀ L Σ_p e^{-δ₁ D(l̄, p₋)} ‖X p‖`: `H X` is the sum of its entries, and
`ℓ(l) ≤ L L^{K-j} e^{θ D}`, `θ = log L / (ϱ - 1)` (`Multiscale.layerScale_le_mul_exp_layerDist`).
At the flat `H` the entries are `(L^{K-j})^d` times the matrix entries of
`Multiscale.flatVariationalH` (`towerFlatVariationalH_apply`); their bound from the premise `hker`
of the flat statement is not stated here. -/
theorem norm_layerScale_smul_toFun_le_of_rate_of_entry (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ1 : 1 < ϱ)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω))
    {B₀ δ₀ δ₁ : ℝ} (hB₀ : 0 ≤ B₀) (hθ : Real.log L / (ϱ - 1) ≤ δ₀ - δ₁)
    (hker : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖ScaledSup.toFun (H fun j b ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
        B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω l.site)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖)
    (X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ‖((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun (H fun j b ↦ X ⟨j, b⟩) l‖ ≤
      B₀ * L * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) * ‖X p‖ := by
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hℓ0 : 0 ≤ Multiscale.layerScale L K Ω l.site :=
    (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le
  have hF : ∀ (s : Finset (Σ j : Fin (K + 1), retainedBonds L N K Ω j))
      (f : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) →
        ScaledSup (layerCurlScaling A L K N Ω)),
      ScaledSup.toFun (∑ p ∈ s, f p) l = ∑ p ∈ s, ScaledSup.toFun (f p) l := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, ScaledSup.toFun_zero, Pi.zero_apply]
    | cons a s _ ih => simp only [Finset.sum_cons, ScaledSup.toFun_add, Pi.add_apply, ih]
  have hX : (fun j b ↦ X ⟨j, b⟩ : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) =
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), fun j b ↦
        (Pi.single p (X p) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩ := by
    funext j b
    have h := congrFun (Finset.univ_sum_single X) ⟨j, b⟩
    simp only [Finset.sum_apply] at h ⊢
    exact h.symm
  have hsum : ScaledSup.toFun (H fun j b ↦ X ⟨j, b⟩) l =
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ScaledSup.toFun (H fun j b ↦
        (Pi.single p (X p) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l := by
    rw [hX, map_sum]
    exact hF _ _
  rw [hsum, norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ0]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hℓ0).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
      (Multiscale.layerCorner L K Ω l.site)
        (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
          towerCorner L N K p.1 p.2.1.site
        else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
          (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact Multiscale.layerDist_nonneg hL0.le _ _
  have hk := hker p (X p) l
  rw [← hD] at hk
  have hb := isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2
  have hla := Multiscale.layer_anchor_of_isLevelBond hgeom (Nat.sub_le K p.1) hb
  have hsa : Multiscale.layerScale L K Ω
    (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
      towerCorner L N K p.1 p.2.1.site
    else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
      (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) = (L : ℝ) ^ (K - (p.1 : ℕ)) := by
    rw [Multiscale.layerScale, hla.1]
  have hr := Multiscale.layerScale_le_mul_exp_layerDist hgeom.one_le hϱ1 hgeom.nested hsep
      (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
        towerCorner L N K p.1 p.2.1.site
      else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
        (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) (Multiscale.layerCorner L K Ω l.site)
  rw [Multiscale.layerScale_layerCorner hgeom, hsa, Multiscale.layerDist_comm hL0.le, ← hD] at hr
  have hm : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos hL0 _
  have hexp : Real.exp (Real.log L / (ϱ - 1) * D) * Real.exp (-(δ₀ * D)) ≤
      Real.exp (-(δ₁ * D)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hθ hD0
    rw [sub_mul] at this
    linarith
  have hXn := norm_nonneg (X p)
  have hE := Real.exp_pos (Real.log L / (ϱ - 1) * D)
  have hE' := Real.exp_pos (-(δ₀ * D))
  rw [← hD]
  calc Multiscale.layerScale L K Ω l.site * ‖ScaledSup.toFun (H fun j b ↦
          (Pi.single p (X p) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖
      ≤ (L * (L : ℝ) ^ (K - (p.1 : ℕ)) * Real.exp (Real.log L / (ϱ - 1) * D)) *
          (B₀ * Real.exp (-(δ₀ * D)) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖X p‖) := by
        gcongr
    _ = B₀ * L * ((Real.exp (Real.log L / (ϱ - 1) * D) * Real.exp (-(δ₀ * D))) * ‖X p‖) := by
        field_simp
    _ ≤ B₀ * L * (Real.exp (-(δ₁ * D)) * ‖X p‖) := by
        gcongr

/-- **CMP 102b (73) on one tower at a rate `δ` and a gap `g`, for every chart and every source
`H`** (no background is fixed). A REDUCTION, premises named first: T2, premise `hT`
(`IsLayeredLinkAveraging Φ ρT C`, the link form of CMP 102b (72)); T1, premise `hch`
(`IsLayeredChart Φ H ρc M η`, CMP 102b (44)–(46): `Φ` holomorphic and bounded on the layered
ball, `Φ′(0) H = 1`, `‖H‖ ≤ η`); the locality of the rows on the cone of their link, premise
`hloc` (at every field); and the kernel bound of `H` in layered units at the rate `δ + g`,
premise `hH` (`ℓ(l) ‖H X (l)‖ ≤ B₀ L Σ_p e^{-(δ + g) D(l̄, p₋)} ‖X p‖`; from the bound of the
entries of `H` in `norm_layerScale_smul_toFun_le_of_rate_of_entry`). WEAKER THAN THE PRINT, said
first: one tower, the chart constants bound after it (no uniformity in `N`, `K`, `Ω`); the rate
`δ` and the gap `g` in the place of the print's `½ δ₀`; the bound below in the place of
`O(1) C₃ ε₃ (Lʲη)^{-d+1} e^{-½ δ₀ d(c₋, y)}`. The statement of
`norm_fderiv_linearizingMap_single_le_of_rate` with `H` a binder in the place of the flat `H`
(that statement is the case `H = towerFlatVariationalH`, with `hH` from
`norm_layerScale_smul_towerFlatVariationalH_le_of_rate`); the proof is its proof with `hH` in
the place of the flat kernel bound. Conclusion: for `δ ≥ 0`, `g > 0` with
`log L / (ϱ - 1) ≤ g / 2`, the counting condition at `g` and the smallness conditions on `a`,
for `‖A′‖ < a` and `D = linearizingMap (Φ - Φ′(0)) H`:
`‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C e^{δ r₀} ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`,
`r₀ = 2 (d + 1) L + d`. -/
theorem norm_fderiv_linearizingMap_single_le_of_rate_of_source [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
      retainedBonds L N K Ω j → A}
    {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω)}
    {ρT C ρc M η B₀ δ g a : ℝ}
    (hT : IsLayeredLinkAveraging Φ ρT C) (hC : 0 ≤ C)
    (hch : IsLayeredChart Φ H ρc M η)
    (hloc : ∀ (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ¬ ((towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0)
    (hB₀ : 0 ≤ B₀) (hδ : 0 ≤ δ) (hg : 0 < g)
    (hH : ∀ (X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) •
          ScaledSup.toFun (H fun j b ↦ X ⟨j, b⟩) l‖ ≤
        B₀ * L * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          Real.exp (-((δ + g) * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
              (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
                towerCorner L N K p.1 p.2.1.site
              else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
                (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) * ‖X p‖)
    (hϱ1 : 1 < ϱ) (hϱ' : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (hϱR : 2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L ≤ ϱ)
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
    ‖fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H)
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
    exact hH X l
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

/-- **CMP 102b (73) on one tower at a rate, for every chart and every source `H` whose entries
decay exponentially** (no background is fixed). A REDUCTION, premises named first: T2 `hT`, T1
`hch` and the locality `hloc`, as in `norm_fderiv_linearizingMap_single_le_of_rate_of_source`,
and the bound of the entries of `H`, premise `hker`: the value at a fine link `l` of `H` applied
to the datum `w` on one retained row `p = (j, c)` is at most `B₀ e^{-δ₀ D(l̄, p₋)} (L^{K-j})⁻¹ ‖w‖`,
with `log L / (ϱ - 1) ≤ δ₀ - (δ + g)`. WEAKER THAN THE PRINT, said first: as in that statement.
The statement of `norm_fderiv_linearizingMap_single_le_of_rate` with `H` a binder and the bound of
its entries in the place of the kernel bound `hker` of the flat matrix
`Multiscale.flatVariationalH`: `norm_layerScale_smul_toFun_le_of_rate_of_entry` at `δ₁ = δ + g`,
then `norm_fderiv_linearizingMap_single_le_of_rate_of_source`. -/
theorem norm_fderiv_linearizingMap_single_le_of_rate_of_entry [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
      retainedBonds L N K Ω j → A}
    {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω)}
    {ρT C ρc M η B₀ δ₀ δ g a : ℝ}
    (hT : IsLayeredLinkAveraging Φ ρT C) (hC : 0 ≤ C)
    (hch : IsLayeredChart Φ H ρc M η)
    (hloc : ∀ (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ¬ ((towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0)
    (hB₀ : 0 ≤ B₀) (hδ : 0 ≤ δ) (hg : 0 < g)
    (hker : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖ScaledSup.toFun (H fun j b ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
        B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω l.site)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖)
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
    ‖fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H)
        A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
          Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
        Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
          (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ :=
  norm_fderiv_linearizingMap_single_le_of_rate_of_source hL hΩ hT hC hch hloc hB₀ hδ hg
    (norm_layerScale_smul_toFun_le_of_rate_of_entry hΩ hϱ1 H hB₀ hθ hker) hϱ1 hϱ' hϱR hθg hcond
    ha1 ha2 ha3 ha4 ha5 hA' l u j c

end Rate

end LatticeGauge
