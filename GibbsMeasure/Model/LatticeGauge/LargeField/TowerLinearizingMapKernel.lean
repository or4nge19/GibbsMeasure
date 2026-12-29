/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredLinkKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLayeredChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatMinimizer
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChangeCoordinates
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormMixed

/-!
# The kernel of the derivative of the linearising map at `U₀ = 1`: CMP 102b (73)

T. Bałaban, CMP 102 (1985) 277, §C, (65)–(73), Proposition 3 ("its functional derivative
satisfies the bound (73)"): `|𝔇(A′; c, b)| ≤ O(1) C₃ ε₃ (L^j η)^{-d+1} e^{-(1/2) δ₀ d(c₋, y)}`,
`b ∈ B^j(y)`, `y ∈ Λ_j` — `j` the layer of the fine bond `b` (as (73) is used in (86)). At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. The rate proved
in this file is `δ₀ / 4`, WEAKER than the print's `½ δ₀`; the print's rate and every rate below
`δ₀`: `TowerLinearizingMapRate`.

The geometry of the rows of the tower against the multiscale distance:

* `layerScale_le_of_mem_retainedBonds_cone`: a fine site in the cells of the end points of a
  retained row of level `j` has layer at most `K - j` (the row is retained: its cells are not in
  `Ω_{K-j+1}`), so `ℓ ≤ L^{K-j}`: the weight `L^{-(K-j) d}` of the row is at most `ℓ^{-d}`.
* `layerDist_anchor_layerCorner_le_of_mem_cone`: those sites are within multiscale distance
  `2 (d + 1) L + d` of the anchor `c₋` of the row (the anchor of (161)).
* `norm_layerScale_smul_towerFlatVariationalH_le`: the source `H` in the layered units,
  `ℓ(l) |H X (l)|`, is a decaying kernel `B₀ L Σ_p e^{-(3/4) δ₀ D(l, p)} |X p|` (from the kernel
  bound (161) of the flat `H` and the scale ratio `ℓ ≤ L m e^{θ D}`).
* `sum_exp_neg_layerDist_retainedAnchor_le`: the rows have a uniform multiscale sum
  `Σ_p e^{-b D(x, p)} ≤ L C(d, L, b)` (the count (162) and the scale ratio).

These are the inputs `hqr`, `hq₀`, `hh`, `hS` of
`norm_fderiv_linearizingChange_single_apply_le_of_equiv` in the layered coordinates.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Geometry

variable {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The sites of the cone of a retained row have layer at most `K - j`**: if `x` lies in the
cell (level `j`) of an end point of a retained row `c` of level `j`, then
`ℓ(x) ≤ L^{K-j}` (the end points of a retained row are not inside `Ω_{K-j+1}`,
`mem_levelInnerSites_towerIndex_iff`). -/
theorem layerScale_le_of_mem_retainedBonds_cone (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K j x = c.1.site ∨
      towerIndex L N K j x = c.1.site + Pi.single c.1.dir 1) :
    Multiscale.layerScale L K Ω x ≤ (L : ℝ) ^ (K - (j : ℕ)) := by
  obtain ⟨-, hin₁, hin₂⟩ := mem_retainedBonds.1 c.2
  have hlay : Multiscale.layer K Ω x ≤ K - j := by
    by_contra hlt'
    have hlt := Nat.lt_of_not_le hlt'
    have hK := Multiscale.layer_le K Ω x
    have h1 : x ∈ Ω 1 := Multiscale.mem_of_le_layer (fun i _ hi ↦ hΩ.antitone i hi) le_rfl
      (by omega)
    have h0 : x ∈ Ω 0 := hΩ.antitone 0 (by omega) h1
    have hmem := (mem_levelInnerSites_towerIndex_iff hΩ j.is_le x).2 ⟨h0, hlt⟩
    rcases hx with h | h
    · rw [h] at hmem
      exact hin₁ hmem
    · rw [h] at hmem
      exact hin₂ hmem
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  rw [Multiscale.layerScale]
  exact pow_le_pow_right₀ hL1 hlay

/-- **The anchor of a retained row and the levels of its cells**: the anchor `c₋` of the level
bond of a retained row `c` of level `j` (the corner `y₀` of `c₋`, or `y₀ + L^{K-j} e_μ` when `y₀`
is not of layer `K - j`; FlatMinimizer:1680) lies in the cell of `c₋` or of `c₊`. -/
theorem towerIndex_anchor_eq_or (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) :
    towerIndex L N K j (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
        towerCorner L N K j c.1.site
      else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
        (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K))) = c.1.site ∨
    towerIndex L N K j (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
        towerCorner L N K j c.1.site
      else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
        (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K))) =
      c.1.site + Pi.single c.1.dir 1 := by
  split_ifs
  · exact Or.inl (towerIndex_towerCorner j.is_le _)
  · refine Or.inr ?_
    have h := towerCorner_add_nsmul_single (L := L) (N := N) (K := K) j.is_le c.1.site c.1.dir 1
    rw [one_smul, one_mul] at h
    rw [← h, towerIndex_towerCorner j.is_le]

/-- **The cone of a retained row is near its anchor in the multiscale distance**: for a domain
sequence with separation `4 (d + 1) L ≤ ϱ`, every fine site `x` in the cells of the end points of
a retained row `c` of level `j` has `D(anchor, x̄) ≤ 2 (d + 1) L + d`, `x̄` the layer corner of `x`
(torus distance `≤ 2 (d + 1) L^{K-j}` from the anchor, whose scale is `L^{K-j}`). -/
theorem layerDist_anchor_layerCorner_le_of_mem_cone [Nonempty ι]
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L ≤ ϱ) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K j x = c.1.site ∨
      towerIndex L N K j x = c.1.site + Pi.single c.1.dir 1) :
    Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
          towerCorner L N K j c.1.site
        else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
          (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω x) ≤
      2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι := by
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hb := isLevelBond_towerCorner_of_mem_retainedBonds hΩ c.2
  have hla := Multiscale.layer_anchor_of_isLevelBond hgeom (Nat.sub_le K j) hb
  have hca := Multiscale.layerCorner_anchor_of_isLevelBond hgeom (Nat.sub_le K j) hb
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hy₀ := towerIndex_towerCorner (L := L) (N := N) (K := K) j.is_le c.1.site
  have h1 := torusDist_le_of_towerIndex_eq_or j.is_le c.1 hy₀ (towerIndex_anchor_eq_or j c)
  have h2 := torusDist_le_of_towerIndex_eq_or j.is_le c.1 hy₀ hx
  have hsa : Multiscale.layerScale L K Ω
      (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
          towerCorner L N K j c.1.site
        else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
          (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K))) = (L : ℝ) ^ (K - (j : ℕ)) := by
    rw [Multiscale.layerScale, hla.1]
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hz : torusDist
      (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
          towerCorner L N K j c.1.site
        else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
          (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K))) x ≤
      2 * ((Fintype.card ι : ℝ) + 1) * Multiscale.layerScale L K Ω
        (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
          towerCorner L N K j c.1.site
        else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
          (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K))) := by
    rw [hsa]
    have ht := torusDist_triangle
      (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
          towerCorner L N K j c.1.site
        else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
          (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
      (towerCorner L N K j c.1.site) x
    rw [torusDist_comm (towerCorner L N K j c.1.site) x] at ht
    nlinarith
  have hR : (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1) := by positivity
  have key := (Multiscale.layerDist_le_add_and_infLayerDist_le_add_of_torusDist_le hgeom hsep hR
    hϱ hca hz).1 (Multiscale.layerCorner L K Ω x)
  rw [Multiscale.layerDist_self hL0, zero_add] at key
  rw [Multiscale.layerDist_comm hL0]
  exact key

/-- **The source `H` in layered units is a decaying kernel** (CMP 102b (161), C.md:13 at `U = 1`;
a REDUCTION to the kernel bound (161) of the flat `H`, `Multiscale.exists_norm_flatVariationalH_le`,
whose conclusion is the premise `hker`): for a domain sequence with `ϱ > 1` and
`log L / (ϱ - 1) ≤ δ₀ / 4`, `ℓ(l) ‖H X (l)‖ ≤ B₀ L Σ_p e^{-(3/4) δ₀ D(l̄, p₋)} ‖X p‖` over the
retained rows `p`, `l̄` the layer corner of `l` and `p₋` the anchor of `p`: the entry
`m_p^d H(l, p) ≤ B₀ m_p⁻¹ e^{-δ₀ D}` meets `ℓ(l) ≤ L m_p e^{θ D}`
(`Multiscale.layerScale_le_mul_exp_layerDist`). -/
theorem norm_layerScale_smul_towerFlatVariationalH_le [Nonempty ι] [FiniteDimensional ℂ A]
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ1 : 1 < ϱ) (o : List ι) {B₀ δ₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hθ : Real.log L / (ϱ - 1) ≤ δ₀ / 4)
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
    (X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ‖((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) •
        ScaledSup.toFun (towerFlatVariationalH A L K N Ω o fun j b ↦ X ⟨j, b⟩) l‖ ≤
      B₀ * L * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-(3 / 4 * δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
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
  obtain ⟨g, hg⟩ : ∃ g : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℂ, ∀ p, g p =
      ((L : ℂ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * Multiscale.flatVariationalH Unit o L K Ω
        ⟨((l.site, l.dir), ()), Or.inl (mem_univ _)⟩ (retainedLevelBond hΩ p.1 p.2, ()) :=
    ⟨_, fun _ ↦ rfl⟩
  have hsum : ScaledSup.toFun (towerFlatVariationalH A L K N Ω o fun j b ↦ X ⟨j, b⟩) l =
      ∑ p, g p • X p := by
    rw [towerFlatVariationalH_apply hΩ o, Fintype.sum_sigma]
    simp only [hg]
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
  have hk := hker l.site l.dir (retainedLevelBond hΩ p.1 p.2)
  change ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((l.site, l.dir), ()), Or.inl (mem_univ _)⟩
      (retainedLevelBond hΩ p.1 p.2, ())‖ ≤
    B₀ * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ *
      Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (Multiscale.layerCorner L K Ω l.site)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ at hk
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
  have hgn : ‖g p‖ = ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι *
      ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((l.site, l.dir), ()), Or.inl (mem_univ _)⟩
        (retainedLevelBond hΩ p.1 p.2, ())‖ := by
    rw [hg, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  have hg1 : ‖g p‖ ≤ B₀ * Real.exp (-(δ₀ * D)) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := by
    rw [hgn]
    have hmd : (0 : ℝ) < ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι := pow_pos hm _
    calc ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * ‖Multiscale.flatVariationalH Unit o L K Ω
          ⟨((l.site, l.dir), ()), Or.inl (mem_univ _)⟩ (retainedLevelBond hΩ p.1 p.2, ())‖
        ≤ ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι *
          (B₀ * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ * Real.exp (-(δ₀ * D)) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) := mul_le_mul_of_nonneg_left hk hmd.le
      _ = B₀ * Real.exp (-(δ₀ * D)) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := by
        field_simp
  have hexp : Real.exp (Real.log L / (ϱ - 1) * D) * Real.exp (-(δ₀ * D)) ≤
      Real.exp (-(3 / 4 * δ₀ * D)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hθ hD0
    linarith
  have hX := norm_nonneg (X p)
  have hE := Real.exp_pos (Real.log L / (ϱ - 1) * D)
  have hE' := Real.exp_pos (-(δ₀ * D))
  rw [norm_smul, ← hD]
  calc Multiscale.layerScale L K Ω l.site * (‖g p‖ * ‖X p‖)
      ≤ (L * (L : ℝ) ^ (K - (p.1 : ℕ)) * Real.exp (Real.log L / (ϱ - 1) * D)) *
          ((B₀ * Real.exp (-(δ₀ * D)) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) * ‖X p‖) := by
        gcongr
    _ = B₀ * L * ((Real.exp (Real.log L / (ϱ - 1) * D) * Real.exp (-(δ₀ * D))) * ‖X p‖) := by
        field_simp
    _ ≤ B₀ * L * (Real.exp (-(3 / 4 * δ₀ * D)) * ‖X p‖) := by
        gcongr

/-- **A uniform multiscale sum over the retained rows** (the count (162) of CMP 102b F.md:129 with
the scale ratio): for a domain sequence with `ϱ > 1`, `b > 0`, `log L / (ϱ - 1) ≤ b / 2` and the
counting condition of `Multiscale.sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale` at `b / 2`,
`Σ_p e^{-b D(x̄, p₋)} ≤ L · 2 d L (1 + 2 / (b / 2)) C(d, L, b / 8)` for every fine site `x`,
uniformly in the volume, the depth and the domains (distinct rows have distinct level bonds,
`retainedLevelBond_injective`). -/
theorem sum_exp_neg_layerDist_retainedAnchor_le [Nonempty ι] (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ1 : 1 < ϱ) {b : ℝ} (hb : 0 < b) (hθ : Real.log L / (ϱ - 1) ≤ b / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ b / 2 / 4 / 2 * (ϱ - 1))
    (x : ι → ZMod (towerSize L N K)) :
    ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-(b * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω x)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) ≤
      L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4))) := by
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) x
  have hcount := Multiscale.sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale hgeom hϱ1 hsep
    (by positivity : (0 : ℝ) < b / 2) hcond x
  obtain ⟨f, hf⟩ : ∃ f : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω →
      ℝ, ∀ c, f c = ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
        ((Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω (Multiscale.layerCorner L K Ω x)
          (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
              (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) + 1) *
        Real.exp (-(b / 2 * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω x)
          (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
              (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K)))))) := ⟨_, fun _ ↦ rfl⟩
  have hf0 : ∀ c, 0 ≤ f c := fun c ↦ by
    rw [hf]
    have := Multiscale.layerDist_nonneg (G := 𝕋 (towerSize L N K)) (k := K) (Ω := Ω) hL0.le
      (Multiscale.layerCorner L K Ω x)
      (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K)))
    positivity
  have hcount' : ∑ c, f c ≤ (Multiscale.layerScale L K Ω x)⁻¹ *
      (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4))) := by
    simp only [hf]
    exact hcount
  -- each row: the scale ratio
  have hterm : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      Real.exp (-(b * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (Multiscale.layerCorner L K Ω x)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) ≤
      L * Multiscale.layerScale L K Ω x * f (retainedLevelBond hΩ p.1 p.2) := by
    intro p
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (Multiscale.layerCorner L K Ω x)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by rw [hD]; exact Multiscale.layerDist_nonneg hL0.le _ _
    have hfp : f (retainedLevelBond hΩ p.1 p.2) =
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ((D + 1) * Real.exp (-(b / 2 * D))) := by
      rw [hf, hD]
      rfl
    have hb' := isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2
    have hla := Multiscale.layer_anchor_of_isLevelBond hgeom (Nat.sub_le K p.1) hb'
    have hsa : Multiscale.layerScale L K Ω
      (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
        towerCorner L N K p.1 p.2.1.site
      else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
        (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) = (L : ℝ) ^ (K - (p.1 : ℕ)) := by
      rw [Multiscale.layerScale, hla.1]
    have hr := Multiscale.layerScale_le_mul_exp_layerDist hgeom.one_le hϱ1 hgeom.nested hsep
      (Multiscale.layerCorner L K Ω x)
        (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
          towerCorner L N K p.1 p.2.1.site
        else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
          (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))
    rw [Multiscale.layerScale_layerCorner hgeom, hsa, ← hD] at hr
    rw [hfp, ← hD]
    have hm : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos hL0 _
    have hexp : Real.exp (-(b * D)) * Real.exp (Real.log L / (ϱ - 1) * D) ≤
        Real.exp (-(b / 2 * D)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hθ hD0
      linarith
    have hE := Real.exp_pos (-(b * D))
    have h1 : Real.exp (-(b * D)) ≤ L * Multiscale.layerScale L K Ω x *
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * Real.exp (-(b / 2 * D)) := by
      have hq : 1 ≤ L * Multiscale.layerScale L K Ω x * Real.exp (Real.log L / (ϱ - 1) * D) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := by
        rw [le_mul_inv_iff₀ hm, one_mul]
        exact hr
      calc Real.exp (-(b * D)) ≤ Real.exp (-(b * D)) * (L * Multiscale.layerScale L K Ω x *
            Real.exp (Real.log L / (ϱ - 1) * D) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) :=
          le_mul_of_one_le_right hE.le hq
        _ = L * Multiscale.layerScale L K Ω x * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ *
            (Real.exp (-(b * D)) * Real.exp (Real.log L / (ϱ - 1) * D)) := by ring
        _ ≤ L * Multiscale.layerScale L K Ω x * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ *
            Real.exp (-(b / 2 * D)) := by gcongr
    refine h1.trans ?_
    have hE2 := Real.exp_pos (-(b / 2 * D))
    have : L * Multiscale.layerScale L K Ω x * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ *
        Real.exp (-(b / 2 * D)) ≤ L * Multiscale.layerScale L K Ω x *
          (((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ((D + 1) * Real.exp (-(b / 2 * D)))) := by
      have hpos : 0 ≤ L * Multiscale.layerScale L K Ω x * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := by
        positivity
      have h2 : Real.exp (-(b / 2 * D)) ≤ (D + 1) * Real.exp (-(b / 2 * D)) :=
        le_mul_of_one_le_left hE2.le (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 hpos
      calc _ ≤ L * Multiscale.layerScale L K Ω x * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ *
            ((D + 1) * Real.exp (-(b / 2 * D))) := h3
        _ = _ := by ring
    exact this
  -- the rows inject into the level bonds
  have hinj : ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      f (retainedLevelBond hΩ p.1 p.2) ≤ ∑ c, f c := by
    have e := sum_map (univ : Finset (Σ j : Fin (K + 1), retainedBonds L N K Ω j))
      ⟨fun p ↦ retainedLevelBond hΩ p.1 p.2, retainedLevelBond_injective hΩ⟩ f
    refine le_trans (le_of_eq e.symm) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦ hf0 c
  calc ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-(b * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω x)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))))
      ≤ ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          L * Multiscale.layerScale L K Ω x * f (retainedLevelBond hΩ p.1 p.2) :=
        sum_le_sum fun p _ ↦ hterm p
    _ = L * Multiscale.layerScale L K Ω x *
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), f (retainedLevelBond hΩ p.1 p.2) := by
        rw [mul_sum]
    _ ≤ L * Multiscale.layerScale L K Ω x * ∑ c, f c := by gcongr
    _ ≤ L * Multiscale.layerScale L K Ω x * ((Multiscale.layerScale L K Ω x)⁻¹ *
          (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) := by gcongr
    _ = L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4))) := by
        field_simp

end Geometry

section Kernel73

variable {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

variable (A Ω) in
/-- **The layered coordinates** of the fine fields: the continuous linear equivalence
`v ↦ ℓ⁻¹ v` (`ℓ = layerScale`) from the fine fields with the supremum norm onto the layered space,
with inverse `Z ↦ ℓ Z`. -/
theorem exists_layerRescale [FiniteDimensional ℂ A] :
    ∃ e : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ≃L[ℂ]
        ScaledSup (layerCurlScaling A L K N Ω),
      (∀ v, e v = ScaledSup.ofFun _ fun l ↦
        (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • v l) ∧
      ∀ Z l, e.symm Z l =
        ((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun Z l := by
  have hne : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (Multiscale.layerScale L K Ω l.site : ℝ) ≠ 0 := fun l ↦
    (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).ne'
  let e₀ : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ≃ₗ[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω) :=
    { toFun := fun v ↦ ScaledSup.ofFun _ fun l ↦
        (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • v l
      invFun := fun Z l ↦ ((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun Z l
      map_add' := fun v w ↦ by
        change (fun l ↦ (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • (v l + w l)) =
          fun l ↦ (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • v l +
            (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l
        funext l
        rw [smul_add]
      map_smul' := fun a v ↦ by
        change (fun l ↦ (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • (a • v l)) =
          fun l ↦ a • ((((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • v l)
        funext l
        rw [smul_comm]
      left_inv := fun v ↦ by
        funext l
        change ((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) •
          ((((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • v l) = v l
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hne l), Complex.ofReal_one,
          one_smul]
      right_inv := fun Z ↦ by
        change (fun l ↦ (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) •
          (((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun Z l)) =
            ScaledSup.toFun Z
        funext l
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (hne l), Complex.ofReal_one,
          one_smul] }
  exact ⟨e₀.toContinuousLinearEquiv, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- **CMP 102b (73) at `U₀ = 1` on one tower with the rate `δ₀ / 4` in place of the print's
`½ δ₀` — WEAKER than the print in the rate** (every rate below `δ₀`:
`norm_fderiv_towerFlatLinearizingMap_single_le_of_rate`) (a REDUCTION to T2 at (0.4),
`isLayeredLinkAveraging_structureNewCoordC` (premise `hT`), the chart properties of T1,
`isLayeredChart_structureNewCoordC` (premise `hch`), and the kernel bound (161) of the flat `H`,
`Multiscale.exists_norm_flatVariationalH_le` (premise `hker`); discharged in
`exists_norm_fderiv_towerFlatLinearizingMap_single_le`): for `‖A′‖ < a` with the smallness
conditions on `a`, the derivative of the linearising map `D` of (0.4) in the direction of one fine
link `l` (value `u`) has, at the row `(j, c)`,
`‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C e^{(δ₀/4) r₀} ‖A′‖ ℓ(l)^{1-d} e^{-(δ₀/4) D(c₋, l̄)} ‖u‖`,
`r₀ = 2 (d + 1) L + d`: the print's `O(1) C₃ ε₃ (L^j η)^{-d+1} e^{-(1/2) δ₀ d(c₋, y)}` with `j` the
layer of `l` (as used in (86)). Proof: `norm_fderiv_linearizingChange_single_apply_le_of_equiv`
in the layered coordinates (`exists_layerRescale`) with the kernel `hC′` of
`norm_fderiv_sub_structureNewCoordC_apply_le` (`γ = 2 d L C ‖A′ − H D(A′)‖`), the decaying kernel
`norm_layerScale_smul_towerFlatVariationalH_le`, the sum `sum_exp_neg_layerDist_retainedAnchor_le`,
the support `layerDist_anchor_layerCorner_le_of_mem_cone` and the weight
`layerScale_le_of_mem_retainedBonds_cone`. -/
theorem norm_fderiv_towerFlatLinearizingMap_single_le [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hN : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N) (o : List ι)
    {ρT C ρc M η B₀ δ₀ a : ℝ}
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
    (hB₀ : 0 ≤ B₀) (hδ₀ : 0 < δ₀)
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
    (hθ : Real.log L / (ϱ - 1) ≤ δ₀ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ (3 / 4 * δ₀ - δ₀ / 4) / 2 / 4 / 2 * (ϱ - 1))
    (ha1 : a ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))
    (ha2 : 2 * (24 * M / ρc ^ 2) * η * a ≤ 1) (ha3 : 2 * a ≤ ρT) (ha4 : 2 * a ≤ ρc)
    (ha5 : 2 * Fintype.card ι * L * C * (2 * a) *
        Real.exp (δ₀ / 4 * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / ((3 / 4 * δ₀ - δ₀ / 4) / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L ((3 / 4 * δ₀ - δ₀ / 4) / 2 / 4))))) ≤ 1 / 2)
    {A' : ScaledSup (layerCurlScaling A L K N Ω)} (hA' : ‖A'‖ < a)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ‖fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      4 * L * C * Real.exp (δ₀ / 4 * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
          Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
        Real.exp (-(δ₀ / 4 * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
          (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S =
      (L * (2 * Fintype.card ι * (L * (1 + 2 / ((3 / 4 * δ₀ - δ₀ / 4) / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L ((3 / 4 * δ₀ - δ₀ / 4) / 2 / 4)))) := ⟨_, rfl⟩
  rw [← hS] at ha5
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = 2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι :=
    ⟨_, rfl⟩
  rw [← hr₀] at ha5 ⊢
  set Φ := (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) with hΦdef
  set H := towerFlatVariationalH A L K N Ω o with hHdef
  set D := towerFlatLinearizingMap A L K N Ω o with hDdef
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
    exact norm_fderiv_sub_structureNewCoordC_apply_le hL hΩ hϱ' hN hT hC hzT v p.1 p.2
  have hh : ∀ (X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖e₁.symm (H (e₂ X)) l‖ ≤
        B₀ * L * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          Real.exp (-(3 / 4 * δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) * ‖X p‖ := by
    intro X l
    rw [he₁', he₂.1]
    exact norm_layerScale_smul_towerFlatVariationalH_le hΩ hϱ1 o hB₀ hθ hker X l
  have hSsum : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-((3 / 4 * δ₀ - δ₀ / 4) * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ)
          K Ω (Multiscale.layerCorner L K Ω l.site)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) ≤ S := by
    intro l
    rw [hS]
    exact sum_exp_neg_layerDist_retainedAnchor_le hΩ hϱ1 (by linarith) (by linarith) hcond l.site
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
      (a := (3 / 4 * δ₀ - δ₀ / 4) / 2 / 4) (by linarith)
    have h2 : 0 ≤ 1 + 2 / ((3 / 4 * δ₀ - δ₀ / 4) / 2) := by
      have : 0 < (3 / 4 * δ₀ - δ₀ / 4) / 2 := by linarith
      positivity
    positivity
  have hγ : 0 ≤ 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ := by positivity
  have hsmall : 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ * Real.exp (δ₀ / 4 * r₀) *
      (B₀ * L * S) ≤ 1 / 2 := by
    refine le_trans ?_ ha5
    have hE : 0 ≤ Real.exp (δ₀ / 4 * r₀) * (B₀ * L * S) := by positivity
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
    (by linarith : (0 : ℝ) ≤ δ₀ / 4) hγ (by positivity : 0 ≤ B₀ * L) hS0 (q := q) hq0 hq1 hqr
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
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = Real.exp (-(δ₀ / 4 *
      Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω l.site))) := ⟨_, rfl⟩
  have key' : ‖fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      2 * (2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ * Real.exp (δ₀ / 4 * r₀) *
        (2 * Fintype.card ι * Multiscale.layerScale L K Ω l.site ^ Fintype.card ι)⁻¹ *
        (Multiscale.layerScale L K Ω l.site * ‖u‖)) * X₀ := by
    rw [hX₀]
    exact key
  rw [← hX₀]
  refine key'.trans ?_
  have hE1 := Real.exp_pos (δ₀ / 4 * r₀)
  have hX0 : 0 < X₀ := by rw [hX₀]; exact Real.exp_pos _
  have hu := norm_nonneg u
  have hℓd : 0 < Multiscale.layerScale L K Ω l.site ^ Fintype.card ι := pow_pos hℓ _
  have h1 : 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ ≤
      2 * Fintype.card ι * L * C * (2 * ‖A'‖) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  have hw : 0 ≤ Real.exp (δ₀ / 4 * r₀) *
      (2 * Fintype.card ι * Multiscale.layerScale L K Ω l.site ^ Fintype.card ι)⁻¹ *
      (Multiscale.layerScale L K Ω l.site * ‖u‖) := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hw
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 zero_le_two) hX0.le
  refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
  field_simp
  try ring

/-- **CMP 102b (73) with a positive rate (`δ₀ / 4` in the proof) in place of the print's `½ δ₀` —
WEAKER than the print in the rate; the print's rate:
`exists_norm_fderiv_towerFlatLinearizingMap_single_le_half`, every rate below `δ₀`:
`exists_rate_norm_fderiv_towerFlatLinearizingMap_single_le` (TowerLinearizingMapRate); at the
flat background (U₀ = 1), the §F use** (Proposition 3, C.md:205: "its
functional derivative satisfies the bound (73)"; the regular-background form is owed): there are
`a > 0`, `K₄ ≥ 0`, `δ > 0` and `ϱ₀`, depending on `d`, `L ≥ 2` and `A` only, such that for every
tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence with separation `ϱ ≥ ϱ₀`, every
complete axial order `o` and every `A′` of the layered ball of radius `a`, the derivative of the
linearising map `D = towerFlatLinearizingMap` of (0.4) in the direction of one fine link `l`
(value `u`) has, at every retained row `(j, c)`,
`‖D′(A′) (δ_l u) (j, c)‖ ≤ K₄ ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖` —
the print's `|𝔇(A′; c, b)| ≤ O(1) C₃ ε₃ (L^j η)^{-d+1} e^{-(1/2) δ₀ d(c₋, y)}`, `b ∈ B^j(y)`, with
`C₃ ε₃ ↦ K₄ ‖A′‖` (the layered norm), `(L^j η)^{-d+1} ↦ ℓ(l)^{1-d}` at `η = 1` (`j` the layer of
`l`, as (73) is used in (86)), `(1/2) δ₀ ↦ δ = δ₀ / 4` (`δ₀` of (161)), `d(c₋, y) ↦` the multiscale
distance from the anchor `c₋` of the row to the layer corner `l̄` of `l`. No hypothesis on the
chart: T2 (`isLayeredLinkAveraging_structureNewCoordC`), T1 (`isLayeredChart_structureNewCoordC`)
and (161) (`Multiscale.exists_norm_flatVariationalH_le`) discharge the premises of
`norm_fderiv_towerFlatLinearizingMap_single_le`; `K₄ = 4 L C e^{(δ₀/4)(2 (d + 1) L + d)}`. -/
theorem exists_norm_fderiv_towerFlatLinearizingMap_single_le [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ K₄ ≥ 0, ∃ δ > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
          ‖fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
              (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
            K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
              towerCorner L N K j c.1.site
            else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
              (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨ρT, hρT, C, hC, ϱT, HT⟩ := isLayeredLinkAveraging_structureNewCoordC (ι := ι) (A := A) hL
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, HH⟩ := Multiscale.exists_norm_flatVariationalH_le ι hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S =
      (L * (2 * Fintype.card ι * (L * (1 + 2 / ((3 / 4 * δ₀ - δ₀ / 4) / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L ((3 / 4 * δ₀ - δ₀ / 4) / 2 / 4)))) :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
      (a := (3 / 4 * δ₀ - δ₀ / 4) / 2 / 4) (by linarith)
    have h2 : 0 ≤ 1 + 2 / ((3 / 4 * δ₀ - δ₀ / 4) / 2) := by
      have : 0 < (3 / 4 * δ₀ - δ₀ / 4) / 2 := by linarith
      positivity
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = Real.exp (δ₀ / 4 * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) := ⟨_, rfl⟩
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
  refine ⟨a, ha0, 4 * L * C * E, by positivity, δ₀ / 4, by positivity,
    max (max (max ϱT ϱc) (max ϱH (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L)))
      (max (max (2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L) 2)
        (max (1 + 4 * Real.log L / δ₀) (1 + 64 * Fintype.card ι * Real.log L / δ₀))),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' l u j c ↦ ?_⟩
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
  have hϱ4 : 1 + 4 * Real.log L / δ₀ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱ64 : 1 + 64 * Fintype.card ι * Real.log L / δ₀ ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱ1 : 1 < ϱ := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hθ : Real.log L / (ϱ - 1) ≤ δ₀ / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h := (le_sub_iff_add_le'.2 hϱ4)
    rw [div_le_iff₀ hδ₀] at h
    nlinarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤
      (3 / 4 * δ₀ - δ₀ / 4) / 2 / 4 / 2 * (ϱ - 1) := by
    have h := (le_sub_iff_add_le'.2 hϱ64)
    rw [div_le_iff₀ hδ₀] at h
    nlinarith
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  obtain ⟨-, -, hk⟩ := HH ϱ hϱH (towerSize L N K) K Ω o hgeom ho ho' hsep
  have hch := (Hc ϱ hϱc N K Mc Ω hΩ hN o ho ho').1
  have hT := HT ϱ hϱT N K Mc Ω hΩ hN
  rw [hKc] at ha1 ha2
  rw [hE] at ha5
  rw [hS] at ha5
  rw [hE]
  exact norm_fderiv_towerFlatLinearizingMap_single_le hL hΩ hN o hT hC hch hB₀ hδ₀
    (fun x ν c ↦ (hk x ν c).1) hϱ1 hϱ' hϱR hθ hcond ha1 (by linarith)
    (ha34.trans (min_le_left _ _)) (ha34.trans (min_le_right _ _)) ha5 hA' l u j c

/-- **Witness of `exists_norm_fderiv_towerFlatLinearizingMap_single_le`** ((73) with the rate
`δ₀ / 4`, WEAKER than the print's `½ δ₀`; the print's rate:
`exists_norm_fderiv_towerFlatLinearizingMap_single_le_half_univ`): on the constant domain
sequence `Ω_j = (ℤ/n)^ι` (every site of layer `K`, `ℓ ≡ L^K`; the retained rows are the coarsest
links), at every tower with `2 (R + 1) ≤ L N`, every depth and every complete axial order. -/
theorem exists_norm_fderiv_towerFlatLinearizingMap_single_le_univ [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ K₄ ≥ 0, ∃ δ > 0, ∀ (N K : ℕ) [NeZero N],
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N fun _ ↦ univ), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
          (c : retainedBonds L N K (fun _ ↦ univ) j),
          ‖fderiv ℂ (towerFlatLinearizingMap A L K N (fun _ ↦ univ) o) A'
              (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
            K₄ * ‖A'‖ * (Multiscale.layerScale L K (fun _ ↦ univ) l.site /
              Multiscale.layerScale L K (fun _ ↦ univ) l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K (fun _ ↦ univ)
              (if Multiscale.layer K (fun _ ↦ univ) (towerCorner L N K j c.1.site) = K - j then
              towerCorner L N K j c.1.site
            else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
              (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K (fun _ ↦ univ) l.site))) * ‖u‖ := by
  obtain ⟨a, ha, K₄, hK₄, δ, hδ, ϱ₀, H⟩ :=
    exists_norm_fderiv_towerFlatLinearizingMap_single_le (ι := ι) (A := A) hL
  exact ⟨a, ha, K₄, hK₄, δ, hδ, fun N K _ hN o ho ho' ↦ H ϱ₀ le_rfl N K 1
    (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
    hN o ho ho'⟩

end Kernel73

end LatticeGauge
