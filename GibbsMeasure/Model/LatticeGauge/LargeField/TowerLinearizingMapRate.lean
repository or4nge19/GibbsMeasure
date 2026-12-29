/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapWitness

/-!
# CMP 102b (73) at every rate below every rate of (161): the counted form and its instances

T. Bałaban, CMP 102 (1985) 277, §C, (65)–(73), Proposition 3 ("its functional derivative
satisfies the bound (73)", C.md:205): `|𝔇(A′; c, b)| ≤ O(1) C₃ ε₃ (L^j η)^{-d+1}
e^{-(1/2) δ₀ d(c₋, y)}`, `b ∈ B^j(y)`, `δ₀` the decay rate of the kernel (161) of `H`. At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

`exists_norm_fderiv_towerFlatLinearizingMap_single_le` (TowerLinearizingMapKernel) has the rate
`δ₀ / 4`. The rate there is the rate `ρ` of the consumer
(`norm_fderiv_linearizingChange_single_apply_le_of_equiv`), bounded by the rate of the source `H`
in the layered units, `δ₀ - θ`, `θ = log L / (ϱ - 1)` the loss of the scale ratio, less a positive
gap for the row sum; `θ → 0` as `ϱ → ∞`. Here:

* `norm_layerScale_smul_towerFlatVariationalH_le_of_rate`: the source `H` in the layered units at
  every rate `δ₁` with `log L / (ϱ - 1) ≤ δ₀ - δ₁`;
* `norm_fderiv_towerFlatLinearizingMap_single_le_of_rate`: (73) on one tower at a rate `δ ≥ 0`
  and a gap `g > 0` (REDUCTION to T2, T1 and (161));
* `exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel`: (73) at every rate
  `δ ∈ (0, δ₀)` for every rate `δ₀` of (161) (REDUCTION to (161));
* `exists_rate_norm_fderiv_towerFlatLinearizingMap_single_le`: the constants `B₀`, `δ₀`, `ϱH` of
  (161) exported with (161), and (73) at every rate `δ ∈ (0, δ₀)` — no hypothesis;
* `exists_norm_fderiv_towerFlatLinearizingMap_single_le_half`: (73) at the rate `δ₀ / 2` for the
  carrier's (161), and its witnesses `…_half_univ` (constant domain sequence) and
  `…_half_two_levels` (two populated levels).

THE COUNTED FORM OF (73) is `exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel`
(review RV107, coordinator ruling 21): universal in `(B₀, δ₀)`, the print's implication
(69) ⇒ (73) at every rate below every rate of (161). `exists_rate…` and `…_half` have an
existential `δ₀`: both bounds being monotone in the rate, they follow from the `δ₀ / 4` theorem
and (161), and do not by themselves say that the rate is one half of the rate of (161).
-/

@[expose] public section

open Complex Metric Finset NormedSpace Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Rate

variable {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The source `H` in layered units at every rate below the rate of (161)** (CMP 102b (161),
C.md:13 at `U = 1`; a REDUCTION to the kernel bound (161) of the flat `H`,
`Multiscale.exists_norm_flatVariationalH_le`, whose conclusion is the premise `hker`; the case
`δ₁ = (3/4) δ₀` is `norm_layerScale_smul_towerFlatVariationalH_le`): for a domain sequence with
`ϱ > 1` and `log L / (ϱ - 1) ≤ δ₀ - δ₁`, `ℓ(l) ‖H X (l)‖ ≤ B₀ L Σ_p e^{-δ₁ D(l̄, p₋)} ‖X p‖` over
the retained rows `p`, `l̄` the layer corner of `l` and `p₋` the anchor of `p`: the entry
`m_p^d H(l, p) ≤ B₀ m_p⁻¹ e^{-δ₀ D}` meets `ℓ(l) ≤ L m_p e^{θ D}`, `θ = log L / (ϱ - 1)`
(`Multiscale.layerScale_le_mul_exp_layerDist`). At the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed. -/
theorem norm_layerScale_smul_towerFlatVariationalH_le_of_rate [Nonempty ι] [FiniteDimensional ℂ A]
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ1 : 1 < ϱ) (o : List ι) {B₀ δ₀ δ₁ : ℝ} (hB₀ : 0 ≤ B₀)
    (hθ : Real.log L / (ϱ - 1) ≤ δ₀ - δ₁)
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
      Real.exp (-(δ₁ * D)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hθ hD0
    rw [sub_mul] at this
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
    _ ≤ B₀ * L * (Real.exp (-(δ₁ * D)) * ‖X p‖) := by
        gcongr

/-- **CMP 102b (73) at `U₀ = 1` on one tower at a rate `δ` and a gap `g`** (a REDUCTION to T2 at
(0.4), `isLayeredLinkAveraging_structureNewCoordC` (premise `hT`), the chart properties of T1,
`isLayeredChart_structureNewCoordC` (premise `hch`), and the kernel bound (161) of the flat `H`,
`Multiscale.exists_norm_flatVariationalH_le` (premise `hker`); discharged in
`exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel`): for `δ ≥ 0`, `g > 0` with
`log L / (ϱ - 1) ≤ δ₀ - (δ + g)`, `log L / (ϱ - 1) ≤ g / 2`, the counting condition at `g` and the
smallness conditions on `a`, for `‖A′‖ < a`, the derivative of the linearising map `D` of (0.4)
in the direction of one fine link `l` (value `u`) has, at the row `(j, c)`,
`‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C e^{δ r₀} ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`,
`r₀ = 2 (d + 1) L + d`. The proof of `norm_fderiv_towerFlatLinearizingMap_single_le` (the case
`δ = δ₀ / 4`, `g = δ₀ / 2`) with the consumer's rate `ρ = δ`, the source `H` at the rate `δ + g`
(`norm_layerScale_smul_towerFlatVariationalH_le_of_rate`) and the row sum at the gap `g`
(`sum_exp_neg_layerDist_retainedAnchor_le`). At the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed. -/
theorem norm_fderiv_towerFlatLinearizingMap_single_le_of_rate [Nonempty ι] [FiniteDimensional ℂ A]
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
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S =
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4)))) := ⟨_, rfl⟩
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

/-- **CMP 102b (73), the implication as printed** ((69), C.md:175 ⇒ (73), C.md:201;
Proposition 3, C.md:205), at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed. For EVERY `(B₀, δ₀)` at which the flat `H` has the kernel bound
of the first line of (161) (F.md:123) on the domain sequences of separation `ϱ ≥ ϱH`, and every
`δ ∈ (0, δ₀)` — the print's `½ δ₀` among them — the derivative of the linearising map has the
bound (73) at the rate `δ`. This is the counted form of (73): `δ₀` is universally quantified, as
in the print, where it is the rate of the kernel of `H`. `D` is the linearising map of the
carrier's (0.4) tower, not of a member; `‖A′‖` is the layered norm of links and curls (a ball
inside that of (51), containing that of (43)); the constant is `4 L² e^{δ (2 (d + 1) L + d)} C₃`
against the print's `O(1) C₃`; the guard `2 (R + 1) ≤ L N` forces `N ≥ 4 d + 7` and has no print
counterpart; for `Ω₀` a proper subset of the torus the operators are those of the torus
geometry. `D` is holomorphic on the ball (`IsLayeredChart.linearizingMap_spec`); this statement
does not export it. (The companion
`exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel_analyticAt` exports it on the
same ball.)

In detail (a REDUCTION to the kernel bound (161) of the flat `H` at `(B₀, δ₀, ϱH)`, premise `hH`;
discharged in
`exists_rate_norm_fderiv_towerFlatLinearizingMap_single_le` by
`Multiscale.exists_norm_flatVariationalH_le`, FlatMinimizer.lean:1680): if the flat `H` has the
kernel bound (161) at the rate `δ₀` on every domain sequence with `ϱ ≥ ϱH`, then for every rate
`δ ∈ (0, δ₀)` there are `a > 0`, `K₄ ≥ 0` and `ϱ₀` such that for every tower with
`2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order
and every `A′` of the layered ball of radius `a`, `‖D′(A′) (δ_l u) (j, c)‖ ≤ K₄ ‖A′‖ ℓ(l)^{1-d}
e^{-δ D(c₋, l̄)} ‖u‖` (the print's `(L^j η)^{-d+1}` with `j` the layer of `l`, `d(c₋, y)` the
multiscale distance from the anchor of the row). Constants: `K₄ = 4 L C e^{δ (2 (d + 1) L + d)}`,
`C = C₃ L` the constant of T2 ((72)); the gap `g = (δ₀ - δ) / 2` (the source `H` at the rate
`δ + g`), `ϱ₀ ≥ 1 + 32 d log L / g`. At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed. -/
theorem exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) {B₀ δ₀ ϱH : ℝ} (hB₀ : 0 ≤ B₀)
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
    ∃ a > 0, ∃ K₄ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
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
  have hch := (Hc ϱ hϱc N K Mc Ω hΩ hN o ho ho').1
  have hT := HT ϱ hϱT N K Mc Ω hΩ hN
  rw [hKc] at ha1 ha2
  rw [hE] at ha5
  rw [hS] at ha5
  rw [hE]
  exact norm_fderiv_towerFlatLinearizingMap_single_le_of_rate hL hΩ hN o hT hC hch hB₀ hδ.le hg0
    (hH ϱ hϱH N K Mc Ω hΩ o ho ho') hϱ1 hϱ' hϱR hθ hθg hcond ha1 (by linarith)
    (ha34.trans (min_le_left _ _)) (ha34.trans (min_le_right _ _)) ha5 hA' l u j c

/-- **CMP 102b (73) at every rate below the rate `δ₀` of (161)** (Proposition 3, C.md:205: "its
functional derivative satisfies the bound (73)"; the print's rate is `½ δ₀`: this form covers
every rate in `(0, δ₀)`, the print's among them): there are `B₀ ≥ 0`, `δ₀ > 0` and `ϱH` — the
constants of the kernel bound (161) of the flat `H` (`Multiscale.exists_norm_flatVariationalH_le`,
FlatMinimizer.lean:1680), exported together with (161) — such
that for every `δ ∈ (0, δ₀)` there are `a > 0`, `K₄ ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2`, `A`
and `δ` only, with `‖D′(A′) (δ_l u) (j, c)‖ ≤ K₄ ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖` for every
tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete
axial order and every `A′` of the layered ball of radius `a`. No hypothesis: T2, T1 and (161)
discharge `exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel`. The endpoint `δ₀` is
not reached on this route (the source `H` loses `θ = log L / (ϱ - 1) > 0` in the layered units
and the row sum needs a positive gap). At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed.
The instance of `…_of_kernel` at the constants of `Multiscale.exists_norm_flatVariationalH_le`.
Here `δ₀` is existential: since both bounds are monotone in the rate, this closed statement
follows from the `δ₀ / 4` theorem and (161), and does not by itself say that the rate is one half
of the rate of (161); `…_of_kernel` does. -/
theorem exists_rate_norm_fderiv_towerFlatLinearizingMap_single_le [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱH : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧
      (∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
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
              ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ a > 0, ∃ K₄ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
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
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, HH⟩ := Multiscale.exists_norm_flatVariationalH_le ι hL
  have hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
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
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ :=
    fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' x ν c ↦
      ((HH ϱ hϱ (towerSize L N K) K Ω o hΩ.isMultiscaleGeometry ho ho'
        hΩ.separated_of_one_le).2.2 x ν c).1
  exact ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, fun δ hδ hδδ₀ ↦
    exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel hL hB₀ hH hδ hδδ₀⟩

/-- **CMP 102b (73) at the rate `δ₀ / 2` for the carrier's (161)** (Proposition 3, C.md:205;
(73), C.md:201:
`|𝔇(A′; c, b)| ≤ O(1) C₃ ε₃ (L^j η)^{-d+1} e^{-(1/2) δ₀ d(c₋, y)}`, `b ∈ B^j(y)`, `y ∈ Λ_j`):
with `B₀ ≥ 0`, `δ₀ > 0`, `ϱH` the constants of the kernel bound (161) of the flat `H`, exported
with (161), there are `a > 0`, `K₄ ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2` and `A` only, such
that for every tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`,
every complete axial order `o` and every `A′` of the layered ball of radius `a`, the derivative of
the linearising map `D = towerFlatLinearizingMap` of (0.4) in the direction of one fine link `l`
(value `u`) has, at every retained row `(j, c)`,
`‖D′(A′) (δ_l u) (j, c)‖ ≤ K₄ ‖A′‖ ℓ(l)^{1-d} e^{-(δ₀/2) D(c₋, l̄)} ‖u‖`.
Print ↔ Lean: `C₃ ε₃ ↦ K₄ ‖A′‖` (the layered norm), `(L^j η)^{-d+1} ↦ ℓ(l)^{1-d}` at `η = 1` (`j`
the layer of `l`, as (73) is used in (86)), `(1/2) δ₀ ↦ δ₀ / 2` with `δ₀` the rate of (161),
`d(c₋, y) ↦` the multiscale distance from the anchor `c₋` of the row to the layer corner `l̄` of
`l`; `O(1) C₃ ↦ K₄ = 4 L C e^{(δ₀/2)(2 (d + 1) L + d)}`, `C = C₃ L` (T2), an `O(1)` depending on
`d`, `L`, `δ₀`. The instance `δ = δ₀ / 2` of
`exists_rate_norm_fderiv_towerFlatLinearizingMap_single_le`. At the flat background (U₀ = 1), the
§F use of CMP 102b; the regular-background form is owed.
The instance of `…_of_kernel` at the constants of `Multiscale.exists_norm_flatVariationalH_le`.
Here `δ₀` is existential: since both bounds are monotone in the rate, this closed statement
follows from the `δ₀ / 4` theorem and (161), and does not by itself say that the rate is one half
of the rate of (161); `…_of_kernel` does. -/
theorem exists_norm_fderiv_towerFlatLinearizingMap_single_le_half [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱH : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧
      (∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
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
              ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ∧
      ∃ a > 0, ∃ K₄ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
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
              Real.exp (-(δ₀ / 2 * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                  towerCorner L N K j c.1.site
                else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                  (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
                (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, H⟩ :=
    exists_rate_norm_fderiv_towerFlatLinearizingMap_single_le (ι := ι) (A := A) hL
  exact ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, H (δ₀ / 2) (by positivity) (by linarith)⟩

/-- **Witness of `exists_norm_fderiv_towerFlatLinearizingMap_single_le_half`** ((73) at the
rate `δ₀ / 2`): on the constant domain sequence `Ω_j = (ℤ/n)^ι` (every site of layer `K`,
`ℓ ≡ L^K`; the retained rows are the coarsest links), at every tower with `2 (R + 1) ≤ L N`, every
depth and every complete axial order. At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed.
The instance of `…_of_kernel` at the constants of `Multiscale.exists_norm_flatVariationalH_le`.
Here `δ₀` is existential: since both bounds are monotone in the rate, this closed statement
follows from the `δ₀ / 4` theorem and (161), and does not by itself say that the rate is one half
of the rate of (161); `…_of_kernel` does. -/
theorem exists_norm_fderiv_towerFlatLinearizingMap_single_le_half_univ [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱH : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧
      (∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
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
              ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ∧
      ∃ a > 0, ∃ K₄ ≥ 0, ∀ (N K : ℕ) [NeZero N],
        2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N fun _ ↦ univ), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
          (c : retainedBonds L N K (fun _ ↦ univ) j),
          ‖fderiv ℂ (towerFlatLinearizingMap A L K N (fun _ ↦ univ) o) A'
              (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
            K₄ * ‖A'‖ * (Multiscale.layerScale L K (fun _ ↦ univ) l.site /
              Multiscale.layerScale L K (fun _ ↦ univ) l.site ^ Fintype.card ι) *
            Real.exp (-(δ₀ / 2 * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K
              (fun _ ↦ univ)
              (if Multiscale.layer K (fun _ ↦ univ) (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K (fun _ ↦ univ) l.site))) * ‖u‖ := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, a, ha, K₄, hK₄, ϱ₀, H⟩ :=
    exists_norm_fderiv_towerFlatLinearizingMap_single_le_half (ι := ι) (A := A) hL
  exact ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, a, ha, K₄, hK₄, fun N K _ hN o ho ho' ↦ H ϱ₀ le_rfl N K 1
    (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
    hN o ho ho'⟩

/-- **CMP 102b (73) at the rate `δ₀ / 2` at two populated levels** (the witness of
`exists_norm_fderiv_towerFlatLinearizingMap_single_le_half` that exercises the layering): a domain
sequence of depth `1` with sites of layers `0` and `1` and retained rows of both levels nonempty,
under the guard `2 (R + 1) ≤ L N`, a complete axial order, every `A′` of the ball
(`towerFlatLinearizingMap_spec_hypotheses_two_levels`; its separation is vacuous at depth `1`).
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The instance of `…_of_kernel` at the constants of `Multiscale.exists_norm_flatVariationalH_le`.
Here `δ₀` is existential: since both bounds are monotone in the rate, this closed statement
follows from the `δ₀ / 4` theorem and (161), and does not by itself say that the rate is one half
of the rate of (161); `…_of_kernel` does. -/
theorem exists_norm_fderiv_towerFlatLinearizingMap_single_le_half_two_levels [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱH : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧
      (∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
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
              ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ∧
      ∃ a > 0, ∃ K₄ ≥ 0, ∃ ϱ : ℝ, ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, Multiscale.layer 1 Ω x = 0) ∧ (∃ x, Multiscale.layer 1 Ω x = 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
          ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A) (j : Fin (1 + 1))
            (c : retainedBonds L N 1 Ω j),
            ‖fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A'
                (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
              K₄ * ‖A'‖ * (Multiscale.layerScale L 1 Ω l.site /
                Multiscale.layerScale L 1 Ω l.site ^ Fintype.card ι) *
              Real.exp (-(δ₀ / 2 * Multiscale.layerDist (𝕋 (towerSize L N 1)) (L : ℝ) 1 Ω
                (if Multiscale.layer 1 Ω (towerCorner L N 1 j c.1.site) = 1 - j then
                  towerCorner L N 1 j c.1.site
                else towerCorner L N 1 j c.1.site + (L ^ (1 - (j : ℕ))) •
                  (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N 1)))
                (Multiscale.layerCorner L 1 Ω l.site))) * ‖u‖ := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, a, ha, K₄, hK₄, ϱ₀, H⟩ :=
    exists_norm_fderiv_towerFlatLinearizingMap_single_le_half (ι := ι) (A := A) hL
  obtain ⟨N, hN0, Ω, hΩ, hNg, h0, h1, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_two_levels (ι := ι) (by omega : 1 ≤ L) ϱ₀
  exact ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, a, ha, K₄, hK₄, ϱ₀, N, hN0, Ω, hΩ, hNg, h0, h1, hr0, hr1, o,
    ho, ho', H ϱ₀ le_rfl N 1 1 Ω hΩ hNg o ho ho'⟩

end Rate

end LatticeGauge
