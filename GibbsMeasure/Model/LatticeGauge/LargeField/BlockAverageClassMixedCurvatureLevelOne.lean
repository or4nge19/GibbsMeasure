/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassMixedCurvatureOnDefined
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumIdentification

/-!
# A non-vacuous instance of (7) for the data at a level `j ≥ 1`

The witness, at a plaquette of `Λ_1`, of
`IsBlockAverage.exists_norm_mixedHolonomyOf_mixedData_sub_one_le` (CMP 102b (1985) (7) for the
data of a field, CMP 98 (53)/(54) TRANSFERRED to every member of the class of averages): a
domain sequence with `Ω_1 ≠ ∅` and an `SU(2)` field whose plaquettes are small and not all `1`,
at which the mixed holonomy of the data at a plaquette of `Λ_1` is NOT `1` and is bounded by the
theorem.

* `Matrix.specialUnitaryGroup.norm_coe_inv_sub_one`: `‖w⁻¹ - 1‖ = ‖w - 1‖` in `SU(n)`.
* `IsBlockAverage.exists_plaquetteHolonomy_eq_inv_of_sheet`: for every member `𝓐`, every coarse
  torus of side `M ≥ 2` and every `w ∈ SU(n)` there is a fine field with every link within
  `‖w - 1‖` of `1` (a sheet: the gauge `w⁻¹` on the block `e_μ + e_ν`, cut to the double block of
  the coarse link `⟨e_ν, μ⟩`) whose average by `𝓐` has holonomy `w⁻¹` around the coarse
  plaquette `⟨0, μ, ν⟩`: the value is read EXACTLY from the class (two-block locality, gauge
  covariance at the block centres, the flat field fixed), with no analytic input.
* `IsBlockAverage.exists_nonflat_norm_mixedHolonomyOf_mixedData_levelOne`: at depth `K = 1` with
  `Ω_0 = Ω_1 =` the torus (`m = 1`, so `Λ_1` is populated), the plaquette `⟨0, μ, ν⟩` of `Λ_1`
  carries a mixed holonomy `w⁻¹ ≠ 1` within `L²θ + 2C₀(L²θ)²` of `1`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The inverse of an element of `SU(n)` is as far from `1` as the element** (in the operator
norm). -/
theorem norm_coe_inv_sub_one (w : specialUnitaryGroup n ℂ) :
    ‖((w⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ = ‖(w : Matrix n n ℂ) - 1‖ := by
  have h := CStarRing.norm_coe_unitary_inv_sub_one (toUnitary w)
  rwa [← map_inv, coe_toUnitary, coe_toUnitary] at h

end Matrix.specialUnitaryGroup

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **A member reads the coarse holonomy of a sheet field exactly** (from the class alone:
`IsBlockAverage.congr`, `IsBlockAverage.gaugeTransform`, `IsBlockAverage.map_one`). For directions
`μ < ν`, a coarse torus of side `M ≥ 2` and `w ∈ SU(n)`, let `g` be `w⁻¹` on the fine sites of
the block `e_μ + e_ν` and `1` elsewhere, and `V` the pure gauge of `g` on the double block of the
coarse link `⟨e_ν, μ⟩`, `1` off it. Every link of `V` is within `‖w - 1‖` of `1`, and the average
`𝓐 M V` has holonomy `w⁻¹` around the coarse plaquette `⟨0, μ, ν⟩`: `V` is `1` on the double
blocks of `⟨0, μ⟩`, `⟨0, ν⟩` (where `g = 1`) and of `⟨e_μ, ν⟩` (where `V` is `g g⁻¹ = 1`), and on
the double block of `⟨e_ν, μ⟩` it is the gauge of `g`, whose value there is
`g(centre e_ν) g(centre (e_ν + e_μ))⁻¹ = w`. -/
theorem IsBlockAverage.exists_plaquetteHolonomy_eq_inv_of_sheet
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {μ ν : ι} (hμν : μ < ν) {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      (∀ l, ‖((V l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        ‖(w : Matrix n n ℂ) - 1‖) ∧
      plaquetteHolonomy (Pi.single · 1) (𝓐 M V)
        (⟨0, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod M) ι) = w⁻¹ := by
  have : Fact (1 < M) := ⟨by omega⟩
  have h01 : (0 : ZMod M) ≠ 1 := zero_ne_one
  have hνμ : ν ≠ μ := hμν.ne'
  obtain ⟨g, hg⟩ : ∃ g : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ,
      g = fun x ↦ if torusBlockIndex L M x μ = 1 ∧ torusBlockIndex L M x ν = 1 then w⁻¹ else 1 :=
    ⟨_, rfl⟩
  have hg1 : ∀ x, ¬ (torusBlockIndex L M x μ = 1 ∧ torusBlockIndex L M x ν = 1) → g x = 1 :=
    fun x hx ↦ by
      simp only [hg]
      exact ite_eq_right hx
  have hgw : ∀ x, torusBlockIndex L M x μ = 1 → torusBlockIndex L M x ν = 1 → g x = w⁻¹ :=
    fun x h1 h2 ↦ by
      simp only [hg]
      exact ite_eq_left ⟨h1, h2⟩
  have hgv : ∀ x, g x = 1 ∨ g x = w⁻¹ := fun x ↦ by
    by_cases h : torusBlockIndex L M x μ = 1 ∧ torusBlockIndex L M x ν = 1
    · exact Or.inr (hgw x h.1 h.2)
    · exact Or.inl (hg1 x h)
  have hmem : ∀ (c : LatticeLink (ι → ZMod M) ι) (l : LatticeLink (ι → ZMod (L * M)) ι),
      l ∈ LargeField.doubleBlockLinks L M c →
        (torusBlockIndex L M l.site = c.site ∨
          torusBlockIndex L M l.site = c.site + Pi.single c.dir 1) ∧
        (torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) := by
    intro c l hl
    simpa only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ, true_and]
      using hl
  have hblk : ∀ (c : LatticeLink (ι → ZMod M) ι) (κ : ι) (a : ZMod M), c.site κ = a →
      c.dir ≠ κ → ∀ z : ι → ZMod M, (z = c.site ∨ z = c.site + Pi.single c.dir 1) → z κ = a := by
    rintro c κ a hs hd z (rfl | rfl)
    · exact hs
    · rw [Pi.add_apply, hs, Pi.single_eq_of_ne hd.symm, add_zero]
  obtain ⟨V, hV⟩ : ∃ V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      V = fun l ↦ if l ∈ LargeField.doubleBlockLinks L M ⟨Pi.single ν 1, μ⟩ then
        g l.site * (g (l.site + Pi.single l.dir 1))⁻¹ else 1 := ⟨_, rfl⟩
  have hV1 : ∀ c : LatticeLink (ι → ZMod M) ι,
      (∀ l, l ∈ LargeField.doubleBlockLinks L M c →
        l ∈ LargeField.doubleBlockLinks L M ⟨Pi.single ν 1, μ⟩ →
          g l.site = g (l.site + Pi.single l.dir 1)) → 𝓐 M V c = 1 := by
    intro c hc
    refine (h𝓐.congr M V 1 c fun l hl ↦ ?_).trans (congrFun (h𝓐.map_one M) c)
    simp only [hV]
    by_cases h3 : l ∈ LargeField.doubleBlockLinks L M ⟨Pi.single ν 1, μ⟩
    · rw [ite_eq_left h3, hc l hl h3, mul_inv_cancel]
      rfl
    · exact ite_eq_right h3
  have hA1 : 𝓐 M V ⟨0, μ⟩ = 1 := hV1 _ fun l hl _ ↦ by
    obtain ⟨hs, ht⟩ := hmem _ l hl
    have hs' := hblk ⟨0, μ⟩ ν 0 rfl hμν.ne _ hs
    have ht' := hblk ⟨0, μ⟩ ν 0 rfl hμν.ne _ ht
    rw [hg1 _ fun h ↦ h01 (hs'.symm.trans h.2), hg1 _ fun h ↦ h01 (ht'.symm.trans h.2)]
  have hA4 : 𝓐 M V ⟨0, ν⟩ = 1 := hV1 _ fun l hl _ ↦ by
    obtain ⟨hs, ht⟩ := hmem _ l hl
    have hs' := hblk ⟨0, ν⟩ μ 0 rfl hνμ _ hs
    have ht' := hblk ⟨0, ν⟩ μ 0 rfl hνμ _ ht
    rw [hg1 _ fun h ↦ h01 (hs'.symm.trans h.1), hg1 _ fun h ↦ h01 (ht'.symm.trans h.1)]
  have hA2 : 𝓐 M V ⟨Pi.single μ 1, ν⟩ = 1 := hV1 _ fun l hl h3 ↦ by
    obtain ⟨hs, ht⟩ := hmem _ l hl
    obtain ⟨hs3, ht3⟩ := hmem _ l h3
    rw [hgw _ (hblk ⟨Pi.single μ 1, ν⟩ μ 1 (Pi.single_eq_same μ 1) hνμ _ hs)
        (hblk ⟨Pi.single ν 1, μ⟩ ν 1 (Pi.single_eq_same ν 1) hμν.ne _ hs3),
      hgw _ (hblk ⟨Pi.single μ 1, ν⟩ μ 1 (Pi.single_eq_same μ 1) hνμ _ ht)
        (hblk ⟨Pi.single ν 1, μ⟩ ν 1 (Pi.single_eq_same ν 1) hμν.ne _ ht3)]
  have hA3 : 𝓐 M V ⟨Pi.single ν 1, μ⟩ = w := by
    have hcg : 𝓐 M V ⟨Pi.single ν 1, μ⟩ = 𝓐 M
        (LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1)
        ⟨Pi.single ν 1, μ⟩ :=
      h𝓐.congr M _ _ _ fun l hl ↦ by
        simp only [hV]
        rw [ite_eq_left hl, gaugeTransform_apply, Pi.one_apply, mul_one]
        rfl
    have e1 : g (torusBlockCenter L M (Pi.single ν 1)) = 1 := hg1 _ fun h ↦ by
      rw [torusBlockIndex_torusBlockCenter, Pi.single_eq_of_ne hμν.ne] at h
      exact h01 h.1
    have e2 : g (torusBlockCenter L M (Pi.single ν 1 + Pi.single μ 1)) = w⁻¹ := hgw _
      (by rw [torusBlockIndex_torusBlockCenter, Pi.add_apply, Pi.single_eq_of_ne hμν.ne,
        Pi.single_eq_same, zero_add])
      (by rw [torusBlockIndex_torusBlockCenter, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hνμ, add_zero])
    rw [hcg, h𝓐.gaugeTransform M g 1, h𝓐.map_one M, gaugeTransform_apply, Pi.one_apply, mul_one]
    simp only [Function.comp_apply, LatticeLink.target]
    rw [e1, e2, one_mul, inv_inv]
  refine ⟨V, fun l ↦ ?_, ?_⟩
  · simp only [hV]
    split_ifs with h3
    · rcases hgv l.site with h1 | h1 <;> rcases hgv (l.site + Pi.single l.dir 1) with h2 | h2 <;>
        rw [h1, h2]
      · rw [inv_one, mul_one, show ((1 : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) = 1
          from rfl, sub_self, norm_zero]
        exact norm_nonneg _
      · simp only [one_mul, inv_inv, le_refl]
      · rw [inv_one, mul_one]
        exact (Matrix.specialUnitaryGroup.norm_coe_inv_sub_one w).le
      · rw [mul_inv_cancel, show ((1 : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) = 1
          from rfl, sub_self, norm_zero]
        exact norm_nonneg _
    · rw [show ((1 : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) = 1 from rfl, sub_self,
        norm_zero]
      exact norm_nonneg _
  · simp only [plaquetteHolonomy, squareHolonomy, zero_add]
    rw [hA1, hA2, hA3, hA4]
    simp

/-- **The non-vacuous instance of (7) for the data at a level `j ≥ 1`, for every member**
(`SU(2)`, depth `K = 1`, `m = 1`): with the constants `C₀`, `ϖ₀` of
`IsBlockAverage.exists_norm_mixedHolonomyOf_mixedData_sub_one_le`, on every torus of side
`N ≥ max M₀ 3`, the sequence `Ω` with `Ω_0 = Ω_1 =` the torus (`truncatedDomains` of the constant
sequence at depth `1`) is a domain sequence of separation `2 d L` with `Ω_1 ≠ ∅`, and there are
`θ > 0` and an `SU(2)` field `V` of the finest torus whose plaquettes are within `θ` of `1` and
NOT all `1`, such that at the plaquette `⟨0, μ, ν⟩` of `Λ_1` (level `0`, a mixed plaquette) the
mixed holonomy of the data of `V` by `𝓐` is NOT `1` and is within `L²θ + 2C₀(L²θ)²` of `1`: the
theorem bounds a non-zero quantity at a level `j ≥ 1`. The value is `w⁻¹`
(`exists_plaquetteHolonomy_eq_inv_of_sheet`); that `V` is not flat follows from the theorem itself
at `θ = 0`. -/
theorem IsBlockAverage.exists_nonflat_norm_mixedHolonomyOf_mixedData_levelOne
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) (hL : 2 ≤ L) {μ ν : ι} (hμν : μ < ν) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (N : ℕ) [NeZero N], M₀ ≤ N → 3 ≤ N →
      ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1))) (V : LevelField ι (Fin 2) L N 1) (θ : ℝ),
        Ω = LargeField.truncatedDomains (fun _ ↦ univ) 1 ∧
        IsDomainSequence L N 1 1 (2 * (Fintype.card ι : ℝ) * L) Ω ∧ Ω 1 ≠ ∅ ∧ 0 < θ ∧
        (∀ q : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ θ) ∧
        (∃ q : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
          plaquetteHolonomy (Pi.single · 1) V q ≠ 1) ∧
        LargeField.IsMixedPlaquette Ω 0 ⟨0, μ, ν, hμν⟩ ∧
        0 < ‖((LargeField.mixedHolonomyOf Ω
            (fun i b ↦ LargeField.mixedData Ω V i b
              fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)
            (fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W) 0
            ⟨0, μ, ν, hμν⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
              Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ∧
        ‖((LargeField.mixedHolonomyOf Ω
            (fun i b ↦ LargeField.mixedData Ω V i b
              fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)
            (fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W) 0
            ⟨0, μ, ν, hμν⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
              Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          (L : ℝ) ^ 2 * θ + 2 * C₀ * ((L : ℝ) ^ 2 * θ) ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, H⟩ := h𝓐.exists_norm_mixedHolonomyOf_mixedData_sub_one_le hL
  refine ⟨C₀, hC₀, fun N _ hM hN3 ↦ ?_⟩
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
      Ω = LargeField.truncatedDomains (fun _ ↦ univ) 1 := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ,
      δ = min (1 / (3 * (C₀ + 1) * (L : ℝ) ^ 2)) (ϖ₀ / (2 * (L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨w, hw0, hwδ⟩ :=
    Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt (show 0 < δ / 4 by linarith)
  obtain ⟨V, hVl, hval⟩ : ∃ V : LevelField ι (Fin 2) L N 1,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
        ‖((V l : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ‖(w : Matrix (Fin 2) (Fin 2) ℂ) - 1‖) ∧
      plaquetteHolonomy (Pi.single · 1) (𝓐 N V)
        (⟨0, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod N) ι) = w⁻¹ :=
    h𝓐.exists_plaquetteHolonomy_eq_inv_of_sheet hμν (M := N) (by omega) w
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 4 * ‖(w : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    linarith
  have hθδ : θ ≤ δ := by
    rw [hθ]
    linarith
  have hθ1 : θ * (3 * (C₀ + 1) * (L : ℝ) ^ 2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (by
      exact hθδ.trans (by rw [hδ]; exact min_le_left _ _))
  have hθ2 : θ * (2 * (L : ℝ) ^ 2) ≤ ϖ₀ :=
    (le_div_iff₀ (by positivity)).1 (hθδ.trans (by rw [hδ]; exact min_le_right _ _))
  have hpow : (L : ℝ) ^ (2 * 1) = (L : ℝ) ^ 2 := by norm_num
  have hCθ : C₀ * ((L : ℝ) ^ (2 * 1) * θ) ≤ 1 / 3 := by
    rw [hpow]
    nlinarith [mul_nonneg hL0.le hθ0.le]
  have hϖθ : 2 * ((L : ℝ) ^ (2 * 1) * θ) ≤ ϖ₀ := by
    rw [hpow]
    linarith
  have hbound : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ θ := by
    intro q
    have h := norm_coe_squareHolonomy_sub_one_le (Pi.single · 1)
      (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (V l)) q.site q.dir1 q.dir2
    have hmap : Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) V q) =
        squareHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (V l))
          q.site q.dir1 q.dir2 := by
      simp only [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [← hmap] at h
    simp only [Matrix.specialUnitaryGroup.coe_toUnitary] at h
    rw [hθ]
    linarith [hVl ⟨q.site, q.dir1⟩, hVl ⟨q.site + Pi.single q.dir1 1, q.dir2⟩,
      hVl ⟨q.site + Pi.single q.dir2 1, q.dir1⟩, hVl ⟨q.site, q.dir2⟩]
  have hseq : IsDomainSequence L N 1 1 (2 * (Fintype.card ι : ℝ) * L) Ω := by
    rw [hΩ]
    exact LargeField.isDomainSequence_truncatedDomains
      ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ Finset.mem_univ y,
        fun _ _ x hx ↦ absurd (Finset.mem_univ x) hx⟩ 1
  have hm : ∀ j, 1 < j → Ω j = ∅ := fun j hj ↦ by
    rw [hΩ]
    simp only [LargeField.truncatedDomains]
    exact ite_eq_right (by omega)
  have hp : LargeField.IsMixedPlaquette Ω (0 : Fin (1 + 1)) ⟨0, μ, ν, hμν⟩ := by
    unfold LargeField.IsMixedPlaquette
    refine ⟨Or.inl (Finset.mem_image.2 ⟨torusBlockCenter L N 0, ?_, ?_⟩), Or.inl rfl⟩
    · rw [hΩ]
      simp only [LargeField.truncatedDomains, Fin.val_zero, Nat.sub_zero, le_refl, ite_true]
      exact Finset.mem_univ _
    · exact (towerIndex_succ_self_eq_torusBlockIndex 0 _).trans
        (torusBlockIndex_torusBlockCenter (L := L) (N := N) 0)
  have hlink : ∀ b : LatticeLink (ι → ZMod (towerSize L N 0)) ι,
      LargeField.mixedLinkOf Ω
        (fun i b ↦ LargeField.mixedData Ω V i b
          fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)
        (fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)
        (0 : Fin (1 + 1)) b = 𝓐 N V b := by
    intro b
    have hb : b ∈ retainedBonds L N 1 Ω (0 : Fin (1 + 1)) := by
      rw [hΩ]
      exact LargeField.mem_retainedBonds_truncatedDomains_univ (K := 1) (m := 0) (by omega) b
    have hself : (fun l ↦ LargeField.finestAverage L N (0 + 1) V l
        fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W) = V :=
      funext fun l ↦ LargeField.finestAverage_self_apply_of_map V l _
    unfold LargeField.mixedLinkOf
    rw [dite_eq_left_of_eq_true (eq_true hb)]
    exact (congrFun (LargeField.finestAverage_succ (K := 1) (i := 0) le_rfl V
      fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W) b).trans
      (congrArg (fun W ↦ 𝓐 N W b) hself)
  have hmix : LargeField.mixedHolonomyOf Ω
      (fun i b ↦ LargeField.mixedData Ω V i b
        fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)
      (fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)
      (0 : Fin (1 + 1)) ⟨0, μ, ν, hμν⟩ = w⁻¹ :=
    (plaquetteHolonomy_congr_of_links fun b _ ↦ hlink b).trans hval
  have hpos : 0 < ‖((w⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
    rw [Matrix.specialUnitaryGroup.norm_coe_inv_sub_one]
    exact hw0
  have hb := H N 1 1 (2 * (Fintype.card ι : ℝ) * L) Ω hseq le_rfl 1 le_rfl hm hM hN3 V θ
    hθ0.le hCθ hϖθ (fun q _ ↦ hbound q) (0 : Fin (1 + 1)) ⟨0, μ, ν, hμν⟩ hp
    (Or.inl (by decide))
  have hpow' : (L : ℝ) ^ (2 * (1 - ((0 : Fin (1 + 1)) : ℕ))) = (L : ℝ) ^ 2 := by simp
  rw [hpow'] at hb
  refine ⟨Ω, V, θ, hΩ, hseq, ?_, hθ0, hbound, ?_, hp, ?_, hb⟩
  · rw [hΩ]
    simp only [LargeField.truncatedDomains, le_refl, ite_true]
    exact Finset.univ_nonempty.ne_empty
  · by_contra hflat
    have hall : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 0 := fun q ↦ by
      have hq : plaquetteHolonomy (Pi.single · 1) V q = 1 :=
        Classical.byContradiction fun h ↦ hflat ⟨q, h⟩
      rw [hq, show ((1 : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1
        from rfl, sub_self, norm_zero]
    have h0 := H N 1 1 (2 * (Fintype.card ι : ℝ) * L) Ω hseq le_rfl 1 le_rfl hm hM hN3 V 0
      le_rfl (by simp) (by simpa using hϖ₀.le) (fun q _ ↦ hall q) (0 : Fin (1 + 1))
      ⟨0, μ, ν, hμν⟩ hp (Or.inl (by decide))
    rw [hmix] at h0
    simp only [mul_zero, zero_pow two_ne_zero, add_zero] at h0
    linarith
  · rw [hmix]
    exact hpos

end LatticeGauge
