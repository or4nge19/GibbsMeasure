/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryRelativeBarycenter
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepCritical
public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter

/-!
# The relative averaged axial gauge on a domain tower

T. Bałaban, CMP 99 (1985) 75, (1.19)–(1.20), with the averaged contour variables of CMP 109 (1987)
249, (0.11): the relative axial gauge relative to an arbitrary background `U₀`. At a site `x` of a
block with centre `y`, the relative contour variables of `g · V` are `V(Γ) g(x)⁻¹ V₀(Γ)⁻¹`, `Γ` in
`G(y, x)`; the right factor `V₀(Γ)⁻¹` depends on `Γ`, so the condition is not a barycenter of one
family. It is solved at each site in `SU(n)` (`Matrix.exists_isExpBarycenter_mul_mul_star`),
uniformly over the finitely many offsets of a block, and the levels are fixed from the coarsest
down, as in the absolute case `U₀ = 1` (`LargeField.exists_axialGauge_of_covariant`).

* `exists_relativeBarycentricGauge`: one level; the gauge is `1` at the block centres and off the
  chosen blocks, and it is unique at each site below a fixed tolerance.
* `LargeField.exists_relativeAxialGauge_of_covariant`: every level of a domain tower, for
  gauge-covariant one-step maps and a contour choice; the gauge is `1` at the lifts of the sites
  `levelSites` of every level and keeps the mixed data.
-/

@[expose] public section

open NormedSpace Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section OneLevel

variable {L N : ℕ}

omit [Fintype ι] in
/-- **The relative contour variable of a gauge transform** is `g(y) V(Γ) g(x')⁻¹ V₀(Γ)⋆`, `y` the
centre of the block of `x` and `x'` the end point of `Γ`. -/
theorem coe_relativeContourVariable_gaugeTransform
    (V₀ V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (g : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) (x : ι → ZMod (L * N))
    (Γ : List (ι × Bool)) :
    ((relativeContourVariable V₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V) x Γ :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      ((g (torusBlockCenter L N (torusBlockIndex L N x)) *
          pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ *
          (g (pathEnd (Pi.single · 1) (torusBlockCenter L N (torusBlockIndex L N x)) Γ))⁻¹ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
      star ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
  simp only [relativeContourVariable, pathHolonomy_toUnitaryField, pathHolonomy_gaugeTransform]
  rfl

variable [NeZero L] [NeZero N] in
/-- A contour of the family of `x`, from the centre of the block of `x`, ends at `x`. -/
theorem pathEnd_torusBlockCenter_of_mem_contourFamily (x : ι → ZMod (L * N))
    {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily (torusBlockOffset L N x)) :
    pathEnd (Pi.single · 1) (torusBlockCenter L N (torusBlockIndex L N x)) Γ = x := by
  rw [pathEnd_of_mem_contourFamily hΓ]
  exact LargeField.torusBlockCenter_add_sum_zsmul x

variable [NeZero L] [NeZero N] in
/-- **The relative contour variable of a gauge transform equal to `1` at the block centre**, along
a contour of the family of `x`: `V(Γ) g(x)⁻¹ V₀(Γ)⋆`. -/
theorem coe_relativeContourVariable_gaugeTransform_of_mem_contourFamily
    (V₀ V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    {g : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ} {x : ι → ZMod (L * N)}
    (hg : g (torusBlockCenter L N (torusBlockIndex L N x)) = 1) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily (torusBlockOffset L N x)) :
    ((relativeContourVariable V₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V) x Γ :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
        ((g x)⁻¹ : Matrix.specialUnitaryGroup n ℂ) *
      star ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
  rw [coe_relativeContourVariable_gaugeTransform, hg, one_mul,
    pathEnd_torusBlockCenter_of_mem_contourFamily x hΓ]
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- **A gauge transform keeps the distance of two transports with a common end point.** -/
theorem norm_coe_pathHolonomy_gaugeTransform_sub {X : Type*} [AddGroup X] (e : ι → X)
    (g : X → Matrix.specialUnitaryGroup n ℂ) (V : LatticeLink X ι → Matrix.specialUnitaryGroup n ℂ)
    (y : X) {Γ₁ Γ₂ : List (ι × Bool)} (h : pathEnd e y Γ₁ = pathEnd e y Γ₂) :
    ‖((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) g V) y Γ₁ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
      ((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) g V) y Γ₂ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ =
      ‖((pathHolonomy e V y Γ₁ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        ((pathHolonomy e V y Γ₂ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ := by
  have hu (a : Matrix.specialUnitaryGroup n ℂ) : (a : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) :=
    (Matrix.mem_specialUnitaryGroup_iff.1 a.2).1
  rw [pathHolonomy_gaugeTransform, pathHolonomy_gaugeTransform, h]
  have hsplit : ((g y * pathHolonomy e V y Γ₁ * (g (pathEnd e y Γ₂))⁻¹ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
      ((g y * pathHolonomy e V y Γ₂ * (g (pathEnd e y Γ₂))⁻¹ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      ((⟨g y, hu _⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
        (((pathHolonomy e V y Γ₁ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy e V y Γ₂ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) *
        ((⟨((g (pathEnd e y Γ₂))⁻¹ : Matrix.specialUnitaryGroup n ℂ), hu _⟩ :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
    simp only [Submonoid.coe_mul]
    noncomm_ring
  rw [hsplit, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

variable (n) in
/-- **The relative averaged axial gauge on one level.** For a contour choice `F` there is `ρ > 0`
such that for every `r > 0` there is `δ > 0`: on every torus `(ℤ/LN)^ι`, for every set `S` of
blocks and all fields `V₀`, `V` whose transports along the contours from the centre of each block
of `S` have diameter below `δ`, a gauge `g`, `1` at the block centres and off the blocks of `S`,
makes `1` an exponential barycenter within `r` of the relative contour variables of `g · V` at
every other site of the blocks of `S`; two gauges `1` at the centres for which `1` is such a
barycenter within `ρ` agree at those sites. -/
theorem exists_relativeBarycentricGauge [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) :
    ∃ ρ > 0, ∀ r > 0, ∃ δ > 0, ∀ (N : ℕ) [NeZero N] (S : Finset (ι → ZMod N))
      (V₀ V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ),
      (∀ x, torusBlockIndex L N x ∈ S → ∀ Γ₁ ∈ F (torusBlockOffset L N x),
        ∀ Γ₂ ∈ F (torusBlockOffset L N x),
          ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ₁ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ₂ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      (∀ x, torusBlockIndex L N x ∈ S → ∀ Γ₁ ∈ F (torusBlockOffset L N x),
        ∀ Γ₂ ∈ F (torusBlockOffset L N x),
          ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ₁ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ₂ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      (∃ g : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, g (torusBlockCenter L N z) = 1) ∧ (∀ x, torusBlockIndex L N x ∉ S → g x = 1) ∧
        ∀ x ∉ Set.range (torusBlockCenter L N), torusBlockIndex L N x ∈ S →
          IsExpBarycenter r (fun Γ : F (torusBlockOffset L N x) ↦
            ((relativeContourVariable V₀ (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) g V) x Γ : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ)) 1) ∧
      ∀ g g' : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, g (torusBlockCenter L N z) = 1) → (∀ z, g' (torusBlockCenter L N z) = 1) →
        ∀ x ∉ Set.range (torusBlockCenter L N), torusBlockIndex L N x ∈ S →
        IsExpBarycenter ρ (fun Γ : F (torusBlockOffset L N x) ↦
          ((relativeContourVariable V₀ (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g V) x Γ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)) 1 →
        IsExpBarycenter ρ (fun Γ : F (torusBlockOffset L N x) ↦
          ((relativeContourVariable V₀ (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g' V) x Γ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)) 1 →
        g x = g' x := by
  classical
  have hne (q : ι → ℤ) : Nonempty ↥(F q) := (hF q).1.coe_sort
  choose ρf hρf H using fun q ↦
    haveI := hne q
    Matrix.exists_isExpBarycenter_mul_mul_star n ↥(F q)
  have hS : (blockOffsets (ι := ι) L).Nonempty :=
    ⟨_, torusBlockOffset_mem_blockOffsets (L := L) (N := 1) (0 : ι → ZMod (L * 1))⟩
  refine ⟨(blockOffsets (ι := ι) L).inf' hS ρf, (Finset.lt_inf'_iff hS).2 fun q _ ↦ hρf q,
    fun r hr ↦ ?_⟩
  choose δf hδf H' using fun q ↦ H q r hr
  refine ⟨(blockOffsets (ι := ι) L).inf' hS δf, (Finset.lt_inf'_iff hS).2 fun q _ ↦ hδf q, ?_⟩
  intro N _ S V₀ V hV₀ hV
  have hsite (x : ι → ZMod (L * N)) (hx : torusBlockIndex L N x ∈ S) :
      ∃ h : Matrix.specialUnitaryGroup n ℂ,
        IsExpBarycenter r (fun Γ : F (torusBlockOffset L N x) ↦
          ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) * (h : Matrix n n ℂ) *
          star ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) 1 ∧
        ∀ h₁ h₂ : Matrix.specialUnitaryGroup n ℂ,
          IsExpBarycenter (ρf (torusBlockOffset L N x)) (fun Γ : F (torusBlockOffset L N x) ↦
            ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) * (h₁ : Matrix n n ℂ) *
            star ((pathHolonomy (Pi.single · 1) V₀
              (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
                Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) 1 →
          IsExpBarycenter (ρf (torusBlockOffset L N x)) (fun Γ : F (torusBlockOffset L N x) ↦
            ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) * (h₂ : Matrix n n ℂ) *
            star ((pathHolonomy (Pi.single · 1) V₀
              (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
                Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) 1 → h₁ = h₂ := by
    have hq := torusBlockOffset_mem_blockOffsets (L := L) (N := N) x
    obtain ⟨⟨h, hh⟩, hu⟩ := H' (torusBlockOffset L N x)
      (fun Γ ↦ pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ)
      (fun Γ ↦ pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ)
      (fun Γ Γ' ↦ (hV x hx Γ Γ.2 Γ' Γ'.2).trans_le (Finset.inf'_le _ hq))
      (fun Γ Γ' ↦ (hV₀ x hx Γ Γ.2 Γ' Γ'.2).trans_le (Finset.inf'_le _ hq))
    exact ⟨h, hh, hu⟩
  choose! hfun hspec using hsite
  obtain ⟨g, hg⟩ : ∃ g : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      g = fun x ↦ if x ∈ Set.range (torusBlockCenter L N) ∨ torusBlockIndex L N x ∉ S then 1
        else (hfun x)⁻¹ := ⟨_, rfl⟩
  have hgc (z : ι → ZMod N) : g (torusBlockCenter L N z) = 1 := by
    rw [hg]
    exact ite_eq_left (Or.inl ⟨z, rfl⟩)
  have hgS (x : ι → ZMod (L * N)) (hx : torusBlockIndex L N x ∉ S) : g x = 1 := by
    rw [hg]
    exact ite_eq_left (Or.inr hx)
  have hgx (x : ι → ZMod (L * N)) (h₁ : x ∉ Set.range (torusBlockCenter L N))
      (h₂ : torusBlockIndex L N x ∈ S) : g x = (hfun x)⁻¹ := by
    rw [hg]
    exact ite_eq_right (not_or.2 ⟨h₁, not_not.2 h₂⟩)
  have hrel (g' : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
      (hg' : ∀ z, g' (torusBlockCenter L N z) = 1) (x : ι → ZMod (L * N)) :
      (fun Γ : F (torusBlockOffset L N x) ↦
        ((relativeContourVariable V₀ (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) g' V) x Γ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ)) = fun Γ : F (torusBlockOffset L N x) ↦
        ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
          (((g' x)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
        star ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
    funext Γ
    exact coe_relativeContourVariable_gaugeTransform_of_mem_contourFamily V₀ V (hg' _)
      ((hF _).2 Γ.2)
  refine ⟨⟨g, hgc, hgS, fun x hx hxS ↦ ?_⟩, fun g₁ g₂ hg₁ hg₂ x hx hxS hb₁ hb₂ ↦ ?_⟩
  · rw [hrel g hgc x, hgx x hx hxS, inv_inv]
    exact (hspec x hxS).1
  · rw [hrel g₁ hg₁ x] at hb₁
    rw [hrel g₂ hg₂ x] at hb₂
    have hq := torusBlockOffset_mem_blockOffsets (L := L) (N := N) x
    exact inv_injective ((hspec x hxS).2 _ _ (hb₁.mono (Finset.inf'_le _ hq))
      (hb₂.mono (Finset.inf'_le _ hq)))

end OneLevel

namespace LargeField

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- A gauge of level `m + 1` equal to `1` at the block centres, lifted to the finest level, is `1`
at the iterated centres of the sites of the levels `i ≤ m`. -/
theorem gauge_towerIndex_levelEmbed_eq_one_of_le {m : ℕ} (hm : m < K)
    {g : (ι → ZMod (towerSize L N (m + 1))) → Matrix.specialUnitaryGroup n ℂ}
    (hgc : ∀ z, g (torusBlockCenter L (towerSize L N m) z) = 1)
    {i : Fin (K + 1)} (hi : (i : ℕ) ≤ m) (c : ι → ZMod (towerSize L N i)) :
    g (towerIndex L N K (m + 1) (levelEmbed L N K i c)) = 1 := by
  have hcomp := levelEmbed_comp (L := L) (N := N) K i ⟨m + 1, by omega⟩ (by simp; omega) c
  have hcs : levelEmbed L N (m + 1) ⟨i, by omega⟩ c =
      torusBlockCenter L (towerSize L N m) (levelEmbed L N m ⟨i, by omega⟩ c) :=
    levelEmbed_castSucc_apply m ⟨i, by omega⟩ c
  rw [hcomp, towerIndex_levelEmbed K ⟨m + 1, by omega⟩, hcs]
  exact hgc _

/-- **A gauge of level `m + 1` equal to `1` at the block centres and off the blocks of
`Ω_{K-m}`, lifted to the finest level, is `1` at the iterated centre of every site of a level `i`
outside `Ω_{K-i+1}`** (not in `levelInnerSites`): on the levels `i ≤ m` these are block centres, on
the levels `i > m` their blocks are not blocks of `Ω_{K-m}`. -/
theorem gauge_towerIndex_levelEmbed_eq_one_of_notMem_levelInnerSites {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {m : ℕ} (hm : m < K)
    {g : (ι → ZMod (towerSize L N (m + 1))) → Matrix.specialUnitaryGroup n ℂ}
    (hgc : ∀ z, g (torusBlockCenter L (towerSize L N m) z) = 1)
    (hgS : ∀ x, torusBlockIndex L (towerSize L N m) x ∉ domainCoarseSites Ω m → g x = 1)
    {i : Fin (K + 1)} {c : ι → ZMod (towerSize L N i)} (hc : c ∉ levelInnerSites L N K Ω i) :
    g (towerIndex L N K (m + 1) (levelEmbed L N K i c)) = 1 := by
  have hL := NeZero.pos L
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  by_cases hi : (i : ℕ) ≤ m
  · exact gauge_towerIndex_levelEmbed_eq_one_of_le hm hgc hi c
  · push Not at hi
    have hxc : towerIndex L N K i (levelEmbed L N K i c) = c := towerIndex_levelEmbed K i c
    refine hgS _ fun h ↦ hc ?_
    obtain ⟨x', hx', hx'eq⟩ := mem_image.1 h
    have h₁ : towerIndex L N K m (levelEmbed L N K i c) = towerIndex L N K m x' := by
      rw [hx'eq, torusBlockIndex_towerIndex_succ (by omega)]
    have hxΩ : levelEmbed L N K i c ∈ Ω (K - m) :=
      hΩ.mem_of_blockCorner_eq hL (Nat.sub_le _ _) ((towerIndex_eq_iff (by omega)).1 h₁.symm) hx'
    have hx0 : levelEmbed L N K i c ∈ Ω 0 := hΩ.antitone_le (Nat.zero_le _) (Nat.sub_le _ _) hxΩ
    have hlay := (hΩ.mem_iff_le_layer (Nat.sub_le K m) hx0).1 hxΩ
    have hin := (mem_levelInnerSites_towerIndex_iff hΩ hiK (levelEmbed L N K i c)).2
      ⟨hx0, by omega⟩
    rwa [hxc] at hin

/-- **The average of a lifted gauge transform** on level `m` is the gauge transform of the
average, for gauge-covariant one-step maps `A`. -/
theorem finestAverage_gaugeTransform_comp_towerIndex_of_covariant
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {m : ℕ} (hm : m ≤ K) (g : (ι → ZMod (towerSize L N m)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N K) :
    (fun b ↦ finestAverage L N m (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (g ∘ towerIndex L N K m) U) b A) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g
        (fun b ↦ finestAverage L N m U b A) := by
  rw [finestAverage_gaugeTransform_of_covariant hA hm]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [towerLift_eq_levelEmbed hm]
  exact congrArg g (towerIndex_levelEmbed K ⟨m, by omega⟩ z)

/-- **A lifted gauge of level `m + 1` equal to `1` at the block centres keeps the averages on the
levels `i ≤ m`**, for gauge-covariant one-step maps `A`. -/
theorem finestAverage_gaugeTransform_comp_towerIndex_of_le_of_covariant
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {m i : ℕ} (hm : m < K) (hi : i ≤ m)
    {g : (ι → ZMod (towerSize L N (m + 1))) → Matrix.specialUnitaryGroup n ℂ}
    (hgc : ∀ z, g (torusBlockCenter L (towerSize L N m) z) = 1) (U : LevelField ι n L N K) :
    (fun b ↦ finestAverage L N i (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (g ∘ towerIndex L N K (m + 1)) U) b A) =
      fun b ↦ finestAverage L N i U b A := by
  have h1 : (g ∘ towerIndex L N K (m + 1)) ∘ towerLift L N K i = 1 := by
    funext z
    simp only [Function.comp_apply, Pi.one_apply]
    rw [towerLift_eq_levelEmbed (by omega)]
    exact gauge_towerIndex_levelEmbed_eq_one_of_le hm hgc (i := ⟨i, by omega⟩) hi z
  rw [finestAverage_gaugeTransform_of_covariant hA (by omega), h1, gaugeTransform_one]

variable (n) in
/-- **The relative averaged axial gauge on a domain tower** (CMP 99 (1985) 75, (1.19)–(1.20), with
the averaged contour variables of CMP 109 (0.11)), for a contour choice `F` and gauge-covariant
one-step maps `A`: for every `r > 0` there is `δ > 0`, uniform in the torus, the depth, the domain
sequence, the maps and the fields, such that if the transports of the `A`-averages of `U₀` and `U`
along the contours from the centres of the blocks of `Ω_{K-m}` have diameter below `δ` on every
level, some `u · U`, with `u = 1` at the lifts of the sites `levelSites` of every level and with
the `A`-mixed data of `U`, makes `1` an exponential barycenter within `r` of the relative contour
variables of the averages of `u · U` and `U₀` at every non-centre site of every block of
`Ω_{K-m}`, on every level `m + 1 ≤ K`. -/
theorem exists_relativeAxialGauge_of_covariant {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) :
    ∀ r > 0, ∃ δ > 0, ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j),
      (∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
        (U : LevelField ι n L N (j + 1)),
        A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ torusBlockCenter L (towerSize L N j)) (A j U)) →
      ∀ U₀ U : LevelField ι n L N K,
      (∀ m < K, ∀ x : ι → ZMod (L * towerSize L N m),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        ∀ Γ₁ ∈ F (torusBlockOffset L (towerSize L N m) x),
        ∀ Γ₂ ∈ F (torusBlockOffset L (towerSize L N m) x),
          ‖((pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (m + 1) U₀ b A)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₁ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (m + 1) U₀ b A)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₂ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      (∀ m < K, ∀ x : ι → ZMod (L * towerSize L N m),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        ∀ Γ₁ ∈ F (torusBlockOffset L (towerSize L N m) x),
        ∀ Γ₂ ∈ F (torusBlockOffset L (towerSize L N m) x),
          ‖((pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (m + 1) U b A)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₁ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (m + 1) U b A)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₂ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
        (fun i b ↦ mixedData Ω (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) u U) i b A) = (fun i b ↦ mixedData Ω U i b A) ∧
        ∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
          torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
          IsExpBarycenter r (fun Γ : F (torusBlockOffset L (towerSize L N m) x) ↦
            ((relativeContourVariable (L := L) (N := towerSize L N m)
              (fun b ↦ finestAverage L N (m + 1) U₀ b A)
              (fun b ↦ finestAverage L N (m + 1) (gaugeTransform LatticeLink.site
                (LatticeLink.target (Pi.single · 1)) u U) b A) x Γ :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1 := by
  intro r hr
  obtain ⟨ρ, -, H⟩ := exists_relativeBarycentricGauge n (L := L) hF
  obtain ⟨δ, hδ, Hδ⟩ := H r hr
  refine ⟨δ, hδ, ?_⟩
  intro N K M _ ϱ Ω hΩ A hA U₀ U hU₀ hU
  suffices h : ∀ j, ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
      (fun i b ↦ mixedData Ω (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u U) i b A) = (fun i b ↦ mixedData Ω U i b A) ∧
      ∀ m < j, m < K → ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        IsExpBarycenter r (fun Γ : F (torusBlockOffset L (towerSize L N m) x) ↦
          ((relativeContourVariable (L := L) (N := towerSize L N m)
            (fun b ↦ finestAverage L N (m + 1) U₀ b A)
            (fun b ↦ finestAverage L N (m + 1) (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) u U) b A) x Γ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1 by
    obtain ⟨u, h1, h2, h3⟩ := h K
    exact ⟨u, h1, h2, fun m hm ↦ h3 m hm hm⟩
  intro j
  induction j with
  | zero => exact ⟨1, fun _ _ _ _ ↦ rfl, by rw [gaugeTransform_one],
      fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
  | succ j ih =>
    obtain ⟨u, hu1, hu2, hu3⟩ := ih
    by_cases hj : j < K
    · have hdiam : ∀ x : ι → ZMod (L * towerSize L N j),
          torusBlockIndex L (towerSize L N j) x ∈ domainCoarseSites Ω j →
          ∀ Γ₁ ∈ F (torusBlockOffset L (towerSize L N j) x),
          ∀ Γ₂ ∈ F (torusBlockOffset L (towerSize L N j) x),
            ‖((pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (j + 1)
                (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b A)
                (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) x))
                Γ₁ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
              ((pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (j + 1)
                (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b A)
                (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) x))
                Γ₂ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ := by
        intro x hx Γ₁ h₁ Γ₂ h₂
        rw [finestAverage_gaugeTransform_of_covariant hA (by omega) u U]
        exact (norm_coe_pathHolonomy_gaugeTransform_sub (Pi.single · 1)
          (u ∘ towerLift L N K (j + 1)) (fun b ↦ finestAverage L N (j + 1) U b A) _
            ((pathEnd_torusBlockCenter_of_mem_contourFamily x ((hF _).2 h₁)).trans
              (pathEnd_torusBlockCenter_of_mem_contourFamily x ((hF _).2 h₂)).symm)).trans_lt
          (hU j hj x hx Γ₁ h₁ Γ₂ h₂)
      obtain ⟨⟨g, hgc, hgS, hgb⟩, -⟩ := Hδ (towerSize L N j) (domainCoarseSites Ω j)
        (fun b ↦ finestAverage L N (j + 1) U₀ b A)
        (fun b ↦ finestAverage L N (j + 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u U) b A) (hU₀ j hj) hdiam
      refine ⟨(g ∘ towerIndex L N K (j + 1)) * u, fun i hi z hz ↦ ?_, ?_,
        fun m hm hmK x hx hxd ↦ ?_⟩
      · have h1 : g (towerIndex L N K (j + 1) (towerLift L N K i z)) = 1 := by
          rw [towerLift_eq_levelEmbed hi]
          exact gauge_towerIndex_levelEmbed_eq_one_of_notMem_levelInnerSites hΩ hj hgc hgS
            (i := ⟨i, by omega⟩) (notMem_levelInnerSites_of_mem_levelSites hΩ hi hz)
        change g (towerIndex L N K (j + 1) (towerLift L N K i z)) * u (towerLift L N K i z) = 1
        rw [h1, hu1 i hi z hz, one_mul]
      · have hmd : (fun i b ↦ mixedData Ω (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) (g ∘ towerIndex L N K (j + 1))
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) i b A) =
            fun i b ↦ mixedData Ω (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) u U) i b A :=
          mixedData_gaugeTransform_eq_of_covariant hA _ _ fun i b hb ↦ by
            simp only [towerLift_eq_levelEmbed (Nat.le_of_lt_succ i.2)]
            obtain ⟨-, h₂, h₃⟩ := mem_retainedBonds.1 hb
            exact ⟨gauge_towerIndex_levelEmbed_eq_one_of_notMem_levelInnerSites hΩ hj hgc hgS h₂,
              gauge_towerIndex_levelEmbed_eq_one_of_notMem_levelInnerSites hΩ hj hgc hgS h₃⟩
        rw [gaugeTransform_mul, hmd, hu2]
      · rw [gaugeTransform_mul]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · have e := finestAverage_gaugeTransform_comp_towerIndex_of_le_of_covariant hA hj
            (by omega : m + 1 ≤ j) hgc
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
          refine (congrArg (fun V : LatticeLink (ι → ZMod (L * towerSize L N m)) ι →
              Matrix.specialUnitaryGroup n ℂ ↦
            IsExpBarycenter r (fun Γ : F (torusBlockOffset L (towerSize L N m) x) ↦
              ((relativeContourVariable (L := L) (N := towerSize L N m)
                (fun b ↦ finestAverage L N (m + 1) U₀ b A) V x Γ :
                  unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1) e).mpr ?_
          exact hu3 m hm hmK x hx hxd
        · have e := finestAverage_gaugeTransform_comp_towerIndex_of_covariant hA
            (by omega : m + 1 ≤ K) g
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
          refine (congrArg (fun V : LatticeLink (ι → ZMod (L * towerSize L N m)) ι →
              Matrix.specialUnitaryGroup n ℂ ↦
            IsExpBarycenter r (fun Γ : F (torusBlockOffset L (towerSize L N m) x) ↦
              ((relativeContourVariable (L := L) (N := towerSize L N m)
                (fun b ↦ finestAverage L N (m + 1) U₀ b A) V x Γ :
                  unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1) e).mpr ?_
          exact hgb x hx hxd
    · exact ⟨u, hu1, hu2, fun m hm hmK ↦ hu3 m (by omega) hmK⟩

variable (n) in
/-- **The relative averaged axial gauge `IsDomainRelativeAxial`** (the double-contour average and
the whole contour family): for every `r > 0` there is `δ > 0`, uniform in the torus, the depth, the
domain sequence and the fields, such that if the transports of the averages of `U₀` and `U` along
the contours from the centres of the blocks of `Ω_{K-m}` have diameter below `δ` on every level,
some `u · U`, `u = 1` at the lifts of the sites `levelSites` and with the mixed data of `U`, is in
the relative averaged axial gauge of `U₀` within `r`. -/
theorem exists_isDomainRelativeAxial :
    ∀ r > 0, ∃ δ > 0, ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ U₀ U : LevelField ι n L N K,
      (∀ m < K, ∀ x : ι → ZMod (L * towerSize L N m),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        ∀ Γ₁ ∈ contourFamily (torusBlockOffset L (towerSize L N m) x),
        ∀ Γ₂ ∈ contourFamily (torusBlockOffset L (towerSize L N m) x),
          ‖((pathHolonomy (Pi.single · 1) (finestAverage L N (m + 1) U₀)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₁ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy (Pi.single · 1) (finestAverage L N (m + 1) U₀)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₂ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      (∀ m < K, ∀ x : ι → ZMod (L * towerSize L N m),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        ∀ Γ₁ ∈ contourFamily (torusBlockOffset L (towerSize L N m) x),
        ∀ Γ₂ ∈ contourFamily (torusBlockOffset L (towerSize L N m) x),
          ‖((pathHolonomy (Pi.single · 1) (finestAverage L N (m + 1) U)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₁ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy (Pi.single · 1) (finestAverage L N (m + 1) U)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₂ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
        mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          mixedData Ω U ∧
        IsDomainRelativeAxial r Ω U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) := by
  intro r hr
  obtain ⟨δ, hδ, H⟩ := exists_relativeAxialGauge_of_covariant n (L := L)
    (isContourChoice_contourFamily (ι := ι)) r hr
  refine ⟨δ, hδ, fun N K M _ ϱ Ω hΩ U₀ U hU₀ hU ↦ ?_⟩
  obtain ⟨u, h1, h2, h3⟩ := H N K M ϱ Ω hΩ _
    (fun _ u U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u U) U₀ U hU₀ hU
  exact ⟨u, h1, h2, fun m hm x hx hxd ↦ h3 m hm x hx hxd⟩

end Tower

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.coe_relativeContourVariable_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_relativeContourVariable_gaugeTransform

/-- info:
'LatticeGauge.pathEnd_torusBlockCenter_of_mem_contourFamily' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathEnd_torusBlockCenter_of_mem_contourFamily

/-- info:
'LatticeGauge.coe_relativeContourVariable_gaugeTransform_of_mem_contourFamily' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_relativeContourVariable_gaugeTransform_of_mem_contourFamily

/-- info:
'LatticeGauge.norm_coe_pathHolonomy_gaugeTransform_sub' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_coe_pathHolonomy_gaugeTransform_sub

/-- info:
'LatticeGauge.exists_relativeBarycentricGauge' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_relativeBarycentricGauge

/-- info:
'LatticeGauge.LargeField.gauge_towerIndex_levelEmbed_eq_one_of_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.gauge_towerIndex_levelEmbed_eq_one_of_le

/-- info:
'LatticeGauge.LargeField.gauge_towerIndex_levelEmbed_eq_one_of_notMem_levelInnerSites' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.gauge_towerIndex_levelEmbed_eq_one_of_notMem_levelInnerSites

/-- info:
'LatticeGauge.LargeField.finestAverage_gaugeTransform_comp_towerIndex_of_covariant' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.finestAverage_gaugeTransform_comp_towerIndex_of_covariant

/-- info:
'LatticeGauge.LargeField.finestAverage_gaugeTransform_comp_towerIndex_of_le_of_covariant' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge in
#print axioms LargeField.finestAverage_gaugeTransform_comp_towerIndex_of_le_of_covariant

/-- info:
'LatticeGauge.LargeField.exists_relativeAxialGauge_of_covariant' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_relativeAxialGauge_of_covariant

/-- info:
'LatticeGauge.LargeField.exists_isDomainRelativeAxial' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isDomainRelativeAxial
