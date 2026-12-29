/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatRemainderFirstLeg
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ContourDomain

/-!
# The incoming remainder of the step along the cube lift, at the small polymers of the flow

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison: "Write `B_i(t) = A_i + 𝒞_i + t Z_i(s')`.
prop:rgnl-contour-domains admits all these connections for `|t| ≤ r₁`, as well as
`A_i + t Z_i ∈ R̃_k`" (l.13256–13258) and "Incoming agreement and coefficient locality identify
their values at `(A_i + t Z_i, 𝒞_i)` on every `X ⊆ U_i`" (l.13268–13269), for the incoming
remainder of `chamberActivityLogarithmOf` (the small polymers `smallPolymers (L K') L`, the
extraction signs `polymerLiftSign`, the ordinary generators of the first localization), on a
torus of cubes `(ℤ/L K')³` and a cover of it.

* `Extraction.AgreeOnFlat.map_copyFirstLegMap_remainderFamily_copyLift`: the cube-lift form of
  `AgreeOnFlat.map_copyFirstLegMap_remainderFamily`, at a connected polymer of the smaller torus
  inside the reduction of a flat set `Ỹ` of covering cubes.
* `Extraction.two_mul_abs_sub_lt_of_treeLength_le`: the sites over a set of covering cubes of
  free tree length at most `L` differ by less than half the period `s_c K`, `2 (L + 2) ≤ K`.
* `Extraction.smallPolymers_copy_premises`: inside a flat `Ỹ`, the reductions of a connected set
  of covering cubes to the two tori are small together, and the sites over a set with a small
  reduction satisfy the half-period premise.
* **`map_copyFirstLegMap_incomingRemainder_copyLift`**: the premise `hE` at the small polymers
  of the flow, at any two connection pairs of the domains agreeing on the links meeting `B`.
* **`map_copyFirstLegMap_incomingRemainder_copyLift_contour`**: the same at the shifted
  connections `(A_i + Z_i, 𝒞_i)` of the first localization, the domain membership on both tori
  from `contourDomain_mem` at `t = 1` (`1 ≤ r₁`).
* **`map_chamberLocalInteraction_copyLift_shift_of_agreeOnFlat`**: the premise `hI` of
  `map_chamberFiniteActivity_copyLift_seam` at the incoming remainder read at the connection
  with a link field `a_i` (the seam) subtracted.

HYPOTHESES kept, each the print's own: the incoming agreement on flat polymers (l.13184–13187,
l.13095–13097); the connections in the domains and agreeing on the links meeting `B`
(l.13095–13097; for the shifted connections the fields `A_i ∈ R̃_k^-`, `𝒞_i ∈ 𝔛_k`, `|Z_i|_*`
at most `½ e^{-ε/2}` and `1 ≤ r₁` of prop:rgnl-contour-domains, l.13256–13258); `Ỹ` flat at the
margin of the agreement (l.13066–13068); `K', K'' ≥ 6`. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  SimpleGraph

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer OddCover

namespace Extraction

/-- HYPOTHESES, said first: those of `AgreeOnFlat.map_copyFirstLegMap_remainderFamily` at every
wall-connected subset of a set `Ỹ` of covering cubes flat at the margin `r ≥ 1` on both tori
(`K₁ ∣ K₂`), with `B` over the one-layer enlargement of `Ỹ`.
**The incoming remainders correspond along the cube lift** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13217–13223, l.13268–13269): for a connected polymer `X` of the
smaller torus inside the reduction of `Ỹ` and connection pairs `ζ₁`, `ζ₂` of the domains agreeing
on the links meeting `B`, `map copyFirstLegMap` carries the remainder of the smaller torus at
`X`, `ζ₁` to that of the top torus at the cube lift of `X`, `ζ₂`
(`connected_induce_image_latticeProj_iff`, `exists_subset_image_latticeProj_eq_image_copyLift`). -/
theorem AgreeOnFlat.map_copyFirstLegMap_remainderFamily_copyLift
    {sc r K₁ K₂ N₁ N₂ Nu₁ Nu₂ : ℕ} [NeZero sc] [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂]
    [NeZero Nu₁] [NeZero Nu₂] (hN₁ : sc * K₁ = N₁) (hN₂ : sc * K₂ = N₂) (hN : N₁ ∣ N₂)
    (hNu : Nu₁ ∣ Nu₂) (hK : K₁ ∣ K₂) {s : Type*} [Fintype s]
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))]
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))}
    {E₁ : Finset (Fin 3 → ZMod K₁) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)}
    {E₂ : Finset (Fin 3 → ZMod K₂) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)}
    (h : AgreeOnFlat sc r E₁ E₂) (h0₁ : 0 ∈ dom₁) (h0₂ : 0 ∈ dom₂) (hr : 1 ≤ r)
    {Yt : Finset (Fin 3 → ℤ)}
    (hflat : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + (r : ℤ) < (K₁ : ℤ) ∧
      |x μ - y μ| + (r : ℤ) < (K₂ : ℤ))
    (Bu : Finset (Fin 3 → ℤ)) {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) (h2 : 2 * sc < N₁)
    {𝒮₁ : Finset (Finset (Fin 3 → ZMod K₁))} {𝒮₂ : Finset (Finset (Fin 3 → ZMod K₂))}
    (h𝒮 : ∀ t ⊆ Yt, ((cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected →
      (t.image (latticeProj K₁) ∈ 𝒮₁ ↔ t.image (latticeProj K₂) ∈ 𝒮₂))
    (hsmall₁ : ∀ t ⊆ Yt, t.image (latticeProj K₁) ∈ 𝒮₁ → ∀ z z', latticeCoarse sc z ∈ t →
      latticeCoarse sc z' ∈ t → ∀ μ, 2 * |z μ - z' μ| < sc * K₁)
    (hsmall₂ : ∀ t ⊆ Yt, t.image (latticeProj K₂) ∈ 𝒮₂ → ∀ z z', latticeCoarse sc z ∈ t →
      latticeCoarse sc z' ∈ t → ∀ μ, 2 * |z μ - z' μ| < sc * K₂)
    (ν : ℝ) (ζ₁ : dom₁) (ζ₂ : dom₂)
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
      l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        ζ₁.1.1 (linkLatticeProj N₁ l) = ζ₂.1.1 (linkLatticeProj N₂ l) ∧
          ζ₁.1.2 (linkLatticeProj N₁ l) = ζ₂.1.2 (linkLatticeProj N₂ l))
    {X : Finset (Fin 3 → ZMod K₁)} (hX : X ⊆ Yt.image (latticeProj K₁))
    (hXc : X ∈ connectedPolymers K₁) :
    ExteriorAlgebra.map (copyFirstLegMap hN hNu Bu B sc s)
        (remainderFamily (fun v : ChamberSite N₁ ↦ cubeIndex sc K₁ v.1)
          (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 0) (ordinaryGen N₁ sc s (Fin 3 → ZMod Nu₁) 1)
          𝒮₁ ν (polymerLiftSign sc K₁) 0
          (fun Y ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg N₁ sc s → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))))
            (extendFamily dom₁ E₁ Y ζ)) X ζ₁.1) =
      remainderFamily (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1)
        (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 0) (ordinaryGen N₂ sc s (Fin 3 → ZMod Nu₂) 1)
        𝒮₂ ν (polymerLiftSign sc K₂) 0
        (fun Y ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg N₂ sc s → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))))
          (extendFamily dom₂ E₂ Y ζ)) (X.image (copyLift hK Yt)) ζ₂.1 := by
  have hr' : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hspan : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + 1 < (K₁ : ℤ) := fun x hx y hy μ ↦ by
    have h1 := (hflat x hx y hy μ).1
    linarith
  have hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ)) :=
    injOn_latticeProj_of_abs_sub_add_one_lt hspan
  obtain ⟨Xt, hXtY, rfl, hXt₂⟩ := exists_subset_image_latticeProj_eq_image_copyLift hK hinj hX
  have hXtc : ((cubeWallGraph (Fin 3) ℤ).induce (Xt : Set (Fin 3 → ℤ))).Connected :=
    (connected_induce_image_latticeProj_iff hspan hXtY).1 (mem_connectedPolymers.1 hXc)
  rw [← hXt₂]
  exact AgreeOnFlat.map_copyFirstLegMap_remainderFamily hN₁ hN₂ hN hNu h h0₁ h0₂ hXtc
    (fun x hx y hy μ ↦ hflat x (hXtY hx) y (hXtY hy) μ) (h𝒮 Xt hXtY hXtc) (hsmall₁ Xt hXtY)
    (hsmall₂ Xt hXtY) Bu hB (fun z y hy hz ↦ hBY z y (hXtY hy) hz) h2 ν ζ₁ ζ₂ hζ

/-- **The sites over a set of covering cubes of small free tree length lie within half a period**
(the extraction signs are those of one lift, [RN1, eq:rg-local-extractions]): for cubes of side
`s_c` and `2 (L + 2) ≤ K`, if the free tree length of a set `Z` of covering cubes is at most `L`,
two sites over `Z` differ by less than half of the period `s_c K` in every coordinate
(`abs_sub_add_lt_of_treeLength_add_lt`, `abs_sub_add_one_le_of_latticeCoarse`). The form at a
given set of covering cubes of `exists_image_latticeProj_eq_of_size_le`
(`Renormalization/ChamberLatticeSign`), which gives one such lift of a small torus polymer. -/
theorem two_mul_abs_sub_lt_of_treeLength_le {sc L K : ℕ} [NeZero sc] (hK : 2 * (L + 2) ≤ K)
    {Z : Finset (Fin 3 → ℤ)}
    (hZL : treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ (L : ℝ≥0∞))
    {z z' : Fin 3 → ℤ} (hz : latticeCoarse sc z ∈ Z) (hz' : latticeCoarse sc z' ∈ Z)
    (μ : Fin 3) : 2 * |z μ - z' μ| < (sc : ℤ) * (K : ℤ) := by
  have htl : treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) + 1 +
      ((0 : ℕ) : ENNReal) < ((L + 2 : ℕ) : ENNReal) :=
    (add_le_add_three hZL le_rfl le_rfl).trans_lt
      (by exact_mod_cast (by omega : L + 1 < L + 2))
  have hab := abs_sub_add_lt_of_treeLength_add_lt hz hz' μ htl
  push_cast at hab
  have hab' : |latticeCoarse sc z μ - latticeCoarse sc z' μ| ≤ (L : ℤ) + 1 :=
    Int.le_of_lt_add_one (by linarith)
  have e₀ := abs_sub_add_one_le_of_latticeCoarse (L := sc) (z := z) (z' := z') μ
  have hq : (0 : ℤ) ≤ (sc : ℤ) := Int.natCast_nonneg _
  have e₃ := mul_le_mul_of_nonneg_left hab' hq
  have e₄ : (2 : ℤ) * ((L : ℤ) + 2) ≤ (K : ℤ) := by exact_mod_cast hK
  have e₅ := mul_le_mul_of_nonneg_left e₄ hq
  linarith

/-- **The small polymers of the flow along the common lift** (QED3.tex 31a47c5 l.13217–13219, "On
small polymers the common constant and quadratic coefficients, volume and measure identify"): for
`K', K'' ≥ 6` and a set `Ỹ` of covering cubes flat at a margin `r ≥ 1` on the tori of cubes
`(ℤ/L K')³`, `(ℤ/L K'')³`, the reductions of a wall-connected `t ⊆ Ỹ` are small on both tori or
on neither (`image_mem_smallPolymers_iff`: both say that the free tree length of `t` is at most
`L`), and the sites over a `t ⊆ Ỹ` with a small reduction differ by less than half the period
(`two_mul_abs_sub_lt_of_treeLength_le`). These are the smallness premises of
`AgreeOnFlat.map_copyFirstLegMap_remainderFamily_copyLift` at `smallPolymers (L K) L`. -/
theorem smallPolymers_copy_premises {L K' K'' sc r : ℕ} [NeZero L] [NeZero K'] [NeZero K'']
    [NeZero sc] (hK' : 6 ≤ K') (hK'' : 6 ≤ K'') (hr : 1 ≤ r) {Yt : Finset (Fin 3 → ℤ)}
    (hflat : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + (r : ℤ) < ((L * K' : ℕ) : ℤ) ∧
      |x μ - y μ| + (r : ℤ) < ((L * K'' : ℕ) : ℤ)) :
    (∀ t ⊆ Yt, ((cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected →
      (t.image (latticeProj (L * K')) ∈ smallPolymers (L * K') L ↔
        t.image (latticeProj (L * K'')) ∈ smallPolymers (L * K'') L)) ∧
    (∀ t ⊆ Yt, t.image (latticeProj (L * K')) ∈ smallPolymers (L * K') L → ∀ z z',
      latticeCoarse sc z ∈ t → latticeCoarse sc z' ∈ t → ∀ μ,
        2 * |z μ - z' μ| < (sc : ℤ) * ((L * K' : ℕ) : ℤ)) ∧
    ∀ t ⊆ Yt, t.image (latticeProj (L * K'')) ∈ smallPolymers (L * K'') L → ∀ z z',
      latticeCoarse sc z ∈ t → latticeCoarse sc z' ∈ t → ∀ μ,
        2 * |z μ - z' μ| < (sc : ℤ) * ((L * K'' : ℕ) : ℤ) := by
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hr' : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hlt : ∀ K : ℕ, 6 ≤ K → 2 * ((L : ℝ≥0∞) + 1) < ((L * K : ℕ) : ℝ≥0∞) := fun K hK ↦ by
    norm_cast
    nlinarith
  have h2K : ∀ K : ℕ, 6 ≤ K → 2 * (L + 2) ≤ L * K := fun K hK ↦ by nlinarith
  have hspan₁ : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + 1 < ((L * K' : ℕ) : ℤ) :=
    fun x hx y hy μ ↦ by
      have h1 := (hflat x hx y hy μ).1
      linarith
  have hspan₂ : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + 1 < ((L * K'' : ℕ) : ℤ) :=
    fun x hx y hy μ ↦ by
      have h1 := (hflat x hx y hy μ).2
      linarith
  refine ⟨fun t _ htc ↦ (image_mem_smallPolymers_iff (hlt K' hK') htc).trans
    (image_mem_smallPolymers_iff (hlt K'' hK'') htc).symm, fun t ht hts z z' hz hz' μ ↦ ?_,
    fun t ht hts z z' hz hz' μ ↦ ?_⟩
  · have htc := (connected_induce_image_latticeProj_iff hspan₁ ht).1 (mem_smallPolymers.1 hts).1
    exact two_mul_abs_sub_lt_of_treeLength_le (h2K K' hK')
      ((image_mem_smallPolymers_iff (hlt K' hK') htc).1 hts) hz hz' μ
  · have htc := (connected_induce_image_latticeProj_iff hspan₂ ht).1 (mem_smallPolymers.1 hts).1
    exact two_mul_abs_sub_lt_of_treeLength_le (h2K K'' hK'')
      ((image_mem_smallPolymers_iff (hlt K'' hK'') htc).1 hts) hz hz' μ

end Extraction

/-- HYPOTHESES, said first: the incoming activities `𝓔₁`, `𝓔₂` on the tori of side `L^k N_i`
(cubes of side `s_c`, `(ℤ/L K')³` and `(ℤ/L K'')³`, `K' ∣ K''`, `N₁ ∣ N₂`, `K', K'' ≥ 6`) agree on
flat polymers at a margin `r ≥ 1`, with the zero pairs in the domains; `Ỹ` is flat at the margin
`r` on both tori; `B` reduces injectively to the smaller torus and contains the sites over the
one-layer enlargement of `Ỹ`, `2 s_c < L^k N₁`; `ζ₁`, `ζ₂` are connection pairs of the domains
whose lifts agree on the links meeting `B`.
**The incoming remainder of the step along the cube lift** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13217–13223, l.13268–13269): for a connected polymer `X` inside the
reduction of `Ỹ`, `map copyFirstLegMap` carries the remainder of the smaller torus at `X`, `ζ₁`
(the small polymers `smallPolymers (L K') L` of the flow, the extraction signs, the ordinary
generators of the first localization) to that of the top torus at the cube lift of `X`, `ζ₂`.
The smallness premises of `AgreeOnFlat.map_copyFirstLegMap_remainderFamily_copyLift` are
`smallPolymers_copy_premises`. -/
theorem map_copyFirstLegMap_incomingRemainder_copyLift {L k N₁ N₂ K' K'' sc r : ℕ} [NeZero L]
    [NeZero N₁] [NeZero N₂] [NeZero K'] [NeZero K''] [NeZero sc] (h : K' ∣ K'') (hN : N₁ ∣ N₂)
    (hN₁ : sc * (L * K') = L ^ k * N₁) (hN₂ : sc * (L * K'') = L ^ k * N₂) (hK' : 6 ≤ K')
    (hK'' : 6 ≤ K'') {s : Type*} [Fintype s]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ))}
    {𝓔₁ : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N₁) sc s ×ₗ Fin 2 → ℂ)}
    {𝓔₂ : Finset (Fin 3 → ZMod (L * K'')) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N₂) sc s ×ₗ Fin 2 → ℂ)}
    (hagree : AgreeOnFlat sc r 𝓔₁ 𝓔₂) (h0₁ : 0 ∈ dom₁) (h0₂ : 0 ∈ dom₂) (hr : 1 ≤ r)
    {Yt : Finset (Fin 3 → ℤ)}
    (hflat : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + (r : ℤ) < ((L * K' : ℕ) : ℤ) ∧
      |x μ - y μ| + (r : ℤ) < ((L * K'' : ℕ) : ℤ))
    (Bu : Finset (Fin 3 → ℤ)) {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (h2 : 2 * sc < L ^ k * N₁) (ν' : ℝ) (ζ₁ : dom₁) (ζ₂ : dom₂)
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
      l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        ζ₁.1.1 (linkLatticeProj (L ^ k * N₁) l) = ζ₂.1.1 (linkLatticeProj (L ^ k * N₂) l) ∧
          ζ₁.1.2 (linkLatticeProj (L ^ k * N₁) l) = ζ₂.1.2 (linkLatticeProj (L ^ k * N₂) l))
    {X : Finset (Fin 3 → ZMod (L * K'))} (hX : X ⊆ Yt.image (latticeProj (L * K')))
    (hXc : X ∈ connectedPolymers (L * K')) :
    ExteriorAlgebra.map (copyFirstLegMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s)
        (remainderFamily (fun x : ChamberSite (L ^ k * N₁) ↦ cubeIndex sc (L * K') x.1)
          (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 0)
          (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 1) (smallPolymers (L * K') L) ν'
          (polymerLiftSign sc (L * K')) 0
          (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ k * N₁) sc s → FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))))
            (extendFamily dom₁ 𝓔₁ X ζ)) X ζ₁.1) =
      remainderFamily (fun x : ChamberSite (L ^ k * N₂) ↦ cubeIndex sc (L * K'') x.1)
        (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 0)
        (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 1) (smallPolymers (L * K'') L) ν'
        (polymerLiftSign sc (L * K'')) 0
        (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * N₂) sc s → FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))))
          (extendFamily dom₂ 𝓔₂ X ζ)) (X.image (copyLift (mul_dvd_mul_left L h) Yt)) ζ₂.1 := by
  obtain ⟨h𝒮, hs₁, hs₂⟩ := smallPolymers_copy_premises (sc := sc) hK' hK'' hr hflat
  exact AgreeOnFlat.map_copyFirstLegMap_remainderFamily_copyLift hN₁ hN₂
    (mul_dvd_mul_left (L ^ k) hN) hN (mul_dvd_mul_left L h) hagree h0₁ h0₂ hr hflat Bu hB hBY
    h2 h𝒮 hs₁ hs₂ ν' ζ₁ ζ₂ hζ hX hXc

/-- HYPOTHESES, said first: those of `map_copyFirstLegMap_incomingRemainder_copyLift` with the
domains `R̃_k × 𝔛_k` (`connectionDomain` at the thresholds `connectionThreshold e ε i` and the
bounds `e^{-1 + 2ε}`, `e^{-1 + 3ε}`) on the two tori; the charge conditions `0 < e ≤ 1`, `ε ≥ 0`,
`e^{1/4} + e^ε ≤ 1` and `1 ≤ r₁` of prop:rgnl-contour-domains; `A_i ∈ R̃_k^-`, `𝒞_i ∈ 𝔛_k`,
`|Z_i|_*` at most `½ e^{-ε/2}` on each torus; the lifts of `A_i`, `Z_i`, `𝒞_i` agree on the links
meeting `B`.
**The incoming remainder at the shifted connections of the first localization along the cube
lift** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13256–13258 and l.13268–13269:
"prop:rgnl-contour-domains admits all these connections for `|t| ≤ r₁`, as well as
`A_i + t Z_i ∈ R̃_k`"; "Incoming agreement and coefficient locality identify their values at
`(A_i + t Z_i, 𝒞_i)` on every `X ⊆ U_i`"), at `t = 1`: both shifted pairs `(A_i + Z_i, 𝒞_i)` lie
in the domains (`contourDomain_mem`), so the incoming remainders at them correspond under the
signed generator map (`map_copyFirstLegMap_incomingRemainder_copyLift`). -/
theorem map_copyFirstLegMap_incomingRemainder_copyLift_contour {L k N₁ N₂ K' K'' sc r M : ℕ}
    [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero K'] [NeZero K''] [NeZero sc] (h : K' ∣ K'')
    (hN : N₁ ∣ N₂) (hN₁ : sc * (L * K') = L ^ k * N₁) (hN₂ : sc * (L * K'') = L ^ k * N₂)
    (hK' : 6 ≤ K') (hK'' : 6 ≤ K'') {s : Type*} [Fintype s]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))] {R θ e ε : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) (hε : 0 ≤ ε) (hsmall : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hr₁ : 1 ≤ contourRadius₁ e ε)
    {𝓔₁ : Finset (Fin 3 → ZMod (L * K')) →
      ↥(connectionDomain (ι := Fin 3) (L ^ k) N₁ M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N₁) sc s ×ₗ Fin 2 → ℂ)}
    {𝓔₂ : Finset (Fin 3 → ZMod (L * K'')) →
      ↥(connectionDomain (ι := Fin 3) (L ^ k) N₂ M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N₂) sc s ×ₗ Fin 2 → ℂ)}
    (hagree : AgreeOnFlat sc r 𝓔₁ 𝓔₂)
    (h0₁ : 0 ∈ connectionDomain (ι := Fin 3) (L ^ k) N₁ M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)))
    (h0₂ : 0 ∈ connectionDomain (ι := Fin 3) (L ^ k) N₂ M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε))) (hr : 1 ≤ r) {Yt : Finset (Fin 3 → ℤ)}
    (hflat : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + (r : ℤ) < ((L * K' : ℕ) : ℤ) ∧
      |x μ - y μ| + (r : ℤ) < ((L * K'' : ℕ) : ℤ))
    (Bu : Finset (Fin 3 → ℤ)) {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (h2 : 2 * sc < L ^ k * N₁) (ν' : ℝ)
    {A₁ Z₁ C₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ}
    {A₂ Z₂ C₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ}
    (hA₁ : A₁ ∈ splitGaugeDomain (L ^ k) N₁ M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hA₂ : A₂ ∈ splitGaugeDomain (L ^ k) N₂ M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hC₁ : C₁ ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hC₂ : C₂ ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hZ₁ : IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
      (e ^ (-ε / 2) / 2) Z₁)
    (hZ₂ : IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
      (e ^ (-ε / 2) / 2) Z₂)
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
      l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        A₁ (linkLatticeProj (L ^ k * N₁) l) = A₂ (linkLatticeProj (L ^ k * N₂) l) ∧
          Z₁ (linkLatticeProj (L ^ k * N₁) l) = Z₂ (linkLatticeProj (L ^ k * N₂) l) ∧
            C₁ (linkLatticeProj (L ^ k * N₁) l) = C₂ (linkLatticeProj (L ^ k * N₂) l))
    {X : Finset (Fin 3 → ZMod (L * K'))} (hX : X ⊆ Yt.image (latticeProj (L * K')))
    (hXc : X ∈ connectedPolymers (L * K')) :
    ExteriorAlgebra.map (copyFirstLegMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s)
        (remainderFamily (fun x : ChamberSite (L ^ k * N₁) ↦ cubeIndex sc (L * K') x.1)
          (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 0)
          (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 1) (smallPolymers (L * K') L) ν'
          (polymerLiftSign sc (L * K')) 0
          (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ k * N₁) sc s → FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))))
            (extendFamily _ 𝓔₁ X ζ)) X (A₁ + Z₁, C₁)) =
      remainderFamily (fun x : ChamberSite (L ^ k * N₂) ↦ cubeIndex sc (L * K'') x.1)
        (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 0)
        (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 1) (smallPolymers (L * K'') L) ν'
        (polymerLiftSign sc (L * K'')) 0
        (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * N₂) sc s → FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))))
          (extendFamily _ 𝓔₂ X ζ)) (X.image (copyLift (mul_dvd_mul_left L h) Yt))
        (A₂ + Z₂, C₂) := by
  have hm₁ := (contourDomain_mem he he1 hε hsmall hA₁ hC₁ hZ₁ (t := 1)
    (by rw [norm_one]; exact hr₁)).1
  have hm₂ := (contourDomain_mem he he1 hε hsmall hA₂ hC₂ hZ₂ (t := 1)
    (by rw [norm_one]; exact hr₁)).1
  rw [one_smul] at hm₁ hm₂
  exact map_copyFirstLegMap_incomingRemainder_copyLift h hN hN₁ hN₂ hK' hK'' hagree h0₁ h0₂ hr
    hflat Bu hB hBY h2 ν' ⟨(A₁ + Z₁, C₁), hm₁⟩ ⟨(A₂ + Z₂, C₂), hm₂⟩
    (fun l hl ↦ ⟨congrArg₂ (· + ·) (hζ l hl).1 (hζ l hl).2.1, (hζ l hl).2.2⟩) hX hXc

/-- HYPOTHESES, said first: those of `map_copyFirstLegMap_incomingRemainder_copyLift` at the
connection pairs `(𝒜_i, 𝒞_i)` of the domains; `a_i` are any link fields (in the step: the seams).
**The local terms of the finite activity along the cube lift, at the incoming remainder of the
step** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13268–13269, l.13276–13277): the
premise `hI` of `map_chamberFiniteActivity_copyLift_seam`, at the incoming family
`E_i(X; ζ) = 𝓔_i^r(X; ζ₁ - a_i, ζ₂)` of `chamberActivityLogarithmOf` read at the connection pair
`(𝒜_i + a_i, 𝒞_i)`: for a connected polymer `X` inside the reduction of `Ỹ`, `copyFirstAlgMap`
carries the local term `E₁(X) - [X = □] m' ⟨ψ̄, ψ⟩_□` of the smaller torus to the local term of the
top torus at the cube lift of `X`
(`map_chamberLocalInteraction_copyLift_of_agreeOnFlat`, `smallPolymers_copy_premises`). -/
theorem map_chamberLocalInteraction_copyLift_shift_of_agreeOnFlat
    {L k N₁ N₂ K' K'' sc r : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero K'] [NeZero K'']
    [NeZero sc] (h : K' ∣ K'') (hN : N₁ ∣ N₂) (hN₁ : sc * (L * K') = L ^ k * N₁)
    (hN₂ : sc * (L * K'') = L ^ k * N₂) (hK' : 6 ≤ K') (hK'' : 6 ≤ K'') {s : Type*}
    [DecidableEq s] [Fintype s] [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ))}
    {𝓔₁ : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N₁) sc s ×ₗ Fin 2 → ℂ)}
    {𝓔₂ : Finset (Fin 3 → ZMod (L * K'')) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N₂) sc s ×ₗ Fin 2 → ℂ)}
    (hagree : AgreeOnFlat sc r 𝓔₁ 𝓔₂) (h0₁ : 0 ∈ dom₁) (h0₂ : 0 ∈ dom₂) (hr : 1 ≤ r)
    {Yt : Finset (Fin 3 → ℤ)}
    (hflat : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + (r : ℤ) < ((L * K' : ℕ) : ℤ) ∧
      |x μ - y μ| + (r : ℤ) < ((L * K'' : ℕ) : ℤ))
    (Bu : Finset (Fin 3 → ℤ)) {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (h2 : 2 * sc < L ^ k * N₁) (ν' : ℝ) (m' : ℂ)
    (a₁ 𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (a₂ 𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    (h𝒜₁ : (𝒜₁, 𝒞₁) ∈ dom₁) (h𝒜₂ : (𝒜₂, 𝒞₂) ∈ dom₂)
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
      l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        𝒜₁ (linkLatticeProj (L ^ k * N₁) l) = 𝒜₂ (linkLatticeProj (L ^ k * N₂) l) ∧
          𝒞₁ (linkLatticeProj (L ^ k * N₁) l) = 𝒞₂ (linkLatticeProj (L ^ k * N₂) l))
    {X : Finset (Fin 3 → ZMod (L * K'))} (hX : X ⊆ Yt.image (latticeProj (L * K')))
    (hXc : X ∈ connectedPolymers (L * K')) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s
        (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
          (localInteraction (fun x : ChamberSite (L ^ k * N₁) ↦ cubeIndex sc (L * K') x.1)
            (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 0)
            (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 1) ν' m'
            (fun X ↦ remainderFamily
              (fun x : ChamberSite (L ^ k * N₁) ↦ cubeIndex sc (L * K') x.1)
              (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 0)
              (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 1) (smallPolymers (L * K') L)
              ν' (polymerLiftSign sc (L * K')) 0
              (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
                (lexMap (Sum.inr : ActivityLeg (L ^ k * N₁) sc s →
                  FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))))
                (extendFamily dom₁ 𝓔₁ X ζ)) X (𝒜₁ + a₁ - a₁, 𝒞₁)) X)) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite (L ^ k * N₂) ↦ cubeIndex sc (L * K'') x.1)
          (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 0)
          (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 1) ν' m'
          (fun X ↦ remainderFamily
            (fun x : ChamberSite (L ^ k * N₂) ↦ cubeIndex sc (L * K'') x.1)
            (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 0)
            (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 1) (smallPolymers (L * K'') L)
            ν' (polymerLiftSign sc (L * K'')) 0
            (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
              (lexMap (Sum.inr : ActivityLeg (L ^ k * N₂) sc s →
                FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))))
              (extendFamily dom₂ 𝓔₂ X ζ)) X (𝒜₂ + a₂ - a₂, 𝒞₂))
          (X.image (copyLift (mul_dvd_mul_left L h) Yt))) := by
  obtain ⟨h𝒮, hs₁, hs₂⟩ := smallPolymers_copy_premises (sc := sc) hK' hK'' hr hflat
  rw [add_sub_cancel_right, add_sub_cancel_right]
  exact map_chamberLocalInteraction_copyLift_of_agreeOnFlat hN₁ hN₂
    (mul_dvd_mul_left (L ^ k) hN) hN (mul_dvd_mul_left L h) hagree h0₁ h0₂ hr hflat hB hBY h2
    h𝒮 hs₁ hs₂ ν' m' ⟨(𝒜₁, 𝒞₁), h𝒜₁⟩ ⟨(𝒜₂, 𝒞₂), h𝒜₂⟩ hζ hX hXc

end AbelianGauge
