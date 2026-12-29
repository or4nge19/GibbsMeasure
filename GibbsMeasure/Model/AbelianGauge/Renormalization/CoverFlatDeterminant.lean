/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatContractionStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStep

/-!
# Reblocking preserves agreement on flat polymers; the determinant term of the pair step

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison, "Reblocking" (l.13294–13317: "the index
sets of the two reblockings are identical", "scaling and pullback commute", the three terms agree
before scaling) and the determinant entry (l.13224–13243). `agreeOnFlat_chamberContraction` treats
the first term `𝓛(R𝓔)^nat`; this file separates its reblocking step from the contraction, for any
families, and applies it to the second term `𝓛 δE^det` of eq:rgfl-slot-recursion (l.13536–13540).

* `Extraction.agreeOnFlat_algebraMap`: scalar families agree on flat polymers (as elements
  `algebraMap c` of the exterior algebras) when their values at the reductions of a flat covering
  polymer are equal for connection pairs whose lifts agree near it;
* `Extraction.agreeOnFlat_reblockFamily_chamberLegScaling`: if two families agree on flat
  polymers at the scaled connections of the outgoing domains, their reblockings along the chamber
  leg scaling agree on flat polymers at the same margin;
* `Extraction.agreeOnFlat_reblockFamily_determinantShift`: the reblocked determinant shifts
  `δE^det(X; 𝒜, 𝒞) = E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)` of any scalar families `E^d_i`;
* `agreeOnFlat_determinantTerm_chamberFlowPair`: the second term of `chamberFlowPairStepSucc` at
  its data on two sides, a REDUCTION on the agreement of the determinant shifts of
  `chamberDeterminantTerm` at the scaled connections (the comparison of the local determinants of
  the print, l.13224–13243, is not on the carrier at the step data: `CoverDeterminant`,
  `CoverChart` hold its pieces).

The connected logarithm `E^*`, the sum of the three terms, `castSide` and the truncation of the
step are not compared here.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace SimpleGraph
open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer OddCover

namespace Extraction

/-- **Scalar families agree on flat polymers when their values agree** (QED3.tex 31a47c5
l.13090–13093 for scalars: the identification of the local algebras fixes the scalars): if for
every wall-connected covering polymer `X` flat at the margin `r` on both tori, every set `B` of
covering sites as in `AgreeOnFlat` and every two connection pairs whose lifts agree on the links
meeting `B` the values `d₁(pr₁ X)`, `d₂(pr₂ X)` are equal, then the families `algebraMap ∘ d_i`
agree on flat polymers (the common covering element is `algebraMap` of the common value). -/
theorem agreeOnFlat_algebraMap (sc r : ℕ) {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂] {s : Type*}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))}
    (d₁ : Finset (Fin 3 → ZMod K₁) → dom₁ → ℂ) (d₂ : Finset (Fin 3 → ZMod K₂) → dom₂ → ℂ)
    (hd : ∀ X : Finset (Fin 3 → ℤ),
      ((cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      (∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + (r : ℤ) < (K₁ : ℤ) ∧
        |x μ - y μ| + (r : ℤ) < (K₂ : ℤ)) →
      ∀ B : Finset (Fin 3 → ℤ), Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)) →
        Set.InjOn (latticeProj N₂) (B : Set (Fin 3 → ℤ)) →
        (∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) →
        ∀ (ζ₁ : dom₁) (ζ₂ : dom₂),
          (∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
            l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
              ζ₁.1.1 (linkLatticeProj N₁ l) = ζ₂.1.1 (linkLatticeProj N₂ l) ∧
                ζ₁.1.2 (linkLatticeProj N₁ l) = ζ₂.1.2 (linkLatticeProj N₂ l)) →
          d₁ (X.image (latticeProj K₁)) ζ₁ = d₂ (X.image (latticeProj K₂)) ζ₂) :
    AgreeOnFlat sc r (s := s)
      (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)) (d₁ X ζ))
      (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)) (d₂ X ζ)) :=
  fun X hX hfl B hB₁ hB₂ hBX ζ₁ ζ₂ hζ ↦
    ⟨algebraMap ℂ _ (d₁ (X.image (latticeProj K₁)) ζ₁), (AlgHom.commutes _ _).symm, by
      rw [hd X hX hfl B hB₁ hB₂ hBX ζ₁ ζ₂ hζ]
      exact (AlgHom.commutes _ _).symm⟩

/-- **Reblocking preserves agreement on flat polymers** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13294–13317; [CV1, Theorem B, eq:rgcov-reblocked-comparison]): on the
tori `(ℤ/n (L Nu_i))³` with cubes of side `n M` (incoming) and `L n M` (outgoing), let the families
`G_i` agree on flat polymers at a margin `r ≥ 2` on connection domains `dom_i` that contain the
scaled connections of the outgoing domains `dom'_i`. Then their reblockings `reblockFamily` along
the chamber leg scaling `S_L`, at the scaled connections and over the wall-connected polymers,
agree on flat polymers at the margin `r`: at a flat block polymer `Ỹ` the summands are indexed by
the covering reblocking set of `Ỹ`, each summand `X̃` is flat (`L r ≥ r`) with its block of
covering sites inside `B`, and scaling commutes with the lift
(`reblockFamily_chamberLegScaling_eq_map_sum_coverReblockingSet`,
`connectionScale_linkLatticeProj`). The argument of `agreeOnFlat_chamberContraction` without the
contraction. -/
theorem agreeOnFlat_reblockFamily_chamberLegScaling {n L M Nc₁ Nc₂ Nu₁ Nu₂ : ℕ} [NeZero n]
    [NeZero L] [NeZero M] [NeZero Nc₁] [NeZero Nc₂] [NeZero Nu₁] [NeZero Nu₂]
    [LinearOrder (ActivityLeg (n * (L * Nu₁)) (n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (n * (L * Nu₂)) (n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * n * Nu₁) (L * n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * n * Nu₂) (L * n * M) (Fin 2 ⊕ Fin 2))] {r : ℕ} (hr : 2 ≤ r)
    (α : ℝ)
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu₁))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu₁))) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu₂))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu₂))) (Fin 3) → ℂ))}
    {dom'₁ : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu₁)) (Fin 3) → ℂ))}
    {dom'₂ : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu₂)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu₂)) (Fin 3) → ℂ))}
    (hdom₁ : ∀ ζ ∈ dom'₁, connectionScale L n Nu₁ ζ ∈ dom₁)
    (hdom₂ : ∀ ζ ∈ dom'₂, connectionScale L n Nu₂ ζ ∈ dom₂)
    {G₁ : Finset (Fin 3 → ZMod (L * Nc₁)) →
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu₁))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (L * Nu₁))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu₁)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {G₂ : Finset (Fin 3 → ZMod (L * Nc₂)) →
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu₂))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (L * Nu₂))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu₂)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h : AgreeOnFlat (n * M) r (fun X (ζ : dom₁) ↦ G₁ X ζ.1) (fun X (ζ : dom₂) ↦ G₂ X ζ.1)) :
    AgreeOnFlat (L * n * M) r
      (fun (Y : Finset (Fin 3 → ZMod Nc₁)) (ζ : dom'₁) ↦
        reblockFamily (connectedPolymers (L * Nc₁)) (fun X ↦ X.image (torusCoarse L Nc₁))
          (chamberLegScaling (show n * (L * Nu₁) = L * n * Nu₁ by ring)
            (show n * M ≤ L * n * M from Nat.mul_le_mul_right M
              (Nat.le_mul_of_pos_left n (NeZero.pos L))) (L : ℝ) α)
          (connectionScale L n Nu₁) G₁ Y ζ.1)
      (fun (Y : Finset (Fin 3 → ZMod Nc₂)) (ζ : dom'₂) ↦
        reblockFamily (connectedPolymers (L * Nc₂)) (fun X ↦ X.image (torusCoarse L Nc₂))
          (chamberLegScaling (show n * (L * Nu₂) = L * n * Nu₂ by ring)
            (show n * M ≤ L * n * M from Nat.mul_le_mul_right M
              (Nat.le_mul_of_pos_left n (NeZero.pos L))) (L : ℝ) α)
          (connectionScale L n Nu₂) G₂ Y ζ.1) := by
  intro Yc hYc hflat B hB'₁ hB'₂ hBX' ζ'₁ ζ'₂ hζ'
  have hLpos : 0 < L := NeZero.pos L
  have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hB₁ : Set.InjOn (latticeProj (n * (L * Nu₁))) (B : Set (Fin 3 → ℤ)) := by
    rw [show n * (L * Nu₁) = L * n * Nu₁ by ring]
    exact hB'₁
  have hB₂ : Set.InjOn (latticeProj (n * (L * Nu₂))) (B : Set (Fin 3 → ℤ)) := by
    rw [show n * (L * Nu₂) = L * n * Nu₂ by ring]
    exact hB'₂
  have hspanYc : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ,
      |y μ - y' μ| + 2 ≤ (Nc₁ : ℤ) ∧ |y μ - y' μ| + 2 ≤ (Nc₂ : ℤ) := fun y hy y' hy' μ ↦ by
    obtain ⟨f₁, f₂⟩ := hflat y hy y' hy' μ
    exact ⟨by linarith, by linarith⟩
  have hcomp : ∀ z : Fin 3 → ℤ,
      latticeCoarse (L * n * M) z = latticeCoarse L (latticeCoarse (n * M) z) := fun z ↦
    funext fun μ ↦ by
      simp only [latticeCoarse, Int.ediv_ediv_of_nonneg (Int.natCast_nonneg (n * M))]
      congr 1
      push_cast
      ring
  have hBZ : ∀ Z : Finset (Fin 3 → ℤ), Z.image (latticeCoarse L) = Yc → ∀ z, ∀ y ∈ Z,
      (∀ μ, |latticeCoarse (n * M) z μ - y μ| ≤ 1) → z ∈ B := by
    intro Z hZ z y hy hzy
    have hyY : latticeCoarse L y ∈ Yc := by
      rw [← hZ]
      exact Finset.mem_image_of_mem _ hy
    refine hBX' z (latticeCoarse L y) hyY fun μ ↦ ?_
    have hd := LatticeGauge.LargeField.abs_ediv_sub_ediv_le hLpos (e := 1)
      (a := latticeCoarse (n * M) z μ) (b := y μ) (by exact_mod_cast hzy μ)
    rw [Nat.add_sub_cancel_left, Nat.div_self hLpos, Nat.cast_one] at hd
    rw [hcomp z]
    exact hd
  have hflatOf : ∀ Z : Finset (Fin 3 → ℤ), Z.image (latticeCoarse L) = Yc → ∀ a ∈ Z, ∀ b ∈ Z,
     ∀ μ, |a μ - b μ| + (r : ℤ) < ((L * Nc₁ : ℕ) : ℤ) ∧
        |a μ - b μ| + (r : ℤ) < ((L * Nc₂ : ℕ) : ℤ) := by
    intro Z hZ a ha b hb μ
    have haY : latticeCoarse L a ∈ Yc := by
      rw [← hZ]
      exact Finset.mem_image_of_mem _ ha
    have hbY : latticeCoarse L b ∈ Yc := by
      rw [← hZ]
      exact Finset.mem_image_of_mem _ hb
    have e₀ := abs_sub_add_one_le_of_latticeCoarse (L := L) (z := a) (z' := b) μ
    obtain ⟨f₁, f₂⟩ := hflat _ haY _ hbY μ
    have hL0 : (0 : ℤ) ≤ L := by positivity
    have g₁ := mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.1 f₁) hL0
    have g₂ := mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.1 f₂) hL0
    have hrL : (r : ℤ) ≤ (L : ℤ) * r := le_mul_of_one_le_left (by positivity) hL1
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hζs : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
      l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        (connectionScale L n Nu₁ ζ'₁.1).1 (linkLatticeProj (n * (L * Nu₁)) l) =
            (connectionScale L n Nu₂ ζ'₂.1).1 (linkLatticeProj (n * (L * Nu₂)) l) ∧
          (connectionScale L n Nu₁ ζ'₁.1).2 (linkLatticeProj (n * (L * Nu₁)) l) =
            (connectionScale L n Nu₂ ζ'₂.1).2 (linkLatticeProj (n * (L * Nu₂)) l) :=
    fun l hl ↦
      ⟨((connectionScale_linkLatticeProj L n Nu₁ ζ'₁.1 l).1.trans
          (congrArg ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ·) (hζ' l hl).1)).trans
          (connectionScale_linkLatticeProj L n Nu₂ ζ'₂.1 l).1.symm,
        ((connectionScale_linkLatticeProj L n Nu₁ ζ'₁.1 l).2.trans
          (congrArg ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ·) (hζ' l hl).2)).trans
          (connectionScale_linkLatticeProj L n Nu₂ ζ'₂.1 l).2.symm⟩
  let _ : LinearOrder (CoverLeg B (n * M) (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have : Finite (coverReblockingSet L Yc) :=
    Finite.of_equiv _ (reblockingEquiv (L := L) (N' := Nc₁)
      fun y hy y' hy' μ ↦ (hspanYc y hy y' hy' μ).1).symm
  let _ : Fintype (coverReblockingSet L Yc) := Fintype.ofFinite _
  have key : ∀ Z : coverReblockingSet L Yc,
      ∃ y : ExteriorAlgebra ℂ (CoverLeg B (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ),
        G₁ (Z.1.image (latticeProj (L * Nc₁))) (connectionScale L n Nu₁ ζ'₁.1) =
            ExteriorAlgebra.map (coverGenMap hB₁) y ∧
          G₂ (Z.1.image (latticeProj (L * Nc₂))) (connectionScale L n Nu₂ ζ'₂.1) =
            ExteriorAlgebra.map (coverGenMap hB₂) y := fun Z ↦
    h Z.1 Z.2.2 (hflatOf Z.1 Z.2.1) B hB₁ hB₂ (hBZ Z.1 Z.2.1)
      ⟨connectionScale L n Nu₁ ζ'₁.1, hdom₁ _ ζ'₁.2⟩
      ⟨connectionScale L n Nu₂ ζ'₂.1, hdom₂ _ ζ'₂.2⟩ hζs
  choose x hx₁ hx₂ using key
  have hsc : n * M ≤ L * n * M := Nat.mul_le_mul_right M (Nat.le_mul_of_pos_left n hLpos)
  have h𝒳 : ∀ (Nc : ℕ) [NeZero Nc], ∀ X : Finset (Fin 3 → ZMod (L * Nc)),
      X ∈ connectedPolymers (L * Nc) ∧
          X.image (EuclideanSpace.torusCoarse L Nc) = Yc.image (latticeProj Nc) ↔
        X ∈ torusReblockingSet L Nc Yc := fun Nc _ X ↦ by
    rw [mem_connectedPolymers]
    exact and_comm
  refine ⟨∑ Z, ExteriorAlgebra.map (coverLegScaling hsc (L : ℝ) α) (x Z), ?_, ?_⟩
  · exact reblockFamily_chamberLegScaling_eq_map_sum_coverReblockingSet
      (fun y hy y' hy' μ ↦ (hspanYc y hy y' hy' μ).1) (h𝒳 Nc₁) (by ring) hsc α hB₁ hB'₁ _ _ _ x
      hx₁
  · exact reblockFamily_chamberLegScaling_eq_map_sum_coverReblockingSet
      (fun y hy y' hy' μ ↦ (hspanYc y hy y' hy' μ).2) (h𝒳 Nc₂) (by ring) hsc α hB₂ hB'₂ _ _ _ x
      hx₂

/-- **The reblocked determinant shifts agree on flat polymers** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13224–13243 and l.13294–13317): for any scalar local determinant
families `E^d_i` on the incoming tori, if the determinant shifts `δE^det_i = E^d_i(·, 𝒜 + 𝒞) -
E^d_i(·, 𝒞)` (`determinantShift`), as scalars of the exterior algebras, agree on flat polymers at
the scaled connections of the outgoing domains (`agreeOnFlat_algebraMap` gives this from the
equality of their values), then their reblockings along the chamber leg scaling agree on flat
polymers at the same margin (`agreeOnFlat_reblockFamily_chamberLegScaling`). -/
theorem agreeOnFlat_reblockFamily_determinantShift {n L M Nc₁ Nc₂ Nu₁ Nu₂ : ℕ} [NeZero n]
    [NeZero L] [NeZero M] [NeZero Nc₁] [NeZero Nc₂] [NeZero Nu₁] [NeZero Nu₂]
    [LinearOrder (ActivityLeg (n * (L * Nu₁)) (n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (n * (L * Nu₂)) (n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * n * Nu₁) (L * n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * n * Nu₂) (L * n * M) (Fin 2 ⊕ Fin 2))] {r : ℕ} (hr : 2 ≤ r)
    (α : ℝ)
    {dom'₁ : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu₁)) (Fin 3) → ℂ))}
    {dom'₂ : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu₂)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu₂)) (Fin 3) → ℂ))}
    (Ed₁ : Finset (Fin 3 → ZMod (L * Nc₁)) →
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu₁))) (Fin 3) → ℂ) → ℂ)
    (Ed₂ : Finset (Fin 3 → ZMod (L * Nc₂)) →
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu₂))) (Fin 3) → ℂ) → ℂ)
    (hdet : AgreeOnFlat (n * M) r
      (fun X (ζ : connectionScale L n Nu₁ '' dom'₁) ↦ algebraMap ℂ
        (ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu₁)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (determinantShift Ed₁ X ζ.1))
      (fun X (ζ : connectionScale L n Nu₂ '' dom'₂) ↦ algebraMap ℂ
        (ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu₂)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (determinantShift Ed₂ X ζ.1))) :
    AgreeOnFlat (L * n * M) r
      (fun (Y : Finset (Fin 3 → ZMod Nc₁)) (ζ : dom'₁) ↦
        reblockFamily (connectedPolymers (L * Nc₁)) (fun X ↦ X.image (torusCoarse L Nc₁))
          (chamberLegScaling (show n * (L * Nu₁) = L * n * Nu₁ by ring)
            (show n * M ≤ L * n * M from Nat.mul_le_mul_right M
              (Nat.le_mul_of_pos_left n (NeZero.pos L))) (L : ℝ) α)
          (connectionScale L n Nu₁) (fun X ζ ↦ algebraMap ℂ
            (ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu₁)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
            (determinantShift Ed₁ X ζ)) Y ζ.1)
      (fun (Y : Finset (Fin 3 → ZMod Nc₂)) (ζ : dom'₂) ↦
        reblockFamily (connectedPolymers (L * Nc₂)) (fun X ↦ X.image (torusCoarse L Nc₂))
          (chamberLegScaling (show n * (L * Nu₂) = L * n * Nu₂ by ring)
            (show n * M ≤ L * n * M from Nat.mul_le_mul_right M
              (Nat.le_mul_of_pos_left n (NeZero.pos L))) (L : ℝ) α)
          (connectionScale L n Nu₂) (fun X ζ ↦ algebraMap ℂ
            (ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu₂)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
            (determinantShift Ed₂ X ζ)) Y ζ.1) :=
  agreeOnFlat_reblockFamily_chamberLegScaling (dom₁ := connectionScale L n Nu₁ '' dom'₁)
    (dom₂ := connectionScale L n Nu₂ '' dom'₂) hr α (fun ζ hζ ↦ Set.mem_image_of_mem _ hζ)
    (fun ζ hζ ↦ Set.mem_image_of_mem _ hζ) hdet

end Extraction

/-- **The determinant term of the pair step preserves agreement on flat polymers** (REDUCTION,
premise first: `hdet`, the agreement on flat polymers of the determinant shifts of
`chamberDeterminantTerm` on the two sides, at the scaled connections of the outgoing domains: the
comparison of the local determinants, QED3.tex 31a47c5 l.13224–13243, at the step data, not on
the carrier; `CoverDeterminant` and `CoverChart` hold its pieces). At the data of
`chamberFlowPairStepSucc` on the sides `T₁`, `T₂` at a level `j + 1` (charge
`e_{j+1} = exp(-v̂_{K-(j+1)})`, character `π / e_{j+1}`, bare mass `depthMass`), the second term
`𝓛 δE^det_j` of eq:rgfl-slot-recursion (l.13536–13540), the reblocking of the determinant shifts
along the chamber leg scaling, restricted to the step's outgoing connection domains, agrees on flat
polymers at the margin `14 (2L + 1)` with cubes of side `L L^{j+1} L^m`
(`Extraction.agreeOnFlat_reblockFamily_determinantShift`). No photon family enters this term.
WEAKER THAN THE PRINT: the determinant comparison is the premise; the second term alone, before
the sum, the move to the next level and the truncation of the step. -/
theorem agreeOnFlat_determinantTerm_chamberFlowPair (ρ : ℝ) (L : ℕ) [NeZero L]
    (m T₁ T₂ K : ℕ) (vK ε α mbar : ℝ) [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    (j : ℕ)
    (hdet : AgreeOnFlat (L ^ (j + 1) * L ^ m) (14 * (2 * L + 1))
      (fun X (ζ : connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T₁ K (j + 1)) ''
          connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T₁ K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 3 * ε))) ↦
        algebraMap ℂ (ExteriorAlgebra ℂ
          (ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
            (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (determinantShift (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T₁ K (j + 1))
            (j + 1) (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))) X ζ.1))
      (fun X (ζ : connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T₂ K (j + 1)) ''
          connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T₂ K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 3 * ε))) ↦
        algebraMap ℂ (ExteriorAlgebra ℂ
          (ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))))
            (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (determinantShift (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T₂ K (j + 1))
            (j + 1) (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))) X ζ.1))) :
    AgreeOnFlat (L * L ^ (j + 1) * L ^ m) (14 * (2 * L + 1))
      (restrictFamily
        (connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T₁ K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 3 * ε)))
        (fun Y ζ ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T₁ K (j + 1)))
          (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T₁ K (j + 1))))
          (chamberLegScaling
            (show L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))) =
              L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T₁ K (j + 1)) by ring)
            (show L ^ (j + 1) * L ^ m ≤ L * L ^ (j + 1) * L ^ m by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T₁ K (j + 1)))
          (fun X ζ ↦
            algebraMap ℂ (ExteriorAlgebra ℂ
              (ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
                (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
              (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                (chamberFlowSide L m T₁ K (j + 1)) (j + 1) (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))) X ζ))
          Y ζ))
      (restrictFamily
        (connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T₂ K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 3 * ε)))
        (fun Y ζ ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T₂ K (j + 1)))
          (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T₂ K (j + 1))))
          (chamberLegScaling
            (show L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))) =
              L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T₂ K (j + 1)) by ring)
            (show L ^ (j + 1) * L ^ m ≤ L * L ^ (j + 1) * L ^ m by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T₂ K (j + 1)))
          (fun X ζ ↦
            algebraMap ℂ (ExteriorAlgebra ℂ
              (ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))))
                (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
              (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                (chamberFlowSide L m T₂ K (j + 1)) (j + 1) (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))) X ζ))
          Y ζ)) :=
  Extraction.agreeOnFlat_reblockFamily_determinantShift (n := L ^ (j + 1)) (L := L) (M := L ^ m)
    (Nc₁ := chamberFlowSide L m T₁ K (j + 1)) (Nc₂ := chamberFlowSide L m T₂ K (j + 1))
    (Nu₁ := L ^ m * chamberFlowSide L m T₁ K (j + 1))
    (Nu₂ := L ^ m * chamberFlowSide L m T₂ K (j + 1)) (by omega) α _ _ hdet

end AbelianGauge
