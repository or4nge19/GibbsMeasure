/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatRemainder
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverScaling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepComparison
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedMembership

/-!
# The reblocked natural remainder preserves agreement on flat polymers

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison, "Reblocking" (l.13294–13317): the index
sets of the two reblockings are identical, "scaling and pullback commute", and the three terms
agree before scaling. This file treats the entry `𝓛 (R𝓔)^{nat}` of the outgoing activity
(eq:rgnl-full-step), the carrier's `chamberContraction`.

* `Extraction.congr_siteCast_symm_linkLatticeProj`, `Extraction.connectionScale_linkLatticeProj`
  (**scaling commutes with the lift**): the connection scaling `(𝒜, 𝒞) ↦ (𝒜_L, 𝒞_L)` read at the
  reduction of a covering link is `L^{1/2}` times the connection at the reduction of the same link
  on the torus of the next level.
* `Extraction.agreeOnFlat_chamberContraction`: on two tori `(ℤ/n L M Nc_i)³`, if the incoming
  activities agree on flat polymers at a margin `r ≥ 5`, the zero connection pair lies in both
  domains and the connection scaling maps the outgoing domains into the incoming ones, then the
  normalized contractions `𝓛 (R𝓔_i)^{nat}` agree on flat polymers at the same margin. At a flat
  block polymer `Ỹ` the summands are indexed by the covering reblocking set of `Ỹ`
  (`reblockFamily_chamberLegScaling_eq_map_sum_coverReblockingSet`); a summand `X̃` is small on
  both tori or on neither (its free-net size is decided on the cover,
  `image_mem_smallPolymers_iff`); on a small summand
  `AgreeOnFlat.exists_adjustFamily_remainderFamily_eq` gives the common covering element, on a
  large one the remainder and the adjustment are the identity.

## References

* QED3.tex (31a47c5): thm:rgcov-step-comparison and its proof (l.13179–13317), "A common local
  algebra" (l.13058–13112).
* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), Theorem B, eq:rgcov-reblocked-comparison,
  eq:rgcov-scaling-intertwining.
* [RN1] *Relevant extraction and contraction of local interactions*, eq:rg-connection-scaling,
  prop:rg-activity-contraction.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace SimpleGraph
open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer OddCover

namespace Extraction

/-! ### Scaling commutes with the lift -/

/-- **Relabelling a reduced covering link** (`siteCast` against `linkLatticeProj`): for `a = b`,
the inverse of the relabelling of links by `siteCast` sends the reduction modulo `b` of a covering
link to its reduction modulo `a`. -/
theorem congr_siteCast_symm_linkLatticeProj {ι : Type*} {a b : ℕ}
    (h : a = b) (l : LatticeLink (ι → ℤ) ι) :
    (LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm (linkLatticeProj b l) =
      linkLatticeProj a l := by
  subst h
  rw [Equiv.symm_apply_eq, LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply]

/-- **The connection scaling commutes with the lift** (QED3.tex 31a47c5 l.13294–13297, "scaling
and pullback commute"; [RN1, eq:rg-connection-scaling]): both connections of
`connectionScale L n N' ζ` at the reduction of a covering link onto `(ℤ/n (L N'))^ι` are
`L^{1/2}` times those of `ζ` at the reduction of the same link onto `(ℤ/L n N')^ι`. -/
theorem connectionScale_linkLatticeProj {ι : Type*} [LinearOrder ι]
    (L n N' : ℕ)
    (ζ : (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ) × (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ))
    (l : LatticeLink (ι → ℤ) ι) :
    (connectionScale L n N' ζ).1 (linkLatticeProj (n * (L * N')) l) =
        (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ζ.1 (linkLatticeProj (L * n * N') l) ∧
      (connectionScale L n N' ζ).2 (linkLatticeProj (n * (L * N')) l) =
        (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ζ.2 (linkLatticeProj (L * n * N') l) :=
  ⟨congrArg ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ζ.1 ·)
      (congr_siteCast_symm_linkLatticeProj (by ring : L * n * N' = n * (L * N')) l),
    congrArg ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ζ.2 ·)
      (congr_siteCast_symm_linkLatticeProj (by ring : L * n * N' = n * (L * N')) l)⟩

/-! ### The normalized contraction on two tori -/

/-- **The reblocked natural remainder preserves agreement on flat polymers** (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13216–13222 and l.13294–13317; [CV1, Theorem B,
eq:rgcov-reblocked-comparison]): on the tori `(ℤ/n (L Nu_i))³`, `Nu_i = M Nc_i`, with cubes of
side `n M` (incoming) and `L n M` (outgoing), let the incoming activities `E₁`, `E₂` agree on flat
polymers at a margin `r ≥ 5`, let the zero connection pair lie in both incoming domains and the
connection scaling map the outgoing domains `dom'_i` into them. Then the normalized contractions
`𝓛 (R𝓔_i)^{nat}` (`chamberContraction` at the extraction signs `polymerLiftSign` and the
wall-connected polymers) agree on flat polymers at the margin `r`. -/
theorem agreeOnFlat_chamberContraction {n L M Nc₁ Nc₂ Nu₁ Nu₂ : ℕ} [NeZero n] [NeZero L]
    [NeZero M] [NeZero Nc₁] [NeZero Nc₂] [NeZero Nu₁] [NeZero Nu₂] (hMN₁ : M * Nc₁ = Nu₁)
    (hMN₂ : M * Nc₂ = Nu₂)
    [LinearOrder (ActivityLeg (n * (L * Nu₁)) (n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (n * (L * Nu₂)) (n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * n * Nu₁) (L * n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * n * Nu₂) (L * n * M) (Fin 2 ⊕ Fin 2))] {r : ℕ} (hr : 5 ≤ r)
    (e α ν : ℝ)
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu₁))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu₁))) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu₂))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu₂))) (Fin 3) → ℂ))}
    {dom'₁ : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu₁)) (Fin 3) → ℂ))}
    {dom'₂ : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu₂)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu₂)) (Fin 3) → ℂ))}
    (hdom₁ : ∀ ζ ∈ dom'₁, connectionScale L n Nu₁ ζ ∈ dom₁)
    (hdom₂ : ∀ ζ ∈ dom'₂, connectionScale L n Nu₂ ζ ∈ dom₂) (h0₁ : 0 ∈ dom₁) (h0₂ : 0 ∈ dom₂)
    {E₁ : Finset (Fin 3 → ZMod (L * Nc₁)) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu₁)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {E₂ : Finset (Fin 3 → ZMod (L * Nc₂)) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu₂)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h : AgreeOnFlat (n * M) r E₁ E₂) :
    AgreeOnFlat (L * n * M) r
      (fun (Y : Finset (Fin 3 → ZMod Nc₁)) (ζ : dom'₁) ↦
        chamberContraction hMN₁ e α ν (polymerLiftSign (n * M) (L * Nc₁))
          (connectedPolymers (L * Nc₁)) (extendFamily dom₁ E₁) Y ζ.1)
      (fun (Y : Finset (Fin 3 → ZMod Nc₂)) (ζ : dom'₂) ↦
        chamberContraction hMN₂ e α ν (polymerLiftSign (n * M) (L * Nc₂))
          (connectedPolymers (L * Nc₂)) (extendFamily dom₂ E₂) Y ζ.1) := by
  intro Yc hYc hflat B hB'₁ hB'₂ hBX' ζ'₁ ζ'₂ hζ'
  have hLpos : 0 < L := NeZero.pos L
  have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
  have hr' : (5 : ℤ) ≤ r := by exact_mod_cast hr
  obtain ⟨⟨y₀, hy₀⟩⟩ := hYc.nonempty
  have hNc₁ : 6 ≤ Nc₁ := by
    have h' := (hflat y₀ hy₀ y₀ hy₀ 0).1
    rw [sub_self, abs_zero, zero_add] at h'
    have : r < Nc₁ := by exact_mod_cast h'
    omega
  have hNc₂ : 6 ≤ Nc₂ := by
    have h' := (hflat y₀ hy₀ y₀ hy₀ 0).2
    rw [sub_self, abs_zero, zero_add] at h'
    have : r < Nc₂ := by exact_mod_cast h'
    omega
  have hT₁ : n * M * (L * Nc₁) = n * (L * Nu₁) := by rw [← hMN₁]; ring
  have hT₂ : n * M * (L * Nc₂) = n * (L * Nu₂) := by rw [← hMN₂]; ring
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
  have hsmallOf : ∀ (Nc : ℕ), 6 ≤ Nc → ∀ Z : Finset (Fin 3 → ℤ),
      treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ (L : ℝ≥0∞) →
      ∀ z z', latticeCoarse (n * M) z ∈ Z → latticeCoarse (n * M) z' ∈ Z → ∀ μ,
        2 * |z μ - z' μ| < ((n * M : ℕ) : ℤ) * ((L * Nc : ℕ) : ℤ) := by
    intro Nc hNc Z hZL z z' hz hz' μ
    have htl : treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) + 1 +
        ((0 : ℕ) : ENNReal) < ((L + 2 : ℕ) : ENNReal) :=
      (add_le_add_three hZL le_rfl le_rfl).trans_lt (by exact_mod_cast (by omega : L + 1 < L + 2))
    have hab := abs_sub_add_lt_of_treeLength_add_lt hz hz' μ htl
    push_cast at hab
    have hab' : |latticeCoarse (n * M) z μ - latticeCoarse (n * M) z' μ| ≤ (L : ℤ) + 1 :=
      Int.le_of_lt_add_one (by linarith)
    have e₀ := abs_sub_add_one_le_of_latticeCoarse (L := n * M) (z := z) (z' := z') μ
    have hq : (0 : ℤ) ≤ ((n * M : ℕ) : ℤ) := Int.natCast_nonneg _
    have e₃ := mul_le_mul_of_nonneg_left hab' hq
    have hNc' : (6 : ℤ) ≤ Nc := by exact_mod_cast hNc
    have e₄ : (2 : ℤ) * ((L : ℤ) + 2) ≤ (L : ℤ) * Nc := by nlinarith
    have e₅ := mul_le_mul_of_nonneg_left e₄ hq
    have hc : ((L * Nc : ℕ) : ℤ) = (L : ℤ) * (Nc : ℤ) := by push_cast; ring
    rw [hc]
    linarith
  have hdec : ∀ (Nc : ℕ) [NeZero Nc], 6 ≤ Nc → ∀ Z : Finset (Fin 3 → ℤ),
      ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected →
      (Z.image (latticeProj (L * Nc)) ∈
          (connectedPolymers (L * Nc)).filter (fun X ↦ size (L * Nc) X ≤ L) ↔
        treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ (L : ℝ≥0∞)) := by
    intro Nc _ hNc Z hZ
    rw [filter_connectedPolymers_size_le]
    exact image_mem_smallPolymers_iff (by norm_cast; nlinarith) hZ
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
        adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
            ((connectedPolymers (L * Nc₁)).filter (fun X ↦ size (L * Nc₁) X ≤ L))
            (fun X ζ ↦ chamberChainImg hT₁ n e α (polymerLiftSign (n * M) (L * Nc₁)) X ζ)
            (remainderFamily
              (fun v : ChamberSite (n * (L * Nu₁)) ↦ cubeIndex (n * M) (L * Nc₁) v.1)
              (fun a ↦ (toLex (Sum.inl a, 0) :
                ActivityLeg (n * (L * Nu₁)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
              (fun a ↦ toLex (Sum.inl a, 1))
              ((connectedPolymers (L * Nc₁)).filter (fun X ↦ size (L * Nc₁) X ≤ L)) ν
              (polymerLiftSign (n * M) (L * Nc₁)) 0 (extendFamily dom₁ E₁))
            (Z.1.image (latticeProj (L * Nc₁))) (connectionScale L n Nu₁ ζ'₁.1) =
          ExteriorAlgebra.map (coverGenMap hB₁) y ∧
        adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
            ((connectedPolymers (L * Nc₂)).filter (fun X ↦ size (L * Nc₂) X ≤ L))
            (fun X ζ ↦ chamberChainImg hT₂ n e α (polymerLiftSign (n * M) (L * Nc₂)) X ζ)
            (remainderFamily
              (fun v : ChamberSite (n * (L * Nu₂)) ↦ cubeIndex (n * M) (L * Nc₂) v.1)
              (fun a ↦ (toLex (Sum.inl a, 0) :
                ActivityLeg (n * (L * Nu₂)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
              (fun a ↦ toLex (Sum.inl a, 1))
              ((connectedPolymers (L * Nc₂)).filter (fun X ↦ size (L * Nc₂) X ≤ L)) ν
              (polymerLiftSign (n * M) (L * Nc₂)) 0 (extendFamily dom₂ E₂))
            (Z.1.image (latticeProj (L * Nc₂))) (connectionScale L n Nu₂ ζ'₂.1) =
          ExteriorAlgebra.map (coverGenMap hB₂) y := by
    intro Z
    have hZimg : Z.1.image (latticeCoarse L) = Yc := Z.2.1
    have hZc : ((cubeWallGraph (Fin 3) ℤ).induce (Z.1 : Set (Fin 3 → ℤ))).Connected := Z.2.2
    have hfl := hflatOf Z.1 hZimg
    have hsp₁ : ∀ a ∈ Z.1, ∀ b ∈ Z.1, ∀ μ, |a μ - b μ| + 2 ≤ ((L * Nc₁ : ℕ) : ℤ) :=
      fun a ha b hb μ ↦ by have := (hfl a ha b hb μ).1; linarith
    have hsp₂ : ∀ a ∈ Z.1, ∀ b ∈ Z.1, ∀ μ, |a μ - b μ| + 2 ≤ ((L * Nc₂ : ℕ) : ℤ) :=
      fun a ha b hb μ ↦ by have := (hfl a ha b hb μ).2; linarith
    have hK₁ : 3 ≤ L * Nc₁ := le_trans (by omega) (Nat.le_mul_of_pos_left Nc₁ hLpos)
    have hK₂ : 3 ≤ L * Nc₂ := le_trans (by omega) (Nat.le_mul_of_pos_left Nc₂ hLpos)
    by_cases hsm : treeLength Set.univ (unitCube '' (Z.1 : Set (Fin 3 → ℤ))) ≤ (L : ℝ≥0∞)
    · exact AgreeOnFlat.exists_adjustFamily_remainderFamily_eq hT₁ hT₂ h h0₁ h0₂ hZc hfl hsp₁
        hsp₂ hK₁ hK₂ (hsmallOf Nc₁ hNc₁ Z.1 hsm) (hsmallOf Nc₂ hNc₂ Z.1 hsm) hB₁ hB₂
        (hBZ Z.1 hZimg) ((hdec Nc₁ hNc₁ Z.1 hZc).trans (hdec Nc₂ hNc₂ Z.1 hZc).symm) ν n e α
        ⟨connectionScale L n Nu₁ ζ'₁.1, hdom₁ _ ζ'₁.2⟩
        ⟨connectionScale L n Nu₂ ζ'₂.1, hdom₂ _ ζ'₂.2⟩ hζs
    · have hn₁ : Z.1.image (latticeProj (L * Nc₁)) ∉
          (connectedPolymers (L * Nc₁)).filter (fun X ↦ size (L * Nc₁) X ≤ L) :=
        fun h' ↦ hsm ((hdec Nc₁ hNc₁ Z.1 hZc).1 h')
      have hn₂ : Z.1.image (latticeProj (L * Nc₂)) ∉
          (connectedPolymers (L * Nc₂)).filter (fun X ↦ size (L * Nc₂) X ≤ L) :=
        fun h' ↦ hsm ((hdec Nc₂ hNc₂ Z.1 hZc).1 h')
      obtain ⟨y, hy₁, hy₂⟩ := h Z.1 hZc hfl B hB₁ hB₂ (hBZ Z.1 hZimg)
        ⟨connectionScale L n Nu₁ ζ'₁.1, hdom₁ _ ζ'₁.2⟩
        ⟨connectionScale L n Nu₂ ζ'₂.1, hdom₂ _ ζ'₂.2⟩ hζs
      refine ⟨y, ?_, ?_⟩
      · simp only [adjustFamily, remainderFamily, remainder, hn₁, ↓reduceIte]
        rw [extendFamily_apply_of_mem _ (hdom₁ _ ζ'₁.2)]
        exact hy₁
      · simp only [adjustFamily, remainderFamily, remainder, hn₂, ↓reduceIte]
        rw [extendFamily_apply_of_mem _ (hdom₂ _ ζ'₂.2)]
        exact hy₂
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

end Extraction

end AbelianGauge
