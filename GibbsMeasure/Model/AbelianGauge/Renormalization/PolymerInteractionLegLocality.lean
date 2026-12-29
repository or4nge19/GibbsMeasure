/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepObjects
public import GibbsMeasure.Mathlib.Logic.Function.DependsOnPrecomp

/-!
# Locality of the terminal data in the marks of a marked connection

QED3.tex 31a47c5, the frame of prop:interacting-local-insertions. The marked connections are
`𝒞(t) = ∑_c t_c ĉ_c` (eq:interacting-marked-connections, l.17154-17159). The averaging phase of
a unit site `y` "uses only bonds inside `Δ_y`", the transport of a pair "uses only bonds in the
coordinate box between its endpoints" (l.17337-17339), and for a direction `B` the set `P_B`
consists of "the unit sites `y` whose block `Δ_y` contains an endpoint of a bond in `supp B`"
(l.17347-17349). In the proof (l.17543-17551) each entry of the data is "an exponential of a
linear phase supported in a unit block, a single external bond or a coordinate box".

Here the link field is `B(u) = l ↦ A l + ∑ c ∈ S, u c * D c l` for marks `u`, a background `A`
and directions `D c`; `blk` maps the fine sites to the unit sites, and `P c` is a set of unit
sites containing the blocks of the ends of every link of the support of `D c` (the property of
the print's `P_B`, a premise).

Link level, as functions of the link field `B`:

* `AffineSignedPerm.dependsOn_sum_bondDifferenceC_linkPhaseC_apply`: the entry `(a, a')` of the
  fine operator `η⁻¹ ∑ᵢ Δᵢ(e^{iqB}) + μ` reads `B` only on the links with an end at the photon
  site of `a`.
* `AbelianGauge.dependsOn_chamberSitePhase_apply`: the block phase of a site reads `B` only on
  the links based in the block of side `L^k` of the site.
* `AbelianGauge.Extraction.dependsOn_pairTransport`: the transport of a pair reads `B` only on
  the links of its coordinate-order paths.

Mark level, in the text of the sets of the locality premises `hRloc`, `hψloc`, `hUloc` of
`AbelianGauge.hasDerivAt_terminalFineMapsDeriv_blockMaps_and_phases_of_dist`:

* `AbelianGauge.dependsOn_sum_bondDifferenceC_linkPhaseC_marks`,
  `AbelianGauge.dependsOn_chamberSitePhase_marks`, `AbelianGauge.dependsOn_pairTransport_marks`.
* `AbelianGauge.torusBlockIndex_siteCast_torusCast_of_blockIndex_eq`: the unit-block map of the
  step data is constant on the blocks of side `L^k`, the premise `hblk` of the second.
-/

@[expose] public section

noncomputable section

open LatticeGauge LatticeGauge.Abelian

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **An entry of the fine operator reads the links at the photon site of its row** (QED3.tex
31a47c5 l.17543-17551, "a single external bond"): the entry `(a, a')` of `η⁻¹ ∑ᵢ Δᵢ(z) + μ` at
the link field `z = e^{iqB}` (`linkPhaseC`) depends on `B` only on the links `l` with an end at
the photon site of `a` (`l.site = a.1.1` or `l.site + e_{l.dir} = a.1.1`): a row of a difference
reads the link under its bond (`bondDifferenceC_row_congr`). -/
theorem dependsOn_sum_bondDifferenceC_linkPhaseC_apply (q η μ : ℝ)
    (a a' : (X × SignedPerm (Fin (n + 1))) × s) :
    DependsOn (fun B : LatticeLink X (Fin (n + 1)) → ℂ ↦
        ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (linkPhaseC q B) i + (μ : ℂ) • 1 :
          Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
          a a')
      {l | l.site = a.1.1 ∨ l.site + p (Pi.single l.dir 1) = a.1.1} := by
  intro B B' h
  have h' : ∀ (c : X) (ν : Fin (n + 1)), (c = a.1.1 ∨ c + p (Pi.single ν 1) = a.1.1) →
      B ⟨c, ν⟩ = B' ⟨c, ν⟩ := fun c ν hc ↦ h ⟨c, ν⟩ hc
  have hz : linkPhaseC q B (bondLink p a.1) = linkPhaseC q B' (bondLink p a.1) := by
    unfold bondLink
    split_ifs
    · rw [linkPhaseC_linkEquiv, linkPhaseC_linkEquiv, h' a.1.1 (a.1.2.right 0) (Or.inl rfl)]
    · rw [linkPhaseC_linkEquiv, linkPhaseC_linkEquiv,
        h' (a.1.1 - p (Pi.single (a.1.2.right 0) 1)) (a.1.2.right 0)
          (Or.inr (sub_add_cancel _ _))]
  have hD : ∀ i, bondDifferenceC p γ w ρ (linkPhaseC q B) i a a' =
      bondDifferenceC p γ w ρ (linkPhaseC q B') i a a' := fun i ↦
    bondDifferenceC_row_congr p γ w ρ a hz i a'
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, hD]

end AffineSignedPerm

namespace AbelianGauge

open Extraction AffineSignedPerm

/-- **The block phase of a site reads the links of its block** (QED3.tex 31a47c5 l.17337, "The
first phase uses only bonds inside `Δ_y`"): for odd `L` the phase `chamberSitePhase L k q B x`
depends on `B` only on the links based at the reductions of the sites of `ℤ³` in the block of
side `L^k` of the lift of `x` (`complexExtend_nestedContourSumₗ_congr_of_block`). -/
theorem dependsOn_chamberSitePhase_apply {L : ℕ} (hL : Odd L) (k : ℕ) {T : ℕ} (q : ℝ)
    (x : Fin 3 → ZMod T) :
    DependsOn (fun B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ ↦ chamberSitePhase L k q B x)
      {l | ∃ z : Fin 3 → ℤ, blockIndex (L ^ k) z = blockIndex (L ^ k) (ZMod.torusLift x) ∧
        l.site = ZMod.torusCast T z} := by
  intro B B' h
  have hτ : nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
      (fun b ↦ B (LatticeLink.equivCubicalCell.symm b)) (x, 1) =
      nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
        (fun b ↦ B' (LatticeLink.equivCubicalCell.symm b)) (x, 1) := by
    rw [nestedPhaseMap_apply, nestedPhaseMap_apply,
      latticeLinkField_comp_equivCubicalCell_symm B,
      latticeLinkField_comp_equivCubicalCell_symm B']
    exact complexExtend_nestedContourSumₗ_congr_of_block _ hL k _ fun z μ hz ↦
      h ⟨ZMod.torusCast T z, μ⟩ ⟨z, hz, rfl⟩
  exact Units.ext (congrArg (fun τ : ℂ ↦ Complex.exp (Complex.I * q * τ)) hτ)

namespace Extraction

/-- **The transport of a pair reads the links of its paths** (QED3.tex 31a47c5 l.17338-17339,
"uses only bonds in the coordinate box between its endpoints"): `pairTransport q B c c'` depends
on `B` only on the links of the coordinate-order paths from `c` with the offset
`torusOffset c c'` (`contourSumₗ_congr`). -/
theorem dependsOn_pairTransport {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (q : ℝ)
    (c c' : ι → ZMod m) :
    DependsOn (fun B : LatticeLink (ι → ZMod m) ι → ℂ ↦ pairTransport q B c c')
      {l | ∃ w ∈ contourFamily (torusOffset c c'),
        l ∈ pathLinks (Pi.single · (1 : ZMod m)) c w} := by
  intro B₁ B₂ h
  have h' : ∀ w ∈ contourFamily (torusOffset c c'),
      ∀ l ∈ pathLinks (Pi.single · (1 : ZMod m)) c w, B₁ l = B₂ l :=
    fun w hw l hl ↦ h l ⟨w, hw, hl⟩
  change pairTransport q B₁ c c' = pairTransport q B₂ c c'
  rw [pairTransport, pairTransport, LinearMap.complexExtend_apply,
    LinearMap.complexExtend_apply,
    contourSumₗ_congr (Pi.single · (1 : ZMod m)) c (torusOffset c c')
      (A := fun l ↦ (B₁ l).re) (A' := fun l ↦ (B₂ l).re) fun w hw l hl ↦ by
        simp only [h' w hw l hl],
    contourSumₗ_congr (Pi.single · (1 : ZMod m)) c (torusOffset c c')
      (A := fun l ↦ (B₁ l).im) (A' := fun l ↦ (B₂ l).im) fun w hw l hl ↦ by
        simp only [h' w hw l hl]]

end Extraction

variable {C Y : Type*}

/-- **The locality of the fine operator in the marks** (QED3.tex 31a47c5 l.17154-17159,
l.17347-17349, l.17543-17551), in the text of the premise `hRloc` of
`hasDerivAt_terminalFineMapsDeriv_blockMaps_and_phases_of_dist`. PREMISE, named first: the sets
`P c` contain the blocks `blk` of both ends of every link of the support of the direction `D c`,
`c ∈ S` (the property of the print's `P_B`). CONCLUSION: on the torus the entry `(a, a')` of the
fine operator `η⁻¹ ∑ᵢ Δᵢ(e^{iqB(u)}) + μ` at `B(u) = l ↦ A l + ∑ c ∈ S, u c * D c l` depends only
on the marks `x` whose `P x` contains the block of the photon site of `a`. -/
theorem dependsOn_sum_bondDifferenceC_linkPhaseC_marks {n T : ℕ} {s : Type*} [DecidableEq s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ q η μ : ℝ) (S : Finset C)
    (A : LatticeLink (Fin (n + 1) → ZMod T) (Fin (n + 1)) → ℂ)
    (D : C → LatticeLink (Fin (n + 1) → ZMod T) (Fin (n + 1)) → ℂ)
    (blk : (Fin (n + 1) → ZMod T) → Y) (P : C → Finset Y)
    (hP : ∀ c ∈ S, ∀ l, D c l ≠ 0 →
      blk l.site ∈ P c ∧ blk (l.site + Pi.single l.dir 1) ∈ P c)
    (a a' : ((Fin (n + 1) → ZMod T) × SignedPerm (Fin (n + 1))) × s) :
    DependsOn (fun u : C → ℂ ↦
        ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC (ZMod.torusCast T) γ w ρ
            (linkPhaseC q fun l ↦ A l + ∑ c ∈ S, u c * D c l) i + (μ : ℂ) • 1 :
          Matrix (((Fin (n + 1) → ZMod T) × SignedPerm (Fin (n + 1))) × s)
            (((Fin (n + 1) → ZMod T) × SignedPerm (Fin (n + 1))) × s) ℂ) a a')
      {x | blk a.1.1 ∈ P x} := by
  refine ((dependsOn_sum_bondDifferenceC_linkPhaseC_apply (ZMod.torusCast T) γ w ρ q η μ a
    a').comp_add_sum_mul A S D).mono fun c hc ↦ ?_
  obtain ⟨l, hl, hcS, hne⟩ := Set.mem_iUnion₂.1 hc
  rcases hl with hl | hl
  · have h1 := (hP c hcS l hne).1
    rw [hl] at h1
    exact h1
  · have h1 := (hP c hcS l hne).2
    rw [ZMod.torusCast_single] at hl
    rw [hl] at h1
    exact h1

/-- **The locality of the block phases in the marks** (QED3.tex 31a47c5 l.17154-17159, l.17337,
l.17347-17349), in the text of the premise `hψloc` of
`hasDerivAt_terminalFineMapsDeriv_blockMaps_and_phases_of_dist`. PREMISES, named first: the sets
`P c` contain the block `blk` of the base site of every link of the support of `D c`, `c ∈ S`;
`blk` is constant on the blocks of side `L^k` (`hblk`). CONCLUSION: for odd `L` the block phase
of the site `x` at `B(u) = l ↦ A l + ∑ c ∈ S, u c * D c l` depends only on the marks `c` whose
`P c` contains the block of `x`. -/
theorem dependsOn_chamberSitePhase_marks {L : ℕ} (hL : Odd L) (k : ℕ) {T : ℕ} (q : ℝ)
    (S : Finset C) (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (D : C → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (blk : (Fin 3 → ZMod T) → Y)
    (P : C → Finset Y) (hP : ∀ c ∈ S, ∀ l, D c l ≠ 0 → blk l.site ∈ P c)
    (hblk : ∀ (z : Fin 3 → ℤ) (x : Fin 3 → ZMod T),
      blockIndex (L ^ k) z = blockIndex (L ^ k) (ZMod.torusLift x) →
        blk (ZMod.torusCast T z) = blk x)
    (x : Fin 3 → ZMod T) :
    DependsOn (fun u : C → ℂ ↦
        chamberSitePhase L k q (fun l ↦ A l + ∑ c ∈ S, u c * D c l) x)
      {c | blk x ∈ P c} := by
  refine ((dependsOn_chamberSitePhase_apply hL k q x).comp_add_sum_mul A S D).mono
    fun c hc ↦ ?_
  obtain ⟨l, ⟨z, hz, hl⟩, hcS, hne⟩ := Set.mem_iUnion₂.1 hc
  have h1 := hP c hcS l hne
  rw [hl, hblk z x hz] at h1
  exact h1

/-- **The locality of the transports in the marks** (QED3.tex 31a47c5 l.17154-17159,
l.17338-17339, l.17347-17349), in the text of the premise `hUloc` of
`hasDerivAt_terminalFineMapsDeriv_blockMaps_and_phases_of_dist`. PREMISES, named first: the sets
`P c` contain the block `blk` of the base site of every link of the support of `D c`, `c ∈ S`;
the blocks of the base sites of the links of the coordinate-order paths from `c₁` to `c₂` lie in
`σ` (the unit sites of the coordinate box between the endpoints). CONCLUSION: the transport of
the pair `(c₁, c₂)` at `B(u) = l ↦ A l + ∑ c ∈ S, u c * D c l` depends only on the marks `x` whose
`P x` meets `σ`. -/
theorem dependsOn_pairTransport_marks {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} (q : ℝ)
    (S : Finset C) (A : LatticeLink (ι → ZMod T) ι → ℂ)
    (D : C → LatticeLink (ι → ZMod T) ι → ℂ) (blk : (ι → ZMod T) → Y) (P : C → Finset Y)
    (hP : ∀ c ∈ S, ∀ l, D c l ≠ 0 → blk l.site ∈ P c) (c₁ c₂ : ι → ZMod T) (σ : Finset Y)
    (hσ : ∀ w ∈ contourFamily (torusOffset c₁ c₂),
      ∀ l ∈ pathLinks (Pi.single · (1 : ZMod T)) c₁ w, blk l.site ∈ σ) :
    DependsOn (fun u : C → ℂ ↦
        pairTransport q (fun l ↦ A l + ∑ c ∈ S, u c * D c l) c₁ c₂)
      {x | ∃ y ∈ σ, y ∈ P x} := by
  refine ((dependsOn_pairTransport q c₁ c₂).comp_add_sum_mul A S D).mono fun c hc ↦ ?_
  obtain ⟨l, ⟨w, hw, hl⟩, hcS, hne⟩ := Set.mem_iUnion₂.1 hc
  exact ⟨blk l.site, hσ w hw l hl, hP c hcS l hne⟩

/-- **The unit-block map of the step data is constant on the blocks of side `L^k`** (the premise
`hblk` of `dependsOn_chamberSitePhase_marks` at `blk x = torusBlockIndex (L^k) N (siteCast hT x)`,
the block map of `chamberStepInteraction`; QED3.tex 31a47c5 l.17328, "For a unit site `y` let
`Δ_y` be its fine block"): a site of `ℤ^{n+1}` in the block of side `L^k` of the lift of a site
`x` of the torus `(ℤ/T)^{n+1}`, `T = L^k N`, reduces into the unit block of `x`. -/
theorem torusBlockIndex_siteCast_torusCast_of_blockIndex_eq {n L k N T : ℕ} [NeZero L]
    [NeZero N] (hT : T = L ^ k * N) {x : Fin (n + 1) → ZMod T} {z : Fin (n + 1) → ℤ}
    (hz : blockIndex (L ^ k) z = blockIndex (L ^ k) (ZMod.torusLift x)) :
    torusBlockIndex (L ^ k) N (siteCast hT (ZMod.torusCast T z)) =
      torusBlockIndex (L ^ k) N (siteCast hT x) := by
  subst hT
  rw [siteCast_rfl, siteCast_rfl]
  exact torusCoarse_torusCast_of_blockIndex_eq hz

end AbelianGauge
