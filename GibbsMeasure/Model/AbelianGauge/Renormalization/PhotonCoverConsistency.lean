/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau

/-!
# Consistency of the exact photon operators on covers: the finite rows and the pairing

QED3.tex 31a47c5 §subsec:photon-cover-consistency (l.6335–6384): for a cover of side `J ℓ₁` of
the torus of side `ℓ₁`, the periodic pullback `pj^*` satisfies
`⟨pj^* f, pj^* h⟩_{ℓ₂} = J³ ⟨f, h⟩_{ℓ₁}` (l.6345–6346), and every exact photon operator commutes
with it (eq:photon-exact-cover-consistency l.6349–6355, eq:photon-minimizer-cover-consistency
l.6356–6359), from "the finite rows of `d, δ, Δ_sc, Q_j, Q_jᵀ, τ, C` commute with pullback and with
the deck translations" (l.6361–6362) and the uniqueness of the minimiser. The identity is cited
by prop:rgcov-projected-system (l.12949); it is the `one` clause of the projected photon family.

This file compiles the first part on the carrier's objects, at every side `N` and cover degree `J`
(oddness is not used here): the pullback commutes with the projection-compatible unit steps, the
gradient `d⁰`, the divergence `δ`, the curl `d¹` and `Δ = δ d⁰`; it is invariant under the deck
translations; and the pairing identity holds with `J^{|ι|}` (`J³` on `ℤ³`).

The averages `Q_j`, `Q_jᵀ` between the towers of the two tori, `H_k^ph`, `Δ_k`, the block
coordinate `C` and its transpose, `Δ̃_k`, its resolvents, `C_k^{1/2}` and `Sq_k` with its transpose
commute with the pullback along the reduction `torusReduce` of the tori, for every `N ∣ P`, in
`LatticeGauge/Abelian/LineLandauCover` (the averages and `lineLandauMinimizer_comp_torusReduce`),
`LineCoarseCover` (`isWeightedImage_lineCoarseForm`) and `LineSliceCover` (the others, as
`Matrix.IsWeightedImage` of weight `1`); `H_k^ph` also at `photonPullback`
(`OddCover.lineLandauMinimizer_photonPullback`, `PhotonCoverMinimizer`). OWED (not here): the
axial minimiser `A_k^min` of eq:photon-minimizer-cover-consistency (l.6356–6359), and the
operators other than `H_k^ph` stated at `photonPullback`.

## Main results

* `OddCover.gradient_comp_siteProj`, `OddCover.divergence_photonPullback`,
  `OddCover.curl_photonPullback`, `OddCover.divergence_gradient_comp_siteProj`.
* `OddCover.photonPullback_deckShift`: the pullback is invariant under the deck translations.
* `OddCover.sum_photonPullback_mul`: `∑ pj^* f · pj^* h = J^{|ι|} ∑ f h`.
-/

@[expose] public section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

namespace OddCover

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (J N : ℕ) [NeZero J] [NeZero N]

omit [Fintype ι] [NeZero J] [NeZero N] in
/-- The projection of the cover maps the unit steps to the unit steps. -/
theorem siteProj_single (μ : ι) :
    siteProj J N (Pi.single μ (1 : ZMod (J * N))) = Pi.single μ 1 := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [siteProj]
  · simp [siteProj, h]

omit [Fintype ι] [DecidableEq ι] [NeZero J] [NeZero N] in
/-- The projection of the cover is additive on differences. -/
theorem siteProj_sub' (x y : ι → ZMod (J * N)) :
    siteProj J N (x - y) = siteProj J N x - siteProj J N y := by
  rw [eq_sub_iff_add_eq, ← siteProj_add, sub_add_cancel]

omit [Fintype ι] [NeZero J] [NeZero N] in
/-- **The gradient commutes with the periodic pullback**: `d⁰ (χ ∘ p) = pj^* (d⁰ χ)`. -/
theorem gradient_comp_siteProj (χ : (ι → ZMod N) → ℝ) :
    gradient (Pi.single · 1) (χ ∘ siteProj J N) =
      photonPullback J N (gradient (Pi.single · 1) χ) := by
  funext l
  simp only [photonPullback, gradient_apply, LatticeLink.target, Function.comp_apply, linkProj,
    siteProj_add, siteProj_single]

omit [NeZero J] [NeZero N] in
/-- **The divergence commutes with the periodic pullback**: `δ (pj^* A) = (δ A) ∘ p`. -/
theorem divergence_photonPullback (A : LatticeLink (ι → ZMod N) ι → ℝ) :
    Abelian.divergence (Pi.single · 1) (photonPullback J N A) =
      Abelian.divergence (Pi.single · 1) A ∘ siteProj J N := by
  funext x
  simp only [Abelian.divergence_apply, Function.comp_apply, photonPullback, linkProj,
    siteProj_sub', siteProj_single]

omit [NeZero J] [NeZero N] in
/-- **The lattice Laplacian `Δ = δ d⁰` commutes with the periodic pullback.** -/
theorem divergence_gradient_comp_siteProj (χ : (ι → ZMod N) → ℝ) :
    Abelian.divergence (Pi.single · 1) (gradient (Pi.single · 1) (χ ∘ siteProj J N)) =
      Abelian.divergence (Pi.single · 1) (gradient (Pi.single · 1) χ) ∘ siteProj J N := by
  rw [gradient_comp_siteProj, divergence_photonPullback]

omit [Fintype ι] [NeZero J] [NeZero N] in
/-- **The curl commutes with the periodic pullback**: `(d¹ pj^* A)(p) = (d¹ A)(p p)` on every
plaquette, the projected plaquette having the projected corner and the same directions. -/
theorem curl_photonPullback [LinearOrder ι] (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (p : LatticePlaquette (ι → ZMod (J * N)) ι) :
    Abelian.curl (Pi.single · 1) (photonPullback J N A) p =
      Abelian.curl (Pi.single · 1) A ⟨siteProj J N p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  simp only [Abelian.curl_apply, photonPullback, linkProj, siteProj_add, siteProj_single]

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
/-- **The periodic pullback is invariant under the deck translations.** -/
theorem photonPullback_deckShift {R : Type*} (A : LatticeLink (ι → ZMod N) ι → R)
    (l : LatticeLink (ι → ZMod (J * N)) ι) (w : ι → ZMod J) :
    photonPullback J N A ⟨l.site + deckShift J N w, l.dir⟩ = photonPullback J N A l := by
  simp only [photonPullback, linkProj, siteProj_add_deckShift]

/-- **The pairing of two pullbacks** (QED3.tex 31a47c5 l.6345–6346 on the links of `ℤ^ι`):
`⟨pj^* f, pj^* h⟩_{J N} = J^{|ι|} ⟨f, h⟩_N`; every link of the smaller torus has `J^{|ι|}` lifts,
one per deck translation. -/
theorem sum_photonPullback_mul (f h : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∑ l, photonPullback J N f l * photonPullback J N h l =
      (J : ℝ) ^ Fintype.card ι * ∑ l, f l * h l := by
  rw [← Finset.sum_fiberwise univ (linkProj J N), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sum_filter_linkProj_eq]
  have hl : ∀ w : ι → ZMod J,
      linkProj J N ⟨(linkLift J N l).site + deckShift J N w, l.dir⟩ = l := fun w ↦ by
    cases l
    simp [linkProj, linkLift]
  simp only [photonPullback_apply, hl, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, nsmul_eq_mul, Nat.cast_pow]

end OddCover

end AbelianGauge
