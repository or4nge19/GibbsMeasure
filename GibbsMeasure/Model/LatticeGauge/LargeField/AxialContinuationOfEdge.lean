/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureOnDefinedEdge
public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomainsOf

/-!
# The plaquette clause on `Ω₀` does not give the axial continuations: Example X

Review RV111, finding F3 (by hand), compiled at the carrier's objects (coordinator ruling 28
(3)(a)). The staged existence statement O6 of lgt (`ExistsIsAxialContinuationOfAtStatement`)
assumes the plaquette clause `PlaquettesNearOne` (CMP 109 (1.11), (1.14): the plaquettes LYING ON
the region) and concludes `IsAxialContinuationOf` (CMP 109 (iv); CMP 102b Theorem 1), whose
minimisers live in the class `domainRegularSet … (Ω 0)` (CMP 99a p. 77: plaquettes MEETING `Ω₀`,
configurations on the torus).

* `exists_edge_plaquettesNearOne_not_isAxialContinuationOf`: on the two-column domain of Example X
  (`exists_edge_mixedCurvatureSmallOnDefinedOf_notMem_domainRegularSet`), at depth `0`, the field
  `V` of Example X satisfies `PlaquettesNearOne` on `Ω₀` at every threshold `c > 0`, and for every
  constant `εᵥ` with `2 εᵥ ≤ ‖w - 1‖`, every spacing `ξ`, every tube `T ∋ 0`, every `F` and every
  one-step maps `A`, `F` is NOT an axial continuation of `V` along `T` (at `B = 0` the
  continuation would give a minimiser in the class with the data of `V`; the class is empty
  there). With `w = -1 ∈ SU(2)` this is every `εᵥ ≤ 1`. The refutation of the lgt statement
  itself, at the maximal domains of its cube unions, is not made here.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The plaquette clause on `Ω₀` holds and no axial continuation exists** (RV111 F3; the
mismatch of O6: `PlaquettesNearOne`, on the plaquettes lying on `Ω₀`, against the class of
`IsAxialContinuationOf`, on the plaquettes meeting `Ω₀`). At depth `0`, for directions
`μ < ν < κ`, a cube side `1 ≤ Mc`, a torus of side `N ≥ 3 Mc + 1`, any separation `ϱ`, any
one-step maps `A` and any `w ∈ SU(n)`: on the two-column domain sequence of Example X (not the
torus) the field `V` of Example X has every plaquette lying on `Ω₀` within every `c > 0` of `1`,
and for all `εᵥ`, `ξ`, tubes `T ∋ 0` and `F`, if `2 εᵥ ≤ ‖w - 1‖` then `F` is not an axial
continuation of `V` along `T` at the class constant `εᵥ`. -/
theorem exists_edge_plaquettesNearOne_not_isAxialContinuationOf {μ ν κ : ι} (hμν : μ < ν)
    (hνκ : ν < κ) {Mc : ℕ} (hMc : 1 ≤ Mc) (hN : 3 * Mc + 1 ≤ N) (ϱ : ℝ)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 0)), IsDomainSequence L N 0 Mc ϱ Ω ∧
      Ω 0 ≠ univ ∧ ∃ V : LevelField ι n L N 0,
        (∀ c : ℝ, 0 < c → PlaquettesNearOne (Pi.single · 1)
          (Ω 0 : Set (ι → ZMod (towerSize L N 0))) c (Unitary.toUnits ∘ toUnitaryLevelField V)) ∧
        ∀ (εᵥ ξ : ℝ)
          (T : Set (LatticeLink (ι → ZMod (towerSize L N 0)) ι → tracelessSubmodule n))
          (F : (LatticeLink (ι → ZMod (towerSize L N 0)) ι → tracelessSubmodule n) →
            LatticeLink (ι → ZMod (towerSize L N 0)) ι → (Matrix n n ℂ)ˣ),
          0 ∈ T → 2 * εᵥ ≤ ‖(w : Matrix n n ℂ) - 1‖ →
          ¬ IsAxialContinuationOf εᵥ ξ Ω (toUnitaryLevelField V) T F A := by
  obtain ⟨Ω, hseq, -, hne, V, hdef, hemp⟩ :=
    exists_edge_mixedCurvatureSmallOnDefinedOf_notMem_domainRegularSet (L := L) hμν hνκ hMc hN ϱ
      A w
  refine ⟨Ω, hseq, hne, V, fun c hc p hp ↦ ?_, fun εᵥ ξ T F h0 hε h ↦ ?_⟩
  · have himg : ∀ x : ι → ZMod (towerSize L N 0), x ∈ (Ω 0 : Set (ι → ZMod (towerSize L N 0))) →
        x ∈ (Ω (0 - 0)).image (towerIndex L N 0 0) := fun x hx ↦
      Finset.mem_image.2 ⟨x, hx, towerIndex_self x⟩
    have hm : IsMixedPlaquette Ω (Fin.last 0) p := by
      unfold IsMixedPlaquette
      refine ⟨?_, Or.inl rfl⟩
      rcases hp.1 with h | h
      · exact Or.inl (himg _ h)
      · exact Or.inr (Or.inl (himg _ h))
    have hall : ∀ b ∈ p.links (Pi.single · 1), b ∈ retainedBonds L N 0 Ω (Fin.last 0) := by
      intro b hb
      have hmeet : b.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N 0))) := by
        rcases LatticePlaquette.mem_links.1 hb with rfl | rfl | rfl | rfl
        · exact hp.1
        · exact hp.2.1
        · exact hp.2.2.1
        · exact hp.2.2.2
      refine mem_retainedBonds_of_isMixedPlaquette_of_mem_image hseq (Fin.val_last 0) hm hb ?_
      rcases hmeet with h | h
      · exact Or.inl (himg _ h)
      · exact Or.inr (himg _ h)
    have hval := mixedHolonomyOf_mixedData_last_of_forall_mem (K := 0) (A := A) (U := V) hall
    have hsm := hdef c hc (Fin.last 0) p hm (Or.inr hall)
    rw [hval] at hsm
    have hmap : plaquetteHolonomy (Pi.single · 1) (Unitary.toUnits ∘ toUnitaryLevelField V) p =
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
          (plaquetteHolonomy (Pi.single · 1) V p)) := by
      simp only [Function.comp_def, toUnitaryLevelField, plaquetteHolonomy, squareHolonomy,
        map_mul, map_inv]
    rw [hmap, Unitary.val_toUnits_apply, Matrix.specialUnitaryGroup.coe_toUnitary]
    exact hsm
  · obtain ⟨W, hW, -⟩ := h.2 0 h0 (fun _ ↦ zero_mem _) V fun l _ ↦ by
      simp [twistedField, toUnitaryLevelField]
    exact hemp (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) (fun _ ↦ εᵥ)
      (fun _ ↦ εᵥ) hε W hW.1.2.1 hW.1.1

end LatticeGauge.LargeField
