/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberAveragingFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary

/-!
# The abstract block-spin theorems at the leaf's tower on curved data

The theorems stated for a uniformly averaging frame family (`IsUniformAveragingFrame`;
`MultiscaleAveragingFrame*.lean`, the abstract forms of T. Bałaban, CMP 99 (1985), 389, §3) read
the field only through the plaquette class `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₀`. At the leaf's tower
`finestAverageTower L 𝓜` of the extended block average and the adjoint representation (the
package `exists_adjointColour_rep_isUniformAveragingFrame_extended`, `MemberAveragingFrame.lean`),
the `example`s of this file meet every hypothesis of those theorems on depth-`1` data
(`exists_nonconstant_isDomainSequence_one`: `Ω₀` the torus, `Ω₁` nonempty and proper) with a
CURVED `SU(N)`-field: every plaquette within `ε₀ ℓ(p)⁻²` of `1` and the plaquette at the origin
in a plane `(μ₀, ν₀)` not `1` (the one-link field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one`). Each `example`
states the holonomy `≠ 1` together with a conclusion at that field: the first only that the
operator `Δ'_a` is invertible, the others the theorem's conclusion. These witness the
plaquette-class hypothesis of the walk theorems at a curved field; the curved-data witness of the
step-criticality clause (1a) of `IsBalabanRepresentationOfAt` (a minimiser of the region problem
at the mixed data of a curved field) stays owed (`ExtendedStepCriticalAt.lean`).

The first `example` keeps, of the walk expansion at the cubes of the print (GWCover:632,
`IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff`), only the first conjunct of
its conclusion: `Δ'_a` invertible at the leaf's tower on curved data. The next 23 take the other 23
theorems of `MemberAveragingFrame.lean` in its order (the three over a multiscale geometry, among
them the abstract :1399, at `IsDomainSequence.isMultiscaleGeometry` and `k = K = 1`; the others with
`A = M`, `M₀ = 1`, `k = 1`; the contour choice `contourFamily`): the representation enters as a
variable `ρ` with `ρ = adjointColour …`, the data are those of
`exists_nonconstant_isDomainSequence_one` at the theorem's separation, smallness, `ν₁` and `M₁` (or
`⌈2 C⌉`), the field is the one-link field at the theorem's smallness, and the conclusion is the
theorem's own text after its plaquette hypothesis, at the data (its remaining binders, the defining
equations of `D`, `Ωl`, `π`, `σ`, `Ωc` and the sets `S`, kept universal; at
`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le` the cell
`(j, c) = (0, 0)`; in the two walk expansions whose conclusion holds the frame eight times,
`IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist` and
`IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner`, the frame at
the data is bound once by `let Φ`).

The last `example` states the conclusion of GWCover:632
(`IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff`) in full on the same
kind of data: `Δ'_a` invertible, `G'` the absolutely convergent walk sum (3.90), the weighted row
bound and the bound on the walks of each length (3.94), with the frame at the data bound once by
`let Φ`. With it the conclusion of each of the 24 theorems of `MemberAveragingFrame.lean` is
stated at a curved field here (for the patch-box theorem at the cell `(0, 0)`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

/-- **`Δ'_a` invertible at the leaf's tower on curved data** (the first conjunct of the frame form
`IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff` of GWCover:632 at the
package `exists_adjointColour_rep_isUniformAveragingFrame_extended`): for `N ≥ 2` and two
directions `μ₀ < ν₀`, far enough along the order of choice, for `L ≥ 2` there are a torus, a domain
sequence of depth `1` with `Ω₀` the whole torus and `Ω₁` nonempty and proper
(`exists_nonconstant_isDomainSequence_one`), a smallness `ε > 0` and an `SU(N)`-field `U` with
every plaquette within `ε ℓ(p)⁻²` of `1` and its plaquette at the origin in the plane `(μ₀, ν₀)`
NOT `1` (`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the
main's `ε₀`), at which every hypothesis of that theorem holds and the operator `Δ'_a` of the kernel
of the leaf's tower at the adjoint representation is invertible. The theorem's full conclusion on
such data (the walk sum (3.90) and the bounds (3.94) as well) is the last `example` of this file. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
        0 < ε ∧ (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
        IsUnit (multiscaleOperator L 1 Ω
          (fun l ↦ selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
            (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))
            (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily
            (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
              (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                L) N' 1 U j l)) (layer 1 Ω b) z
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))) a) := by
  classical
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, t₀, C, ε₀, ϱc, ν₁, hB, ht₀, hC, hε₀, HM⟩ :=
    hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hε₀ ν₁
      ⌈2 * C⌉₊
  have hCM : 2 * C ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM₁)
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hε₀
  refine ⟨N', M, inferInstance, ϱ, ε₀, Ω, U, hΩ, h0, hne, hout, hε₀, hU, hU1, ?_⟩
  exact (HM N' 1 M 1 M ϱ Ω hΩ h0
    (le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))) one_pos hM5 hML hCM
    hϱM hA hϱ13 hMN hN' (one_dvd _) (by rwa [one_mul]) (one_dvd _) hmarg hν contourFamily
    isContourChoice_contourFamily Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) U ε₀ hε₀.le le_rfl hU).1

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq` (MultiscaleAveragingFrame) at
the leaf's tower and the adjoint representation on curved depth-`1` data: far enough along the order
of choice, for `L ≥ 2`, the depth-`1` data of `exists_nonconstant_isDomainSequence_one` (`Ω₀` the
torus, `Ω₁` nonempty and proper) and the one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (B₀ β : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ B₀ ∧ 0 < β ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (S : Finset ((Fin 4) → ZMod (towerSize L N' 1))),
          (∀ x, layerCorner L 1 Ω x ∈ S → x ∈ S) →
          let Q := cellKernelMatrix L 1 Ω (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun
              j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω c) x ρ)
          IsUnit (cornerGreenSq S L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q
              a) ∧
          ∀ i j : CornerIndex L 1 Ω S (Fin N × Fin N),
          ‖(cornerGreenSq S L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a)⁻¹ i
              j‖ *
              (Real.sqrt (layerScale L 1 Ω i.1.1 ^ (Fintype.card (Fin 4) + 4)) *
                Real.sqrt (layerScale L 1 Ω j.1.1 ^ (Fintype.card (Fin 4) + 4))) ≤
            B₀ * Real.exp (-(β * layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦
              (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω i.1.1 j.1.1)) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, β, ϱ₀, ε₂, hq1, hq2, hq3, HM⟩ := hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁
    hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν 0 hq3 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq3
  refine ⟨B₀, β, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hΩ, h0, hne, hout, hq3, hU, hU1, ?_⟩
  exact HM N' 1 1 Ω hΩ.isMultiscaleGeometry le_rfl h3 (fun j hj hj' ↦ absurd hj' (by omega))
    Finset.univ.toList (Finset.nodup_toList _) (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ))
    contourFamily isContourChoice_contourFamily U ε₂ hq3.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_norm_cornerGreenSq_apply_le`
(MultiscaleAveragingFrameParametrix) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (cK rK : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ cK ∧ 0 < rK ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (S : Finset ((Fin 4) → ZMod (towerSize L N' 1))) (i j : CornerIndex L 1 Ω S (Fin N × Fin
              N)),
          ‖cornerGreenSq S L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 Ω (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l
                  ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
                  (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
                  𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1
                  Ω c) x ρ)) a i j‖ ≤
            cK * (Real.sqrt (layerScale L 1 Ω i.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.sqrt (layerScale L 1 Ω j.1.1 ^ (Fintype.card (Fin 4) + 4))) *
            Real.exp (-(rK * layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦
              (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω i.1.1 j.1.1)) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨cK, rK, ϱK, εK, hq1, hq2, hq3, hq4, HM⟩ := hΦ.exists_norm_cornerGreenSq_apply_le hγ hε₁ hL
    ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν 0 hq4 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq4
  refine ⟨cK, rK, N', M, inferInstance, ϱ, εK, Ω, U, hq1, hq2, hΩ, h0, hne, hout, hq4, hU, hU1, ?_⟩
  exact HM N' 1 1 Ω hΩ.isMultiscaleGeometry le_rfl h3 (fun j hj hj' ↦ absurd hj' (by omega))
    Finset.univ.toList (Finset.nodup_toList _) (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ))
    contourFamily isContourChoice_contourFamily U εK hq4.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`
(MultiscaleAveragingFrameParametrix) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (B₀ b : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ B₀ ∧ 0 < b ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ Ωc : ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1)), Ωc = (fun n ↦ Ω n ∩ torusBox
            (0 - fun _ ↦ (patchRadius L M M 0 n : ZMod (towerSize L N' 1)))
            (2 * patchRadius L M M 0 n)) →
          IsUnit (cornerGreenSq (Ωc 0) L 1 Ωc (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U
              l)))
              (cellKernelMatrix L 1 Ωc (fun b x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
                  l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
                  (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
                  𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1
                  Ωc b) x ρ)) a) ∧
          ∀ i i' : CornerIndex L 1 Ωc (Ωc 0) (Fin N × Fin N),
          ‖(cornerGreenSq (Ωc 0) L 1 Ωc (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 Ωc (fun b x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
                  l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
                  (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
                  𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1
                  Ωc b) x ρ)) a)⁻¹ i i'‖ *
              (Real.sqrt (layerScale L 1 Ωc i.1.1 ^ (Fintype.card (Fin 4) + 4)) *
                Real.sqrt (layerScale L 1 Ωc i'.1.1 ^ (Fintype.card (Fin 4) + 4))) ≤
            B₀ * Real.exp (-(b * layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦
              (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ωc i.1.1 i'.1.1))
                  := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, b, ϱc, ε₂, hq1, hq2, hq3, HM⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq3 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq3
  refine ⟨B₀, b, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hΩ, h0, hne, hout, hq3, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 hϱ hA hϱM (one_dvd _) (by rwa [one_mul]) (one_dvd _) 0 0 (fun ν ↦
    by simp) (hmarg 0 (by omega)) contourFamily isContourChoice_contourFamily U ε₂ hq3.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (c₁ r₁ t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ c₁ ∧ 0 < r₁ ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧
        (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Q := cellKernelMatrix L 1 Ω (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
            l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
            (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω c) x ρ)
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) c) x
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        let e := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ if x.1.1 ∈ torusBox
            (β.1.2 - fun _ ↦
          ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1))) then
          (1 : ℝ) else 0
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦
            (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
              Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                    y.1.1)).toNNReal)
          (∑ β, ((1 - cutoffDiagonal (e β)) * cornerGreenSq univ L 1 Ω (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a *
            cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map (‖·‖)) :
            ℝ) ≤
          c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨c₁, r₁, t₀, ϱc, ε₂, hq1, hq2, hq3, hq4, HM⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq4 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq4
  refine ⟨c₁, r₁, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hq3, hΩ, h0, hne, hout, hq4, hU,
    hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 hM5 hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa [one_mul])
    (one_dvd _) hmarg contourFamily isContourChoice_contourFamily U ε₂ hq4.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (c₁ r₁ t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ c₁ ∧ 0 < r₁ ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧
        (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Q := cellKernelMatrix L 1 Ω (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
            l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
            (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω c) x ρ)
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) c) x
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        let e := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ if x.1.1 ∈ torusBox
            (β.1.2 - fun _ ↦
          ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1))) then
          (1 : ℝ) else 0
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦
            (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
              Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                    y.1.1)).toNNReal)
          (∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L 1 Ω (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a *
            cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤
          c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨c₁, r₁, t₀, ϱc, ε₂, hq1, hq2, hq3, hq4, HM⟩ :=
    hΦ.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq4 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq4
  refine ⟨c₁, r₁, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hq3, hΩ, h0, hne, hout, hq4, hU,
    hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 hM5 hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa [one_mul])
    (one_dvd _) hmarg contourFamily isContourChoice_contourFamily U ε₂ hq4.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (c₃ t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ c₃ ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) c) x
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦
          coverCutoff L N' 1 M Ω β.1.1 β.1.2 y.1.1
        let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦ if y.1.1 ∈
            torusBox (β.1.2 -
          fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1)))
          then (1 : ℝ) else 0
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦
            (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
              Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                    y.1.1)).toNNReal)
          (∑ β, (((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
              cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
              ((π β).toMatrix : Matrix _ _ ℂ)).map (‖·‖)) : ℝ) ≤
          c₃ * (L : ℝ) ^ 2 / M := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨c₃, t₀, ϱc, ε₂, hq1, hq2, hq3, HM⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq3 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq3
  refine ⟨c₃, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hΩ, h0, hne, hout, hq3, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 hM5 hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa [one_mul])
    (one_dvd _) hmarg contourFamily isContourChoice_contourFamily U ε₂ hq3.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (c₃ t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ c₃ ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) c) x
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦
          coverCutoff L N' 1 M Ω β.1.1 β.1.2 y.1.1
        let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦ if y.1.1 ∈
            torusBox (β.1.2 -
          fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1)))
          then (1 : ℝ) else 0
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦
            (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
              Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                    y.1.1)).toNNReal)
          (∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
              cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
              ((π β).toMatrix : Matrix _ _ ℂ)) : ℝ) ≤
          c₃ * (L : ℝ) ^ 2 / M := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨c₃, t₀, ϱc, ε₂, hq1, hq2, hq3, HM⟩ :=
    hΦ.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq3 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq3
  refine ⟨c₃, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hΩ, h0, hne, hout, hq3, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 hM5 hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa [one_mul])
    (one_dvd _) hmarg contourFamily isContourChoice_contourFamily U ε₂ hq3.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
        0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
          ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωl β 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Q := cellKernelMatrix L 1 Ω (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
            l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
            (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω c) x ρ)
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) c) x
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
          (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a) *
            chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a)) *
          (averageOn univ L 1 Ω Q)ᴴ
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        let e := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ if x.1.1 ∈ torusBox
            (β.1.2 - fun _ ↦
          ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1))) then
          (1 : ℝ) else 0
        let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦
          coverCutoff L N' 1 M Ω β.1.1 β.1.2 y.1.1
        let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦ if y.1.1 ∈
            torusBox (β.1.2 -
          fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1)))
          then (1 : ℝ) else 0
        (∀ β, IsUnit (K' β)) ∧
        cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a *
            ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) =
          1 + ∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L 1 Ω (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a *
              cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
            ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a - Kg β) *
              cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
            ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
              cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
              ((π β).toMatrix : Matrix _ _ ℂ) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨ϱc, ε₂, hq1, HM⟩ := hΦ.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq hγ hε₁ hC₀ hCρ
    hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq1 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  have hϱ8 : (8 * Fintype.card (Fin 4) * M : ℝ) ≤ ϱ * L := by
    have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
    have h1 : (0 : ℝ) ≤ Fintype.card (Fin 4) * M := by positivity
    have h2 : (Fintype.card (Fin 4) * M : ℝ) ≤ Fintype.card (Fin 4) * M * L :=
      le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq1
  refine ⟨N', M, inferInstance, ϱ, ε₂, Ω, U, hΩ, h0, hne, hout, hq1, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 (by omega) hMN hN' hϱ8 hϱ hA hϱM (one_dvd _) (by rwa [one_mul])
    (one_dvd _) hmarg contourFamily isContourChoice_contourFamily U ε₂ hq1.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_ringInverse_mul_coverBump_sq_sub_eq`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
        0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (j : ℕ), j ≤ 1 → 2 * patchRadius L M M j 0 ≤ towerSize L N' 1 →
          ∀ c ∈ coverCentres L N' 1 M Ω j,
          ∀ (Ωc : ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ n, Ωc n = Ω n ∩
            torusBox (c - fun _ ↦ (patchRadius L M M j n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M j n)) →
          ∀ (σ : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωc 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
        let Δ := multiscaleOperatorOn univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U
            l)))
          (cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω b) z ρ)) a
        let Δl := multiscaleOperatorOn (Ωc 0) L 1 Ωc (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L 1 Ωc (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ωc b) z ρ))
              a
        let χ := fun x : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
          x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))} ↦ coverBump (6 * (M * L ^ j)) c
              x.1.1
        IsUnit Δ ∧ IsUnit Δl ∧
        Ring.inverse Δ * (cutoffDiagonal χ * cutoffDiagonal χ) -
            cutoffDiagonal χ * chartInverse σ Δl * cutoffDiagonal χ =
          Ring.inverse Δ * ⁅cutoffDiagonal χ, Δ⁆ * chartInverse σ Δl * cutoffDiagonal χ := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨ϱc, ε₂, hq1, HM⟩ := hΦ.exists_ringInverse_mul_coverBump_sq_sub_eq hγ hε₁ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq1 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq1
  refine ⟨N', M, inferInstance, ϱ, ε₂, Ω, U, hΩ, h0, hne, hout, hq1, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 (by omega) hϱ13 hϱ hA hϱM (one_dvd _) (by rwa [one_mul]) (one_dvd
    _) contourFamily isContourChoice_contourFamily U ε₂ hq1.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (c t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ c ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          let Q := cellKernelMatrix L 1 Ω (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun
              j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω c) x ρ)
          IsUnit (cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              Q a) ∧
          (∀ t : ℝ, 0 ≤ t → t ≤ t₀ → ∀ x : CornerIndex L 1 Ω univ (Fin N × Fin N),
            ∑ y : CornerIndex L 1 Ω univ (Fin N × Fin N),
              Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1 y.1.1) *
              ‖Ring.inverse (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
                  (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a) x y‖ ≤ c) ∧
          (∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
            (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦
              (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
                Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
                Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                  (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                      y.1.1)).toNNReal)
              (Ring.inverse (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
                  (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a)) : ℝ) ≤ c) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨c, t₀, ϱc, ε₂, hq1, hq2, hq3, HM⟩ :=
    hΦ.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq3 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq3
  refine ⟨c, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hΩ, h0, hne, hout, hq3, hU, hU1, ?_⟩
  exact HM N' 1 Ω ϱ hΩ.isMultiscaleGeometry h3 hϱ (fun j hj hj' ↦ absurd hj' (by omega))
    contourFamily isContourChoice_contourFamily U ε₂ hq3.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (B₀ b : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ B₀ ∧ 0 < b ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) c) x
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        ∀ τ : ℝ, 0 < τ → τ ≤ b →
          2 * Fintype.card (Fin 4) * Real.log L ≤ τ / 2 / 2 * (ϱ - 1) →
        ∀ (η : ℝ) (X : D → Matrix (CornerIndex L 1 Ω univ (Fin N × Fin N)) (CornerIndex L 1 Ω univ
            (Fin N × Fin N)) ℂ), 0 ≤ η →
          (∀ β (x : CornerIndex L 1 Ω univ (Fin N × Fin N)), ∑ z : CornerIndex L 1 Ω univ (Fin N ×
              Fin N),
            (if h β z ≠ 0 then Real.exp (τ * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
              (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1 z.1.1) /
              (Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
                Real.sqrt (layerScale L 1 Ω z.1.1 ^ (Fintype.card (Fin 4) + 4))) else 0) *
            ‖X β x z‖ ≤ η) →
        ∀ t : ℝ, 0 ≤ t → t ≤ τ / 2 →
        (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦
            (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
              Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                    y.1.1)).toNNReal)
          (∑ β, (X β * cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map
            (‖·‖)) : ℝ) ≤
          ((3 * 2 ^ Fintype.card (Fin 4) : ℕ) : ℝ) *
            (B₀ * η * ((Fintype.card (Fin N × Fin N) : ℝ) * layerSumConst (Fintype.card (Fin 4)) L
                (τ / 2))) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, b, ϱc, ε₂, hq1, hq2, hq3, HM⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq3 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq3
  refine ⟨B₀, b, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hΩ, h0, hne, hout, hq3, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 hM5 hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa [one_mul])
    (one_dvd _) hmarg contourFamily isContourChoice_contourFamily U ε₂ hq3.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (B₀ b : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ B₀ ∧ 0 < b ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun c x ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) c) x
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        ∀ τ : ℝ, 0 < τ → τ ≤ b →
          2 * Fintype.card (Fin 4) * Real.log L ≤ τ / 2 / 2 * (ϱ - 1) →
        ∀ (η : ℝ) (X : D → Matrix (CornerIndex L 1 Ω univ (Fin N × Fin N)) (CornerIndex L 1 Ω univ
            (Fin N × Fin N)) ℂ), 0 ≤ η →
          (∀ β (x : CornerIndex L 1 Ω univ (Fin N × Fin N)), ∑ z : CornerIndex L 1 Ω univ (Fin N ×
              Fin N),
            (if h β z ≠ 0 then Real.exp (τ * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
              (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1 z.1.1) /
              (Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
                Real.sqrt (layerScale L 1 Ω z.1.1 ^ (Fintype.card (Fin 4) + 4))) else 0) *
            ‖X β x z‖ ≤ η) →
        ∀ t : ℝ, 0 ≤ t → t ≤ τ / 2 →
        (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦
            (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
              Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                    y.1.1)).toNNReal)
          (∑ β, X β * cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ)
              ≤
          ((3 * 2 ^ Fintype.card (Fin 4) : ℕ) : ℝ) *
            (B₀ * η * ((Fintype.card (Fin N × Fin N) : ℝ) * layerSumConst (Fintype.card (Fin 4)) L
                (τ / 2))) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, b, ϱc, ε₂, hq1, hq2, hq3, HM⟩ :=
    hΦ.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq3 0 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq3
  refine ⟨B₀, b, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hΩ, h0, hne, hout, hq3, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 hM5 hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa [one_mul])
    (one_dvd _) hmarg contourFamily isContourChoice_contourFamily U ε₂ hq3.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_exp_coverBump_pieces_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (B₁ B₂ C₁ C₂ t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧
        Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (j : ℕ), j ≤ 1 → 2 * patchRadius L M M j 0 ≤ towerSize L N' 1 →
          ∀ c ∈ coverCentres L N' 1 M Ω j,
          ∀ (Ωc : ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ n, Ωc n = Ω n ∩
            torusBox (c - fun _ ↦ (patchRadius L M M j n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M j n)) →
          ∀ (σ : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωc 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
        let Δ := multiscaleOperatorOn univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U
            l)))
          (cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω b) z ρ)) a
        let Δl := multiscaleOperatorOn (Ωc 0) L 1 Ωc (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L 1 Ωc (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ωc b) z ρ))
              a
        let χ := fun x : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
          x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))} ↦ coverBump (6 * (M * L ^ j)) c
              x.1.1
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        (weightedRowNorm (fun u v : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
            x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))} ↦
            (⟨(layerScale L 1 Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
              fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω
                  u.1.1 v.1.1),
              mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
            (Ring.inverse Δ) : ℝ) ≤ B₁ * Real.sqrt (Fintype.card (Fin N × Fin N)) ∧
        (weightedRowNorm (fun u v : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
            x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))} ↦
            (⟨(layerScale L 1 Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
              fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω
                  u.1.1 v.1.1),
              mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
            (chartInverse σ Δl) : ℝ) ≤ B₁ * Real.sqrt (Fintype.card (Fin N × Fin N)) ∧
        (weightedRowNorm (fun u v : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
            x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))} ↦
            (⟨(layerScale L 1 Ω u.1.1 / layerScale L 1 Ω v.1.1) ^ 2 * Real.exp (t * layerDist
              (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L
                  N' 1))))
              (L : ℝ) 1 Ω u.1.1 v.1.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
            (⁅cutoffDiagonal χ, Δ⁆ * chartInverse σ Δl * cutoffDiagonal χ) : ℝ) ≤
          (Fintype.card (Fin 4) * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
            Fintype.card (Fin 4) * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 +
            a * (Fintype.card (Fin 4) * (C₁ * L / M))) * (B₂ * Real.sqrt (Fintype.card (Fin N × Fin
                N))) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₁, B₂, C₁, C₂, t₀, ϱc, ε₂, ν₁, hq1, hq2, hq3, hq4, hq5, hq6, HM⟩ :=
    hΦ.exists_weightedRowNorm_exp_coverBump_pieces_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq6 ν₁ 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq6
  refine ⟨B₁, B₂, C₁, C₂, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hq3, hq4, hq5, hΩ, h0,
    hne, hout, hq6, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos (by omega) hϱ13 hϱ hA hϱM (one_dvd _) (by rwa [one_mul])
    (one_dvd _) hν contourFamily isContourChoice_contourFamily U ε₂ hq6.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (B₀ X t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ B₀ ∧ 0 ≤ X ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧
        (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (j : ℕ), j ≤ 1 → 2 * patchRadius L M M j 0 ≤ towerSize L N' 1 →
          ∀ c ∈ coverCentres L N' 1 M Ω j,
          ∀ (Ωc : ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ n, Ωc n = Ω n ∩
            torusBox (c - fun _ ↦ (patchRadius L M M j n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M j n)) →
          ∀ (σ : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωc 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
        let Δ := multiscaleOperatorOn univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U
            l)))
          (cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω b) z ρ)) a
        let Δl := multiscaleOperatorOn (Ωc 0) L 1 Ωc (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L 1 Ωc (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ωc b) z ρ))
              a
        let r := fun u : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
          x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))} ↦
          if layerCorner L 1 Ω u.1.1 ∈ torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) :
            ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ j))) then (1 : ℝ) else 0
        let s := fun v : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
          x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))} ↦
          if coverCutoff L N' 1 M Ω j c (layerCorner L 1 Ω v.1.1) ≠ 0 then (1 : ℝ) else 0
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        (weightedRowNorm (fun u y : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
            x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))} ↦
            (⟨((L : ℝ) ^ 2 * layerScale L 1 Ω u.1.1 ^ 2 * layerScale L 1 Ω y.1.1 ^ 2)⁻¹ *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω u.1.1 y.1.1),
              mul_nonneg (inv_nonneg.2 (by positivity)) (Real.exp_pos _).le⟩ : ℝ≥0))
            (cutoffDiagonal r * (Ring.inverse Δ * Ring.inverse Δ -
              chartInverse σ Δl * chartInverse σ Δl) * cutoffDiagonal s) : ℝ) ≤
          2 * B₀ * B₀ * (X / M + Real.exp (-(2 * t₀ * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, X, t₀, ϱc, ε₂, ν₁, hq1, hq2, hq3, hq4, HM⟩ :=
    hΦ.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq4 ν₁ 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq4
  refine ⟨B₀, X, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hq3, hΩ, h0, hne, hout, hq4, hU,
    hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos (by omega) hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hν contourFamily isContourChoice_contourFamily U ε₂ hq4.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (B₀ X r t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ B₀ ∧ 0 ≤ X ∧ 0 < r ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧
        (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (j : ℕ), j ≤ 1 → 2 * patchRadius L M M j 0 ≤ towerSize L N' 1 →
          ∀ c ∈ coverCentres L N' 1 M Ω j,
          ∀ (Ωc : ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ n, Ωc n = Ω n ∩
            torusBox (c - fun _ ↦ (patchRadius L M M j n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M j n)) →
          ∀ (σ : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωc 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
        let Q := cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
            l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
            (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω b) z ρ)
        let Δl := multiscaleOperatorOn (Ωc 0) L 1 Ωc (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L 1 Ωc (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ωc b) z ρ))
              a
        let h := fun x : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω j c x.1.1
        let e := fun x : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦ if x.1.1 ∈ torusBox (c - fun _ ↦
          ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ j))) then
          (1 : ℝ) else 0
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → ∀ x : CornerIndex L 1 Ω univ (Fin N × Fin N),
        ∑ z : CornerIndex L 1 Ω univ (Fin N × Fin N), (if h z ≠ 0 then Real.exp (t * layerDist
            (addCayley
            (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L :
                ℝ) 1 Ω
              x.1.1 z.1.1) /
            (Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.sqrt (layerScale L 1 Ω z.1.1 ^ (Fintype.card (Fin 4) + 4))) else 0) *
          ‖(cutoffDiagonal e * (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a -
            averageOn univ L 1 Ω Q * (chartInverse σ Δl * chartInverse σ Δl) *
            (averageOn univ L 1 Ω Q)ᴴ)) x z‖ ≤
          B₀ * (X / M + Real.exp (-(r * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, X, r, t₀, ϱc, ε₂, ν₁, hq1, hq2, hq3, hq4, hq5, HM⟩ :=
    hΦ.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq5 ν₁ 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq5
  refine ⟨B₀, X, r, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hq3, hq4, hΩ, h0, hne, hout,
    hq5, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos (by omega) hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hν contourFamily isContourChoice_contourFamily U ε₂ hq5.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (c₁ X r₁ t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ c₁ ∧ 0 ≤ X ∧ 0 < r₁ ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧
        (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
          ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωl β 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Q := cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
            l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
            (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω b) z ρ)
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) b) z
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
          (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a) *
            chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a)) *
          (averageOn univ L 1 Ω Q)ᴴ
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        let e := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ if x.1.1 ∈ torusBox
            (β.1.2 - fun _ ↦
          ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1))) then
          (1 : ℝ) else 0
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦
            (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
              Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                    y.1.1)).toNNReal)
          (∑ β, (cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a - Kg β) *
            cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map (‖·‖)) :
            ℝ) ≤
          c₁ * (X / M + Real.exp (-(r₁ * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨c₁, X, r₁, t₀, ϱc, ε₂, ν₁, hq1, hq2, hq3, hq4, hq5, HM⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq5 ν₁ 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq5
  refine ⟨c₁, X, r₁, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hq3, hq4, hΩ, h0, hne, hout,
    hq5, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos hM5 hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₂ hq5.le le_rfl
    hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (c₁ X r₁ t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ c₁ ∧ 0 ≤ X ∧ 0 < r₁ ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧
        (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
          ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωl β 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Q := cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
            l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
            (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω b) z ρ)
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) b) z
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
          (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a) *
            chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a)) *
          (averageOn univ L 1 Ω Q)ᴴ
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        let e := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ if x.1.1 ∈ torusBox
            (β.1.2 - fun _ ↦
          ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1))) then
          (1 : ℝ) else 0
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦
            (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
              Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                    y.1.1)).toNNReal)
          (∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a - Kg β) *
            cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤
          c₁ * (X / M + Real.exp (-(r₁ * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨c₁, X, r₁, t₀, ϱc, ε₂, ν₁, hq1, hq2, hq3, hq4, hq5, HM⟩ :=
    hΦ.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq5 ν₁ 0
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq5
  refine ⟨c₁, X, r₁, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hq3, hq4, hΩ, h0, hne, hout,
    hq5, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos hM5 hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₂ hq5.le le_rfl
    hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
          ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωl β 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Q := cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
            l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
            (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω b) z ρ)
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) b) z
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
          (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a) *
            chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a)) *
          (averageOn univ L 1 Ω Q)ᴴ
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        let e := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ if x.1.1 ∈ torusBox
            (β.1.2 - fun _ ↦
          ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1))) then
          (1 : ℝ) else 0
        let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦
          coverCutoff L N' 1 M Ω β.1.1 β.1.2 y.1.1
        let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦ if y.1.1 ∈
            torusBox (β.1.2 -
          fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1)))
          then (1 : ℝ) else 0
        let R := -(∑ β, (1 - cutoffDiagonal (e β)) *
              cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a
                  *
              cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
            ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a - Kg β) *
              cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
            ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
              cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
              ((π β).toMatrix : Matrix _ _ ℂ))
        (∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
          (weightedRowNorm (fun x y : CornerIndex L 1 Ω univ (Fin N × Fin N) ↦
            (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
              Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
                (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                    y.1.1)).toNNReal)
            R : ℝ) < 1 / 2) ∧
        IsUnit (cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q
            a) ∧
        HasSum (fun n : ℕ ↦ (∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) *
          cutoffDiagonal (h β)) * R ^ n)
          (Ring.inverse (cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary
              (U l))) Q a)) := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨t₀, ϱc, ε₂, ν₁, M₁, hq1, hq2, HM⟩ :=
    hΦ.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq2 ν₁ M₁
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq2
  refine ⟨t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hΩ, h0, hne, hout, hq2, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos hM₁ hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₂ hq2.le le_rfl
    hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_weightedRowNorm_ringInverse_cornerGreenSq_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (c₀ t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ c₀ ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
          ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωl β 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Q := cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
            l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
            (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω b) z ρ)
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) b) z
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
          (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a) *
            chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a)) *
          (averageOn univ L 1 Ω Q)ᴴ
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        let e := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ if x.1.1 ∈ torusBox
            (β.1.2 - fun _ ↦
          ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1))) then
          (1 : ℝ) else 0
        let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦
          coverCutoff L N' 1 M Ω β.1.1 β.1.2 y.1.1
        let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦ if y.1.1 ∈
            torusBox (β.1.2 -
          fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1)))
          then (1 : ℝ) else 0
        let R := -(∑ β, (1 - cutoffDiagonal (e β)) *
              cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a
                  *
              cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
            ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a - Kg β) *
              cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
            ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
              cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
              ((π β).toMatrix : Matrix _ _ ℂ))
        let C₀ := ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
        let w := fun (t : ℝ) (x y : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦
          (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
            Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
            Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
              (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                  y.1.1)).toNNReal
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
          (weightedRowNorm (w t) C₀ : ℝ) ≤ c₀ ∧
          (∀ n : ℕ, (weightedRowNorm (w t) (C₀ * R ^ n) : ℝ) ≤ c₀ * (1 / 2) ^ n) ∧
          (weightedRowNorm (w t) (Ring.inverse (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a)) :
            ℝ) ≤ 2 * c₀ := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨c₀, t₀, ϱc, ε₂, ν₁, M₁, hq1, hq2, hq3, HM⟩ :=
    hΦ.exists_weightedRowNorm_ringInverse_cornerGreenSq_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq3 ν₁ M₁
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq3
  refine ⟨c₀, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hΩ, h0, hne, hout, hq3, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos hM₁ hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₂ hq3.le le_rfl
    hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (c₀ t₀ c₁ r₁ c₂ X r₂ c₃ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ c₀ ∧ 0 < t₀ ∧ 0 ≤ c₁ ∧ 0 < r₁ ∧ 0 ≤ c₂ ∧ 0 ≤ X ∧ 0 < r₂ ∧ 0 ≤ c₃ ∧
        IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
        0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
          ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωl β 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Q := cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
            l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
            (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω b) z ρ)
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) b) z
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
          (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a) *
            chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a)) *
          (averageOn univ L 1 Ω Q)ᴴ
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        let e := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ if x.1.1 ∈ torusBox
            (β.1.2 - fun _ ↦
          ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1))) then
          (1 : ℝ) else 0
        let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦
          coverCutoff L N' 1 M Ω β.1.1 β.1.2 y.1.1
        let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦ if y.1.1 ∈
            torusBox (β.1.2 -
          fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1)))
          then (1 : ℝ) else 0
        let P := fun β : D ↦ cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
        let T := fun β : D ↦ -((1 - cutoffDiagonal (e β)) *
              cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a
                  *
              cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
            cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a - Kg β) *
              cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
            ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
              cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
              ((π β).toMatrix : Matrix _ _ ℂ))
        let w := fun (t : ℝ) (x y : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦
          (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
            Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
            Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
              (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                  y.1.1)).toNNReal
        let q := c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) +
          c₂ * (X / M + Real.exp (-(r₂ * (2 * (M : ℝ) / (5 * L) - 2)))) + c₃ * (L : ℝ) ^ 2 / M
        q < 1 / 2 ∧ IsUnit (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a) ∧
        HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → D) ↦ walkProd P T ω.2)
          (Ring.inverse (cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary
              (U l))) Q a)) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
          (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ c₀ ∧
          (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) ≤ q ∧
          ∀ n : ℕ, (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) :
            ℝ) ≤ c₀ * q ^ n := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨c₀, t₀, ϱc, ε₂, c₁, r₁, c₂, X, r₂, c₃, ν₁, M₁, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8,
    hq9, HM⟩ := hΦ.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add hγ hε₁ hC₀ hCρ hρ hL
    ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq3 ν₁ M₁
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq3
  refine ⟨c₀, t₀, c₁, r₁, c₂, X, r₂, c₃, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hq4, hq5, hq6,
    hq7, hq8, hq9, hΩ, h0, hne, hout, hq3, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos hM₁ hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₂ hq3.le le_rfl
    hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (c₀ t₀ : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ c₀ ∧ 0 < t₀ ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧
        (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
          ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' 1)))),
          D = (range (1 + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1) →
          ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod (towerSize L N' 1))), (∀ β n, Ωl β n = Ω n ∩
            torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1)))
              (2 * patchRadius L M M β.1.1 n)) →
          ∀ (π : ∀ β, CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N) ≃. CornerIndex L 1 Ω univ (Fin
              N × Fin N)),
          (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
          ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ωl β 0} ≃.
            {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) //
              x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' 1)))}),
          (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
            (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
        let Q := cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j
            l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
            (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 Ω b) z ρ)
        let Ql := fun β : D ↦ cellKernelMatrix L 1 (Ωl β)
          (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily (fun j l ↦
              Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
              (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) (layer 1 (Ωl β) b) z
              ρ)
        let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) (Ql β) a
        let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
          (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a) *
            chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (Ql β) a)) *
          (averageOn univ L 1 Ω Q)ᴴ
        let h := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ coverCutoff L N' 1 M Ω
            β.1.1 β.1.2 x.1.1
        let e := fun (β : D) (x : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦ if x.1.1 ∈ torusBox
            (β.1.2 - fun _ ↦
          ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1))) then
          (1 : ℝ) else 0
        let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦
          coverCutoff L N' 1 M Ω β.1.1 β.1.2 y.1.1
        let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) (Fin N × Fin N)) ↦ if y.1.1 ∈
            torusBox (β.1.2 -
          fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' 1))) (2 * (2 * (M * L ^ β.1.1)))
          then (1 : ℝ) else 0
        let P := fun β : D ↦ cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
        let T := fun β : D ↦ -((1 - cutoffDiagonal (e β)) *
              cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a
                  *
              cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
            cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω (fun l ↦ ρ
                (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a - Kg β) *
              cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
            ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
              cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
              ((π β).toMatrix : Matrix _ _ ℂ))
        let w := fun (t : ℝ) (x y : CornerIndex L 1 Ω univ (Fin N × Fin N)) ↦
          (Real.sqrt (layerScale L 1 Ω y.1.1 ^ (Fintype.card (Fin 4) + 4)) /
            Real.sqrt (layerScale L 1 Ω x.1.1 ^ (Fintype.card (Fin 4) + 4)) *
            Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦
              (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω x.1.1
                  y.1.1)).toNNReal
        IsUnit (cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q
            a) ∧
        HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → D) ↦ walkProd P T ω.2)
          (Ring.inverse (cornerGreenSq univ L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary
              (U l))) Q a)) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
          (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ c₀ ∧
          (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) < 1 / 2 ∧
          ∀ n : ℕ, (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) :
            ℝ) ≤ c₀ * (1 / 2) ^ n := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨c₀, t₀, ϱc, ε₂, ν₁, M₁, hq1, hq2, hq3, HM⟩ :=
    hΦ.exists_isUnit_hasSum_walkProd_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq3 ν₁ M₁
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq3
  refine ⟨c₀, t₀, N', M, inferInstance, ϱ, ε₂, Ω, U, hq1, hq2, hΩ, h0, hne, hout, hq3, hU, hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos hM₁ hMN hN' hML hϱ13 hϱ hA hϱM (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hν hmarg contourFamily isContourChoice_contourFamily U ε₂ hq3.le le_rfl
    hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist`
(MultiscaleAveragingFrameWalk) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. The frame of the
package at the data, the theorem's `Φ N k F U` at `N'`, `k = 1`, `contourFamily` and the field, is
bound once by `let Φ`. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (B₀ t₀ C : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ B₀ ∧ 0 < t₀ ∧ 0 ≤ C ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧
        (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
        let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 1)) ↦ contourFrameOfTower _ L N' 1
          contourFamily (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) b z ρ
        IsUnit (multiscaleOperator
          L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω
              (fun b z ↦ Φ (layer 1 Ω b) z)) a)
          ∧ HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (1 + 1) ×ˢ univ).filter fun β : ℕ ×
              ((Fin 4) →
          ZMod (towerSize L N' 1)) ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1)) ↦ walkProd (fun β ↦
          cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) ↦
              coverCutoff L N' 1 M Ω β.1.1 β.1.2
          x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' 1)) ×
              (Fin N × Fin N) // x.1 ∈ Ω 0
          ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 0 : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L
              1
          (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N'
              1)))
          (2 * patchRadius L M M β.1.1 n)) (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1
              n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) →
              ZMod (towerSize L N'
          1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal
              (fun x : ((Fin 4) → ZMod
          (towerSize L N' 1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1),
              multiscaleOperator L 1 Ω (fun
          l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω (fun b z ↦ Φ
              (layer 1 Ω b) z)) a⁆ *
          chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N ×
              Fin N) // x.1 ∈ Ω 0 ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 0 : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L
              1
          (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N'
              1)))
          (2 * patchRadius L M M β.1.1 n)) (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1
              n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) →
              ZMod (towerSize L N'
          1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse
              (multiscaleOperator L 1 Ω
          (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω (fun b z
              ↦ Φ (layer 1 Ω b) z)) a)) ∧ ∀ t
          : ℝ, 0 ≤ t → t ≤ t₀ → ∀ (n : ℕ) (ω : Fin (n + 1) → ↥((range (1 + 1) ×ˢ univ).filter fun β
              : ℕ
          × ((Fin 4) → ZMod (towerSize L N' 1)) ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1)),
              (weightedRowNorm (fun r y
          : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) ↦ (⟨(layerScale L 1 Ω y.1 ^ 2)⁻¹ *
              Real.exp (t * walkDist (
          layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod
              (towerSize L N' 1)))) (L
          : ℝ) 1 Ω) (fun β : ↥((range (1 + 1) ×ˢ univ).filter fun β : ℕ × ((Fin 4) → ZMod (towerSize
              L N' 1)) ↦
          β.2 ∈ coverCentres L N' 1 M Ω β.1) ↦ (torusBox (β.1.2 - fun _ ↦ ((M * L ^ β.1.1 : ℕ) :
              ZMod
          (towerSize L N' 1))) (2 * (M * L ^ β.1.1)) : Set ((Fin 4) → ZMod (towerSize L N' 1)))) ω
              r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) (walkProd (fun β ↦
          cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) ↦
              coverCutoff L N' 1 M Ω β.1.1 β.1.2
          x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' 1)) ×
              (Fin N × Fin N) // x.1 ∈ Ω 0
          ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 0 : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L
              1
          (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N'
              1)))
          (2 * patchRadius L M M β.1.1 n)) (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1
              n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) →
              ZMod (towerSize L N'
          1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal
              (fun x : ((Fin 4) → ZMod
          (towerSize L N' 1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1),
              multiscaleOperator L 1 Ω (fun
          l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω (fun b z ↦ Φ
              (layer 1 Ω b) z)) a⁆ *
          chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N ×
              Fin N) // x.1 ∈ Ω 0 ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 0 : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L
              1
          (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N'
              1)))
          (2 * patchRadius L M M β.1.1 n)) (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1
              n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) →
              ZMod (towerSize L N'
          1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1)) ω) : ℝ) ≤ B₀ * Real.sqrt
              (Fintype.card (Fin N × Fin N)) *
          (C / M) ^ n := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, t₀, C, ε₀, ϱc, ν₂, hq1, hq2, hq3, hq4, HM⟩ :=
    hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq4 ν₂ ⌈2 *
    C⌉₊
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  have hCM : 2 * C ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM₁)
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq4
  refine ⟨B₀, t₀, C, N', M, inferInstance, ϱ, ε₀, Ω, U, hq1, hq2, hq3, hΩ, h0, hne, hout, hq4, hU,
    hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos hM5 hML hCM hϱM hA hϱ13 hMN hN' (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hmarg hν contourFamily isContourChoice_contourFamily Finset.univ.toList
    (Finset.nodup_toList _) (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) U ε₀ hq4.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner`
(MultiscaleAveragingFrameWalk) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. The frame of the
package at the data, the theorem's `Φ N k F U` at `N'`, `k = 1`, `contourFamily` and the field, is
bound once by `let Φ`. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (B₀ t₀ C : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ B₀ ∧ 0 < t₀ ∧ 0 ≤ C ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧
        (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
        let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 1)) ↦ contourFrameOfTower _ L N' 1
          contourFamily (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) b z ρ
        IsUnit (multiscaleOperator
          L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω
              (fun b z ↦ Φ (layer 1 Ω b) z)) a)
          ∧ HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (1 + 1) ×ˢ univ).filter fun β : ℕ ×
              ((Fin 4) →
          ZMod (towerSize L N' 1)) ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1)) ↦ walkProd (fun β ↦
          cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) ↦
              coverCutoff L N' 1 M Ω β.1.1 β.1.2
          x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' 1)) ×
              (Fin N × Fin N) // x.1 ∈ Ω 0
          ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 0 : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L
              1
          (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N'
              1)))
          (2 * patchRadius L M M β.1.1 n)) (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1
              n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) →
              ZMod (towerSize L N'
          1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal
              (fun x : ((Fin 4) → ZMod
          (towerSize L N' 1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1),
              multiscaleOperator L 1 Ω (fun
          l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω (fun b z ↦ Φ
              (layer 1 Ω b) z)) a⁆ *
          chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N ×
              Fin N) // x.1 ∈ Ω 0 ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 0 : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L
              1
          (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N'
              1)))
          (2 * patchRadius L M M β.1.1 n)) (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1
              n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) →
              ZMod (towerSize L N'
          1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse
              (multiscaleOperator L 1 Ω
          (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω (fun b z
              ↦ Φ (layer 1 Ω b) z)) a)) ∧ ∀ t
          : ℝ, 0 ≤ t → t ≤ t₀ → ∀ (n : ℕ) (ω : Fin (n + 1) → ↥((range (1 + 1) ×ˢ univ).filter fun β
              : ℕ
          × ((Fin 4) → ZMod (towerSize L N' 1)) ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1)),
              (weightedRowNorm (fun r y
          : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) ↦ (⟨(layerScale L 1 Ω y.1 ^ 2)⁻¹ *
              Real.exp (t * walkDist (
          layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod
              (towerSize L N' 1)))) (L
          : ℝ) 1 Ω) (fun β : ↥((range (1 + 1) ×ˢ univ).filter fun β : ℕ × ((Fin 4) → ZMod (towerSize
              L N' 1)) ↦
          β.2 ∈ coverCentres L N' 1 M Ω β.1) ↦ {z | z ∈ torusBox (β.1.2 - fun _ ↦ ((M * L ^ β.1.1 :
              ℕ) :
          ZMod (towerSize L N' 1))) (2 * (M * L ^ β.1.1)) ∧ layerCorner L 1 Ω z = z}) ω r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) (walkProd (fun β ↦
          cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) ↦
              coverCutoff L N' 1 M Ω β.1.1 β.1.2
          x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' 1)) ×
              (Fin N × Fin N) // x.1 ∈ Ω 0
          ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 0 : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L
              1
          (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N'
              1)))
          (2 * patchRadius L M M β.1.1 n)) (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1
              n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) →
              ZMod (towerSize L N'
          1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal
              (fun x : ((Fin 4) → ZMod
          (towerSize L N' 1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1),
              multiscaleOperator L 1 Ω (fun
          l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω (fun b z ↦ Φ
              (layer 1 Ω b) z)) a⁆ *
          chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N ×
              Fin N) // x.1 ∈ Ω 0 ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 0 : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L
              1
          (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N'
              1)))
          (2 * patchRadius L M M β.1.1 n)) (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1
              n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) →
              ZMod (towerSize L N'
          1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1)) ω) : ℝ) ≤ B₀ * Real.sqrt
              (Fintype.card (Fin N × Fin N)) *
          (C / M) ^ n := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, t₀, C, ε₀, ϱc, ν₂, hq1, hq2, hq3, hq4, HM⟩ :=
    hΦ.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq4 ν₂ ⌈2 *
    C⌉₊
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  have hCM : 2 * C ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM₁)
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq4
  refine ⟨B₀, t₀, C, N', M, inferInstance, ϱ, ε₀, Ω, U, hq1, hq2, hq3, hΩ, h0, hne, hout, hq4, hU,
    hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos hM5 hML hCM hϱM hA hϱ13 hMN hN' (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hmarg hν contourFamily isContourChoice_contourFamily Finset.univ.toList
    (Finset.nodup_toList _) (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) U ε₀ hq4.le le_rfl hU

open Finset Matrix Parametrix PEquiv SimpleGraph Abelian in
open scoped NNReal in
/-- `IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff`
(MultiscaleAveragingFrameWalk) at the leaf's tower and the adjoint representation on curved
depth-`1` data: far enough along the order of choice, for `L ≥ 2`, the depth-`1` data of
`exists_nonconstant_isDomainSequence_one` (`Ω₀` the torus, `Ω₁` nonempty and proper) and the
one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at the theorem's
smallness (every plaquette within `ε ℓ(p)⁻²` of `1`, the plaquette at the origin in the plane `(μ₀,
ν₀)` not `1`) meet every hypothesis of the theorem, and its conclusion holds there. The frame of the
package at the data, the theorem's `Φ N k F U` at `N'`, `k = 1`, `contourFamily` and the field, is
bound once by `let Φ`. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)))
    (hρ : ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
      (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (B₀ t₀ C : ℝ) (N' M : ℕ) (_ : NeZero N') (ϱ ε : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        0 ≤ B₀ ∧ 0 < t₀ ∧ 0 ≤ C ∧ IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧
        (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ 0 < ε ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
            (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
        let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 1)) ↦ contourFrameOfTower _ L N' 1
          contourFamily (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) N' 1 U j l)) b z ρ
        IsUnit (multiscaleOperator
          L 1 Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω
              (fun b z ↦ Φ (layer 1 Ω b) z)) a)
          ∧ HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (1 + 1) ×ˢ univ).filter fun β : ℕ ×
              ((Fin 4) →
          ZMod (towerSize L N' 1)) ↦ β.2 ∈ coverCentres L N' 1 M Ω β.1)) ↦ walkProd (fun β ↦
          cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) ↦
              coverCutoff L N' 1 M Ω β.1.1 β.1.2
          x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' 1)) ×
              (Fin N × Fin N) // x.1 ∈ Ω 0
          ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 0 : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L
              1
          (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N'
              1)))
          (2 * patchRadius L M M β.1.1 n)) (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1
              n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) →
              ZMod (towerSize L N'
          1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal
              (fun x : ((Fin 4) → ZMod
          (towerSize L N' 1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1),
              multiscaleOperator L 1 Ω (fun
          l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω (fun b z ↦ Φ
              (layer 1 Ω b) z)) a⁆ *
          chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N ×
              Fin N) // x.1 ∈ Ω 0 ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 0 : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L
              1
          (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N'
              1)))
          (2 * patchRadius L M M β.1.1 n)) (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 *
          patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1
              n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) →
              ZMod (towerSize L N'
          1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse
              (multiscaleOperator L 1 Ω
          (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω (fun b z
              ↦ Φ (layer 1 Ω b) z)) a)) ∧ ∀ t
          : ℝ, 0 ≤ t → t ≤ t₀ → (weightedRowNorm (fun r y : ((Fin 4) → ZMod (towerSize L N' 1)) ×
              (Fin N × Fin N) ↦
          (⟨(layerScale L 1 Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range fun μ :
              (Fin 4) ↦
          (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω r.1 y.1), mul_nonneg
              (inv_nonneg.2
          (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) (Ring.inverse (multiscaleOperator L 1 Ω (fun l
              ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω (fun b z ↦ Φ
              (layer 1 Ω b) z)) a)) : ℝ) ≤ 2 * ((3 *
          2 ^ Fintype.card (Fin 4) : ℕ) * (B₀ * Real.sqrt (Fintype.card (Fin N × Fin N)))) ∧ ∀ n :
              ℕ, (weightedRowNorm (fun
          r y : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) ↦ (⟨(layerScale L 1 Ω y.1 ^
              2)⁻¹ * Real.exp (t *
          layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod
              (towerSize L N' 1)))) (L
          : ℝ) 1 Ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) (∑
              ω :
          Fin (n + 1) → ↥((range (1 + 1) ×ˢ univ).filter fun β : ℕ × ((Fin 4) → ZMod (towerSize L N'
              1)) ↦ β.2
          ∈ coverCentres L N' 1 M Ω β.1), (walkProd (fun β ↦ cutoffDiagonal (fun x : ((Fin 4) → ZMod
              (towerSize
          L N' 1)) × (Fin N × Fin N) ↦ coverCutoff L N' 1 M Ω β.1.1 β.1.2 x.1) * chartInverse
              (ofInjOn (Subtype.val : {x
          : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ω 0 ∩ torusBox (β.1.2 -
              fun _ ↦ (patchRadius L M M
          β.1.1 0 : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1 0)} → _) univ
          Subtype.val_injective.injOn) ((multiscaleOperator L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
              _ ↦
          (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1 n))
              (fun l
          ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
              torusBox (β.1.2 - fun _ ↦ (patchRadius L M
          M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer
              1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod
              (towerSize L N' 1))) (2 * patchRadius L M M β.1.1 n)) b) z)) a).submatrix Subtype.val
              Subtype.val) *
          cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) ↦
              coverCutoff L N' 1 M Ω β.1.1 β.1.2
          x.1)) (fun β ↦ ⁅cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin
              N) ↦ coverCutoff L N' 1 M
          Ω β.1.1 β.1.2 x.1), multiscaleOperator L 1 Ω (fun l ↦ ρ
              (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 Ω
          (fun b z ↦ Φ (layer 1 Ω b) z)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) →
          ZMod (towerSize L N' 1)) × (Fin N × Fin N) // x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦
              (patchRadius L M M β.1.1
          0 : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1 0)} → _) univ
          Subtype.val_injective.injOn) ((multiscaleOperator L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
              _ ↦
          (patchRadius L M M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1 n))
              (fun l
          ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) (cellKernelMatrix L 1 (fun n ↦ Ω n ∩
              torusBox (β.1.2 - fun _ ↦ (patchRadius L M
          M β.1.1 n : ZMod (towerSize L N' 1))) (2 * patchRadius L M M β.1.1 n)) (fun b z ↦ Φ (layer
              1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M M β.1.1 n : ZMod
              (towerSize L N' 1))) (2 * patchRadius L M M β.1.1 n)) b) z)) a).submatrix Subtype.val
              Subtype.val) *
          cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' 1)) × (Fin N × Fin N) ↦
              coverCutoff L N' 1 M Ω β.1.1 β.1.2
          x.1)) ω).map (‖·‖)) : ℝ) ≤ (3 * 2 ^ Fintype.card (Fin 4) : ℕ) * (B₀ * Real.sqrt
              (Fintype.card (Fin N × Fin N))) *
          (C / M) ^ n := by
  classical
  subst hρ
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, t₀, C, ε₀, ϱc, ν₂, hq1, hq2, hq3, hq4, HM⟩ :=
    hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hq4 ν₂ ⌈2 *
    C⌉₊
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : NeZero (towerSize L N' 1) := ⟨by omega⟩
  have h3 : 3 ≤ L * N' := le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))
  have hCM : 2 * C ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM₁)
  obtain ⟨U, hU, hU1⟩ := exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one (n := Fin
    N) (M := towerSize L N' 1) (by omega) hμν (L := L) (k := 1) (by omega) Ω hq4
  refine ⟨B₀, t₀, C, N', M, inferInstance, ϱ, ε₀, Ω, U, hq1, hq2, hq3, hΩ, h0, hne, hout, hq4, hU,
    hU1, ?_⟩
  exact HM N' 1 M 1 M ϱ Ω hΩ h0 h3 one_pos hM5 hML hCM hϱM hA hϱ13 hMN hN' (one_dvd _) (by rwa
    [one_mul]) (one_dvd _) hmarg hν contourFamily isContourChoice_contourFamily Finset.univ.toList
    (Finset.nodup_toList _) (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) U ε₀ hq4.le le_rfl hU

end LatticeGauge
