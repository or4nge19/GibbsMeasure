/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberAveragingFrame
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRebase

/-!
# The abstract block-spin theorems on the leaf's torus: the template

The theorems stated for a uniformly averaging frame family (`IsUniformAveragingFrame`;
`MultiscaleAveragingFrame*.lean`, the abstract forms of T. Bałaban, CMP 99 (1985), 389, §3) take
the torus `(ℤ/L^k N)^ι` of depth `k` with `M ∣ N`, `2 M ≤ N`; the leaf
`exists_isBalabanRepresentation_ofAt` reads the tori `(ℤ/2L^p)⁴` (base `2`, where `2 M ≤ 2` fails).
The rebasing (`TowerRebase.lean`): the torus `(ℤ/2L^p)⁴` is the tower of depth `k` over
`N' = 2 L^{p-k}` (`towerSize_towerSize_sub`), fields and domains are read through `castSite` /
`castLink`, the leaf's tower `finestAverageTower L 𝓜` over the base `2` at the levels `p - k + j` is
the tower over `N'` at the cast field (`finestAverageTower_towerSize_castLink`), and the guards
`M ∣ N'`, `2 M ≤ N'` follow from the leaf's level guard at `M = L^{m'}`.

The `example` of this file applies ONE of the frame theorems, GWCover:632
(`IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff`), on the leaf's torus at
the package `eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended` (`ρ`, `Cρ` a
representation of `U(N)`, as in the package): its hypotheses on the leaf's own objects (a domain
sequence and an `SU(N)`-field of `(ℤ/2L^p)⁴`, the plaquette class at depth `k`), its conclusion at
the cast data with the kernel of the leaf's own tower. It is the template for the other 22 frame
theorems (BLOCK-SPIN r41, Stage R of ruling 655). Its guards `2 C ≤ M`, `ϱc ≤ M` read the theorem's
constants at `M = L^{m'}`.

The constants before `m'` (BLOCK-SPIN r42, ruling 663): the package and the theorems' constants are
witnesses of properties that read only `L`, `rBary`, `εBary` (and the data fixed before the order),
so they are chosen before `m'`:

* `eventually_exists_nonneg_isUniformAveragingFrame_extended`: the package for `L` large and odd and
  `rBary`, `εBary` small (`eventuallyChosenAt_rBary_εBary_iff`), its constants `γ, ε₁, ϱ, C₀`
  chosen from `L`, `rBary`, `εBary`;
* the second `example`: GWCover:632 on the leaf's torus with EVERY guard on the theorem's constants
  discharged (BLOCK-SPIN r43, `EventuallyChosenAt.of_eventually_le_pow_m₁'`): the constants are
  bounded by `L^{m'₁}` (`m'₁` the first exponent of the order after `L`, `rBary`, `εBary`) and its
  smallness lies above the class constant `εᵥ`, as stated; the cube side is `M = L^m` with
  `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
  `M = L^{m'}` of the domains), so `5 (d L + 2) ≤ 2 M`, `2 C ≤ M`, `ϱc ≤ M`, `M ∣ N'`, `2 M ≤ N'`
  are derived, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ν₀ L^k ≤ 2 L^p` from the level guard
  (`BalabanParameters.mul_pow_le_towerSize_of_volumeFloor_add_le`), `ε ≤ ε₀` from `ε ≤ εᵥ`; the
  remaining hypotheses read only the leaf's data and letters chosen after `L`, `rBary`, `εBary`;
* the third and fourth `example`: GWDist:574 and GWDistCorner:132 (the frame forms
  `IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist`,
  `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner`) in the same
  form. The other frame theorems: `MemberLeafTorusBound.lean`, `MemberLeafTorusSquare.lean`.

The cube side `M = L^m`, `m'₁ ≤ m ≤ m'`, and not `M = L^{m'}` alone: every frame theorem over a
domain sequence asks `13 d M L < ϱ`, and the separation the leaf reads is `ϱ = R₁ = L^{r'₁}`
(`analyticityDomainsOfAt`, the maximal domain sequences of (iv)), whose exponent `r'₁` is chosen
BEFORE `m'` and after `m'₁` (`EventuallyChosenAt`): at `M = L^{m'}` that hypothesis fails far along
the order, at `M₁ = L^{m'₁}` it holds once `r'₁ ≥ m'₁ + 7`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open Finset Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The walk expansion at the cubes of the print on the leaf's torus** (the template of Stage R:
the frame form `IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff` of
GWCover:632 at the package `eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended`,
applied on the torus `(ℤ/2L^p)⁴` of the leaf): far enough along the order of choice, for `L ≥ 2`,
with the constants of the theorem, for every level `k ≥ 1` read by the representation of the leaf
(`volumeFloor L y + k ≤ p`), the cube side `M = L^{m'}`, every domain sequence `Ω` of the leaf's
torus (`IsDomainSequence L 2 p M ϱ Ω`, `Ω₀` the torus), the theorem's remaining guards on `M`, `M₀`,
`A`, `ϱ` (at the leaf's torus), every contour choice, axial order and `SU(N)`-field `U` of the
leaf's torus whose plaquettes are within `ε ℓ(p)⁻²` of `1` (`ε ≤ ε₀`, the layers of `Ω` at depth
`k`): on the torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`castSite`, `castLink`;
`Ω'` the cast domains, `Uρ` the represented cast field), with the kernel `Φ` of the leaf's OWN tower
`finestAverageTower L 𝓜` over the base `2` at the levels `p - k + j`, the conclusion of the theorem
holds: `Δ'_a` invertible, `G'` the absolutely convergent walk sum (3.90), the weighted row bound and
the bound on the walks of each length (3.94). The guards `M ∣ N'`, `2 M ≤ N'`, `5 ≤ M`, `3 ≤ L N'`
are derived (R3; `5 ≤ M` from `5 (4 L + 2) ≤ 2 M`), the domain sequence and the plaquette class are
read through the cast (R1), the frame of the tower over `N'` at the cast field is the leaf's tower
at the shifted levels (R2, `finestAverageTower_towerSize_castLink`). The guards `2 C ≤ M`, `ϱc ≤ M`
read the theorem's constants, chosen inside the order: that the order's `M = L^{m'}` meets them is
NOT stated here; the example after `eventually_exists_nonneg_isUniformAveragingFrame_extended`
states it, the constants chosen before `m'`. -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ B₀ t₀ C ε₀ ϱc : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧ 0 < t₀ ∧ 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ (p k M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ 𝔭.m' → 𝔭.volumeFloor L y + k ≤ p →
      IsDomainSequence L 2 p M ϱ Ω → Ω 0 = Finset.univ → 0 < k →
      5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * M → 2 * C ≤ M → ϱc ≤ M → ϱc ≤ 2 * A →
      13 * Fintype.card (Fin 4) * M * L < ϱ → M₀ ∣ N' → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) → ν₀ * L ^ k ≤ towerSize L 2 p →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦ contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      IsUnit (multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z))
      a) ∧ HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ ×
      ((Fin 4) → ZMod (towerSize L N' k)) ↦ β.2 ∈ coverCentres L N' k M Ω' β.1)) ↦ walkProd (fun β ↦
      cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω'
      β.1.1 β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N'
      k)) × κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize
      L N' k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
      ((multiscaleOperator L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n
      : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦
      Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z))
      a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L
      N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal (fun x : ((Fin
      4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1),
      multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a⁆ *
      chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ Ω'
      0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N' k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N'
      k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦ Ω' n ∩ torusBox (β.1.2
      - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1
      n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n
      : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix Subtype.val
      Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L
      N' k M Ω' β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse (multiscaleOperator L k Ω' Uρ (cellKernelMatrix
      L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a)) ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → (weightedRowNorm (fun r
      y : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ (⟨(layerScale L k Ω' y.1 ^ 2)⁻¹ * Real.exp (t *
      layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L
      N' k)))) (L : ℝ) k Ω' r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ :
      ℝ≥0)) (Ring.inverse (multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer
      k Ω' b) z)) a)) : ℝ) ≤ 2 * ((3 * 2 ^ Fintype.card (Fin 4) : ℕ) * (B₀ * Real.sqrt (Fintype.card
      κ))) ∧ ∀ n : ℕ, (weightedRowNorm (fun r y : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦
      (⟨(layerScale L k Ω' y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin
      4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' r.1 y.1), mul_nonneg
      (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) (∑ ω : Fin (n + 1) → ↥((range (k +
      1) ×ˢ univ).filter fun β : ℕ × ((Fin 4) → ZMod (towerSize L N' k)) ↦ β.2 ∈ coverCentres L N' k
      M Ω' β.1), (walkProd (fun β ↦ cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ
      ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin
      4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A
      β.1.1 0 : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 0)} → _) univ
      Subtype.val_injective.injOn) ((multiscaleOperator L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _
      ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) Uρ
      (cellKernelMatrix L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n :
      ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n
      ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 *
      patchRadius L M A β.1.1 n)) b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun
      x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) (fun β
      ↦ ⁅cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω'
      β.1.1 β.1.2 x.1), multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k
      Ω' b) z)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) ×
      κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N'
      k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
      ((multiscaleOperator L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n
      : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦
      Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z))
      a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L
      N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) ω).map (‖·‖)) : ℝ) ≤ (3 * 2 ^
      Fintype.card (Fin 4) : ℕ) * (B₀ * Real.sqrt (Fintype.card κ)) * (C / M) ^ n := by
  classical
  refine (eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha).mono
    fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, t₀, C, ε₀, ϱc, ν₀, hB, ht₀, hC, hε₀, HM⟩ :=
    hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨B₀, t₀, C, ε₀, ϱc, ν₀, hB, ht₀, hC, hε₀, fun p k M M₀ A N' _ y ϱ Ω hN' hMm hguard hΩ h0
    hk0 hM hCM hϱM hA hϱ13 hM₀N hM₀L hM₀A hpatch hν F hF o ho ho' U ε hε hεε hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  obtain ⟨hdvd, hle⟩ := 𝔭.pow_m'_dvd_towerSize_sub_of_volumeFloor_add_le (by omega) hguard
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) := le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have h5 : 5 ≤ L ^ 𝔭.m' := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ 𝔭.m') M₀ A ϱ Ω' (hΩ.image_castSite hkp hT) hΩ0 h3
    hk0 h5 hM hCM hϱM hA hϱ13 hdvd hle hM₀N hM₀L hM₀A (fun j hj ↦ (hpatch j hj).trans_eq hT)
    (hν.trans_eq hT) F hF o ho ho'
    (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) ε hε hεε
    (norm_plaquetteHolonomy_castLink_sub_one_le (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
      hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open scoped Topology in
/-- **The frames of the tower of the extended block average are uniformly averaging, with the
constants chosen from `L`, `rBary`, `εBary` (before `m'`)**: the package
`eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended` reads only `L`, `rBary`,
`εBary`, so (`eventuallyChosenAt_rBary_εBary_iff`) for `L` large and odd and `rBary`, `εBary`
small, for `L ≥ 2` there are `γ, ε₁ > 0`, `ϱ` and `C₀ ≥ 0` at which the frames
`contourFrameOfTower` of the tower `finestAverageTower L 𝓜` are uniformly averaging. -/
theorem eventually_exists_nonneg_isUniformAveragingFrame_extended (N : ℕ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L in Filter.atTop, Odd L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ),
      ∀ [NeZero L], 2 ≤ L → ∃ γ ε₁ ϱ C₀ : ℝ, 0 < γ ∧ 0 < ε₁ ∧ 0 ≤ C₀ ∧
        IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) ρ a γ ε₁ ϱ
          C₀
          (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
            (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
              (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                (n := Fin N) rB εB (thresholdOfTolerance (Fin 4) (Fin N) L εB) L) N' K U j l))
              j x ρ) :=
  eventuallyChosenAt_rBary_εBary_iff.1
    (eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)


open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff` on the leaf's torus,
every guard on the constants discharged** (MultiscaleAveragingFrameWalk:907, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of choice
with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as stated by
`L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `2 C ≤ M`,
`ϱc ≤ M`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ν₀ L^k ≤ 2 L^p` from `volumeFloor L y + k ≤ p`, `ε ≤ ε₀`
from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's data and letters of the order chosen
after `L`, `rBary`, `εBary`. The constants are functions of `(L, rBary, εBary)`, chosen before every
later letter of the order (RV342 F1: `choose!` at the package,
`forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (B₀ t₀ C ε₀ ϱc : ℕ → ℝ → ℝ → ℝ) (ν₀ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (B₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (C L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₀
        L 𝔭.rBary 𝔭.εBary) ∧ 2 * (C L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) :
      ℝ) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ (ν₀ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ
        ≤ (ε₀ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      L ^ 𝔭.m₁' ≤ 2 * A →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (o : List (Fin 4)), o.Nodup →
      (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      IsUnit (multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z))
        a) ∧ HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ ×
        ((Fin 4) → ZMod (towerSize L N' k)) ↦ β.2 ∈ coverCentres L N' k M Ω' β.1)) ↦ walkProd (fun β
        ↦ cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω'
        β.1.1 β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N'
        k)) × κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod
        (towerSize L N' k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
        ((multiscaleOperator L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
        n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun
        n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k)))
        (2 * patchRadius L M A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun
        _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n))
        b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod
        (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal
        (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1),
        multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a⁆ *
        chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈
        Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N' k))) (2 *
        patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
        (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N'
        k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦ Ω' n ∩ torusBox
        (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M
        A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M
        A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix
        Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦
        coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse (multiscaleOperator L k Ω' Uρ
        (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a)) ∧ ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L
        𝔭.rBary 𝔭.εBary) →
        (weightedRowNorm (fun r y : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ (⟨(layerScale L k Ω'
        y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1
        : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' r.1 y.1), mul_nonneg (inv_nonneg.2
        (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) (Ring.inverse (multiscaleOperator L k Ω' Uρ
        (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a)) : ℝ) ≤ 2 * ((3 * 2 ^
        Fintype.card (Fin 4) : ℕ) * ((B₀ L 𝔭.rBary 𝔭.εBary) * Real.sqrt (Fintype.card κ))) ∧ ∀ n :
        ℕ, (weightedRowNorm
        (fun r y : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ (⟨(layerScale L k Ω' y.1 ^ 2)⁻¹ *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) →
        ZMod (towerSize L N' k)))) (L : ℝ) k Ω' r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _))
        (Real.exp_pos _).le⟩ : ℝ≥0)) (∑ ω : Fin (n + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ
        × ((Fin 4) → ZMod (towerSize L N' k)) ↦ β.2 ∈ coverCentres L N' k M Ω' β.1), (walkProd (fun
        β ↦ cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M
        Ω' β.1.1 β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L
        N' k)) × κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod
        (towerSize L N' k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
        ((multiscaleOperator L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
        n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun
        n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k)))
        (2 * patchRadius L M A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun
        _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n))
        b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod
        (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal
        (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1),
        multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a⁆ *
        chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈
        Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N' k))) (2 *
        patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
        (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N'
        k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦ Ω' n ∩ torusBox
        (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M
        A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M
        A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix
        Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦
        coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) ω).map (‖·‖)) : ℝ) ≤ (3 * 2 ^ Fintype.card (Fin 4)
        : ℕ) * ((B₀ L 𝔭.rBary 𝔭.εBary) * Real.sqrt (Fintype.card κ)) * ((C L 𝔭.rBary 𝔭.εBary) / M) ^
        n := by
  classical
  choose! B₀ t₀ C ε₀ ϱc ν₀ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_isUnit_and_hasSum_walkProd_coverCutoff h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨B₀, t₀, C, ε₀, ϱc, ν₀, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max (2 * (C L rB εB)) (max (ϱc L rB
    εB) (((ν₀ L rB εB) : ℝ)))), (ε₀ L rB εB),
    hc3,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hC1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hc3, hC1, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A N'
    _ y ϱ Ω hN' hMm hm₁m hmm' hguard hΩ h0 hk0 hAm hϱ13 hM₀N hM₀L hM₀A hpatch F hF o ho ho' U ε hε
    hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 h5 hM (hC1.trans hupR)
    (hϱc1.trans hupR) (hϱc1.trans (by exact_mod_cast hAm)) hϱ13 hdvd hle hM₀N hM₀L hM₀A (fun j hj ↦
    (hpatch j hj).trans_eq hT) ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁'
    hguard).trans_eq hT) F hF o ho ho' (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k)
    (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist` on the leaf's
torus, every guard on the constants discharged** (MultiscaleAveragingFrameWalk:1216, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of choice
with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as stated by
`L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `2 C ≤ M`,
`ϱc ≤ M`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ν₀ L^k ≤ 2 L^p` from `volumeFloor L y + k ≤ p`, `ε ≤ ε₀`
from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's data and letters of the order chosen
after `L`, `rBary`, `εBary`. The constants are functions of `(L, rBary, εBary)`, chosen before every
later letter of the order (RV342 F1: `choose!` at the package,
`forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (B₀ t₀ C ε₀ ϱc : ℕ → ℝ → ℝ → ℝ) (ν₀ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (B₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (C L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₀
        L 𝔭.rBary 𝔭.εBary) ∧ 2 * (C L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) :
      ℝ) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ (ν₀ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ
        ≤ (ε₀ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      L ^ 𝔭.m₁' ≤ 2 * A →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (o : List (Fin 4)), o.Nodup →
      (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      IsUnit (multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z))
        a) ∧ HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ ×
        ((Fin 4) → ZMod (towerSize L N' k)) ↦ β.2 ∈ coverCentres L N' k M Ω' β.1)) ↦ walkProd (fun β
        ↦ cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω'
        β.1.1 β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N'
        k)) × κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod
        (towerSize L N' k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
        ((multiscaleOperator L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
        n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun
        n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k)))
        (2 * patchRadius L M A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun
        _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n))
        b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod
        (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal
        (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1),
        multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a⁆ *
        chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈
        Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N' k))) (2 *
        patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
        (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N'
        k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦ Ω' n ∩ torusBox
        (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M
        A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M
        A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix
        Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦
        coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse (multiscaleOperator L k Ω' Uρ
        (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a)) ∧ ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L
        𝔭.rBary 𝔭.εBary) → ∀
        (n : ℕ) (ω : Fin (n + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × ((Fin 4) → ZMod
        (towerSize L N' k)) ↦ β.2 ∈ coverCentres L N' k M Ω' β.1)), (weightedRowNorm (fun r y :
        ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ (⟨(layerScale L k Ω' y.1 ^ 2)⁻¹ * Real.exp (t *
        walkDist ( layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod
        (towerSize L N' k)))) (L : ℝ) k Ω') (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ ×
        ((Fin 4) → ZMod (towerSize L N' k)) ↦ β.2 ∈ coverCentres L N' k M Ω' β.1) ↦ (torusBox (β.1.2
        - fun _ ↦ ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N' k))) (2 * (M * L ^ β.1.1)) : Set ((Fin
        4) → ZMod (towerSize L N' k)))) ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _))
        (Real.exp_pos _).le⟩ : ℝ≥0)) (walkProd (fun β ↦ cutoffDiagonal (fun x : ((Fin 4) → ZMod
        (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1) * chartInverse (ofInjOn
        (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2
        - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N' k))) (2 * patchRadius L M A
        β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k (fun n ↦ Ω' n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 *
        patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _
        ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n))
        (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n :
        ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix Subtype.val
        Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff
        L N' k M Ω' β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L
        N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1), multiscaleOperator L k Ω' Uρ
        (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a⁆ * chartInverse (ofInjOn
        (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2
        - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N' k))) (2 * patchRadius L M A
        β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k (fun n ↦ Ω' n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 *
        patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _
        ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n))
        (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n :
        ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix Subtype.val
        Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff
        L N' k M Ω' β.1.1 β.1.2 x.1)) ω) : ℝ) ≤ (B₀ L 𝔭.rBary 𝔭.εBary) * Real.sqrt (Fintype.card κ)
        * ((C L 𝔭.rBary 𝔭.εBary) / M) ^ n := by
  classical
  choose! B₀ t₀ C ε₀ ϱc ν₀ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist h.1 h.2.1 h.2.2.1 hCρ hρ hL
        ha
  refine ⟨B₀, t₀, C, ε₀, ϱc, ν₀, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max (2 * (C L rB εB)) (max (ϱc L rB
    εB) (((ν₀ L rB εB) : ℝ)))), (ε₀ L rB εB),
    hc3,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hC1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hc3, hC1, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A N'
    _ y ϱ Ω hN' hMm hm₁m hmm' hguard hΩ h0 hk0 hAm hϱ13 hM₀N hM₀L hM₀A hpatch F hF o ho ho' U ε hε
    hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 h5 hM (hC1.trans hupR)
    (hϱc1.trans hupR) (hϱc1.trans (by exact_mod_cast hAm)) hϱ13 hdvd hle hM₀N hM₀L hM₀A (fun j hj ↦
    (hpatch j hj).trans_eq hT) ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁'
    hguard).trans_eq hT) F hF o ho ho' (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k)
    (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameWalk:1528, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `2 C ≤ M`,
`ϱc ≤ M`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ν₀ L^k ≤ 2 L^p` from `volumeFloor L y + k ≤ p`, `ε ≤ ε₀`
from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's data and letters of the order chosen
after `L`, `rBary`, `εBary`. The constants are functions of `(L, rBary, εBary)`, chosen before every
later letter of the order (RV342 F1: `choose!` at the package,
`forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (B₀ t₀ C ε₀ ϱc : ℕ → ℝ → ℝ → ℝ) (ν₀ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (B₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (C L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₀
        L 𝔭.rBary 𝔭.εBary) ∧ 2 * (C L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) :
      ℝ) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ (ν₀ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ
        ≤ (ε₀ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      L ^ 𝔭.m₁' ≤ 2 * A →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (o : List (Fin 4)), o.Nodup →
      (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      IsUnit (multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z))
        a) ∧ HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ ×
        ((Fin 4) → ZMod (towerSize L N' k)) ↦ β.2 ∈ coverCentres L N' k M Ω' β.1)) ↦ walkProd (fun β
        ↦ cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω'
        β.1.1 β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N'
        k)) × κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod
        (towerSize L N' k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
        ((multiscaleOperator L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
        n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun
        n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k)))
        (2 * patchRadius L M A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun
        _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n))
        b) z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod
        (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal
        (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1),
        multiscaleOperator L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a⁆ *
        chartInverse (ofInjOn (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈
        Ω' 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N' k))) (2 *
        patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
        (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N'
        k))) (2 * patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦ Ω' n ∩ torusBox
        (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M
        A β.1.1 n)) (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M
        A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix
        Subtype.val Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦
        coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse (multiscaleOperator L k Ω' Uρ
        (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a)) ∧ ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L
        𝔭.rBary 𝔭.εBary) → ∀
        (n : ℕ) (ω : Fin (n + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × ((Fin 4) → ZMod
        (towerSize L N' k)) ↦ β.2 ∈ coverCentres L N' k M Ω' β.1)), (weightedRowNorm (fun r y :
        ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ (⟨(layerScale L k Ω' y.1 ^ 2)⁻¹ * Real.exp (t *
        walkDist ( layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod
        (towerSize L N' k)))) (L : ℝ) k Ω') (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ ×
        ((Fin 4) → ZMod (towerSize L N' k)) ↦ β.2 ∈ coverCentres L N' k M Ω' β.1) ↦ {z | z ∈
        torusBox (β.1.2 - fun _ ↦ ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N' k))) (2 * (M * L ^
        β.1.1)) ∧ layerCorner L k Ω' z = z}) ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _))
        (Real.exp_pos _).le⟩ : ℝ≥0)) (walkProd (fun β ↦ cutoffDiagonal (fun x : ((Fin 4) → ZMod
        (towerSize L N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1) * chartInverse (ofInjOn
        (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2
        - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N' k))) (2 * patchRadius L M A
        β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k (fun n ↦ Ω' n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 *
        patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _
        ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n))
        (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n :
        ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix Subtype.val
        Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff
        L N' k M Ω' β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L
        N' k)) × κ ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2 x.1), multiscaleOperator L k Ω' Uρ
        (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a⁆ * chartInverse (ofInjOn
        (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ Ω' 0 ∩ torusBox (β.1.2
        - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N' k))) (2 * patchRadius L M A
        β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k (fun n ↦ Ω' n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 *
        patchRadius L M A β.1.1 n)) Uρ (cellKernelMatrix L k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _
        ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n))
        (fun b z ↦ Φ (layer k (fun n ↦ Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n :
        ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix Subtype.val
        Subtype.val) * cutoffDiagonal (fun x : ((Fin 4) → ZMod (towerSize L N' k)) × κ ↦ coverCutoff
        L N' k M Ω' β.1.1 β.1.2 x.1)) ω) : ℝ) ≤ (B₀ L 𝔭.rBary 𝔭.εBary) * Real.sqrt (Fintype.card κ)
        * ((C L 𝔭.rBary 𝔭.εBary) / M) ^ n := by
  classical
  choose! B₀ t₀ C ε₀ ϱc ν₀ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  refine ⟨B₀, t₀, C, ε₀, ϱc, ν₀, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max (2 * (C L rB εB)) (max (ϱc L rB
    εB) (((ν₀ L rB εB) : ℝ)))), (ε₀ L rB εB),
    hc3,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hC1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hc3, hC1, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A N'
    _ y ϱ Ω hN' hMm hm₁m hmm' hguard hΩ h0 hk0 hAm hϱ13 hM₀N hM₀L hM₀A hpatch F hF o ho ho' U ε hε
    hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 h5 hM (hC1.trans hupR)
    (hϱc1.trans hupR) (hϱc1.trans (by exact_mod_cast hAm)) hϱ13 hdvd hle hM₀N hM₀L hM₀A (fun j hj ↦
    (hpatch j hj).trans_eq hT) ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁'
    hguard).trans_eq hT) F hF o ho ho' (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k)
    (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

end LatticeGauge

/-- info:
'LatticeGauge.eventually_exists_nonneg_isUniformAveragingFrame_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventually_exists_nonneg_isUniformAveragingFrame_extended
