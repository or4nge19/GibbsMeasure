/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityGauge
public import GibbsMeasure.Model.ChamberDirac.WeakenedConnectionLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSubvolume

/-!
# Connection locality of the rows of the localized fluctuation activity

NLM1 prop:rgnl-finite-locality (QED3.tex:11581–11593 at 31a47c5): the coefficients of `F(Y)`
"depend on `A, 𝒞` only on bonds meeting `Y`"; the gauge identity eq:rgnl-gauge-symmetry uses it in
the form "`B¹` may be replaced by `B - dΛ` in every row used in that summand" (12323–12327). This
file proves the clause for the rows of `sub_{Y,B}` and of the weakened families.

* `LatticeGauge.Abelian.complexExtend_nestedContourSumₗ_congr_of_block`,
  `nestedPhase_congr_of_block`: the nested phase `e^{iqτ_k A}(c)` reads `A` only on the links
  based in the block of side `L^k` of `c` (`norm_complexExtend_nestedContourSumₗ_le_of_block` at
  `ε = 0`).
* `AffineSignedPerm.bondDifferenceC_row_congr`, `reconstructionInC_row_congr`,
  `reconstructionOutC_row_congr`, `barRow_row_congr`: the row of a block label reads the link field
  on the bonds of the sites of the block and the phases on the block.
* `Extraction.localSubstitutionMap_congr`: the local substitution reads only the rows of its unit
  labels.
* `Extraction.reconstructionSubstitutionMap_congr`: `sub_{Y,B}` reads `B` only on the links with an
  end in `Y`.

* `LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le`: the sites within `R ≤ s/2` of the
  support of `h_k` lie over `□_k^{~1}` (geometric check of the row argument, 11636–11644).
* `AffineSignedPerm.penalizedOperatorC_row_congr_of_cubeSites`,
  `AffineSignedPerm.coarsePenaltyInverse_row_congr`: the rows of `F` over `Y` and of `𝓑` read the
  data over `Y` and of the `L`-block.
* `AffineSignedPerm.weakenedMeanField_apply_congr_of_cubeSites`,
  `barWeakenedMeanField_apply_congr_of_cubeSites`, `weakenedCovariance_apply_congr_of_cubeSites`,
  `weakenedDiracPrimitive_congr_of_cubeSites`: the rows of `H_k`, `H̄_k` attached to `Y`, the rows
  of `Γ_k` at the unit blocks of `L`-blocks meeting `Y`, and `M_k(Z)`, read the link field only on
  the links with an end over `Y` (`Z`), the phases `ψ` over `Y` and the coarse phases of the coarse
  blocks meeting `Y`, when the coarse blocks lie in the cubes (at the source `M = L^m`,
  QED3.tex:6072).

* `AffineSignedPerm.weakenedMeanField_mul_weakenedCovariance_apply_congr_of_cubeSites`: the same for
  the rows of `H_k Γ_k` (the ordinary-leg columns of `W_k^#`).

The source data `τ_k`, `ψ = e^{iqτ_k A}`, `ψ_L = e^{iqτA(z', z)}`:

* `LatticeGauge.Abelian.complexExtend_contourSumₗ_congr_of_block`,
  `AffineSignedPerm.coarseTransportMap_congr_of_block`: the straight contour from the coarse centre
  to the centre of a unit block stays in the coarse block, so `τA(z', z)` reads the links based
  there.
* `AffineSignedPerm.expPhaseC_nestedPhaseMap_congr_of_cubeIndex`,
  `expPhaseC_coarseTransportMap_congr_of_cubeIndex`: the premises `hψ`, `hψL` at the source phases.
* `AffineSignedPerm.weakenedMeanField_apply_congr_of_bonds`,
  `weakenedMeanField_mul_weakenedCovariance_apply_congr_of_bonds`,
  `barWeakenedMeanField_apply_congr_of_bonds`, `weakenedDiracPrimitive_congr_of_bonds`: the row
  lemmas at the source data, with every premise proved (sup range
  `torusSupDist_le_of_penalizedOperatorC_torusBlocks`, coarse blocks in the cubes
  `cubeIndex_eq_of_block_eq`); the connections agree on the bonds with an end over `Y`.

The Hölder rows (QED3.tex:11657–11661):

* `Extraction.pairTransport_congr_of_isAdmissible`: the transport of an admissible pair reads only
  the bonds meeting the polymer (`LatticeGauge.mem_pathLinks_of_length_le_one` for the type-`3`
  bonds).
* `Extraction.evalMatrix_holderQuotient_apply_congr_of_isActivityLeg`: the column of an evaluation
  matrix at an admissible leg (`AffineSignedPerm.evalMatrix_apply_inr_congr`).
* `AbelianGauge.weakenedFluctuationField_apply_congr_of_bonds`,
  `barWeakenedFluctuationField_apply_congr_of_bonds`, `weakenedSharpShift_apply_congr_of_bonds`,
  `barWeakenedSharpShift_apply_congr_of_bonds`: the columns of `W_k^#`, `W̄_k^#` and the rows of
  `J_k^#`, `J̄_k^#` at the admissible legs, at the source data.

The shift `ψ^# ↦ ψ^# + W_k^#`:

* `ExteriorAlgebra.map_congr_of_mem_supportAlg`, `pairMap_congr_of_mem_supportSpan`,
  `fluctuationShift_map_inr_congr_of_mem_supportAlg`: substitutions on the subalgebra of a set of
  generators read only the columns at that set.
* `AbelianGauge.fluctuationShift_weakenedFluctuationField_congr_of_bonds`: on the subalgebra of the
  unit labels and the legs admissible for `Y` the `W_k^#` shift reads the connection only on the
  bonds meeting `Y`, at the source data.

The first families (QED3.tex:12321–12351):

* `AbelianGauge.map_gaugeSubst_map_pairMap_shiftRows_weakenedSharpShift_sub_gradient`,
  `map_gaugeSubst_gaussianForm_weakenedDiracCell_sub_gradient`: the real gauge intertwines the
  `J_k^#` shifts and carries the `M_k` form at `B - ∇Λ` to that at `B`.
* `AbelianGauge.map_pairMap_shiftRows_weakenedSharpShift_congr_of_bonds`: on the subalgebra of the
  unit labels and the legs admissible for `Y` the `J_k^#` shift reads the connections only on the
  bonds meeting `Y`.
* `AbelianGauge.map_gaugeSubst_weakenedFirstFamily_of_bonds`: the first families at `X ⊆ Y` at a
  gauge on the bonds meeting `Y`; `𝓔` enters only through its own gauge clause at the actual
  pairs of its domain.

The local `F` identity (QED3.tex:12321–12354):

* `AbelianGauge.map_finiteActivity_of_vertex`: an additive map (linear or antilinear)
  intertwining the terms of `F(Y)` at the polymers and vertices reaching `Y` carries `F(Y)` to
  `F'(Y)` (local `map_finiteActivity`).
* `AbelianGauge.map_prodMap_gaugeSubst_chamberFiniteActivity_of_bonds`:
  `(G^u × G)_{λ+λ'} F(Y; A¹, 𝒞¹) = F(Y; A, 𝒞)` at the source data when `A¹ = A - ∇λ`,
  `𝒞¹ = 𝒞 - ∇λ'` on the bonds meeting `Y` and on `near X` for `X ⊆ Y`, with `𝓔` only through
  its gauge clause at the actual pairs of its domain.

`E_k^#` with `near(sup t)` (QED3.tex:12266–12270):

* `Extraction.mem_nearLinks_of_meets`, `nearLinks_subset_of_subset`: the bonds meeting `Y` are
  near `Y`, and the bonds near `X` increase with `X`.
* `AbelianGauge.isGaugeCovariant_chamberFluctuationLogarithm_nearLinks`: the gauge identity of
  `E_k^#` at the source data when the pairs agree up to the gradients on the bonds at distance at
  most one from `Y` (periodic sup distance, mesh `L^{-k}`: `nearLinks (L^k) (cubeIndex sc K)`).
* `AbelianGauge.isGaugeCovariant_chamberFluctuationLogarithm_nearLinks_of_mem_splitGaugeDomain`:
  the same on the domain `R̃_k^- × 𝔛_k` (domain premises by `contourDomain_mem`).
* `AbelianGauge.isGaugeCovariant_chamberFluctuationLogarithm_nearLinks_of_mem_chamberActivitySpace`:
  the same at the source activities `R 𝓔'`, `𝓔 ∈ K_k^{x,ℂ}`, `y = 0`: the gauge and leg clauses
  of `𝓔` are its activity-space membership.
* `AbelianGauge.chamberLocality_conditions`: the constant premises `hn`, `hR`, `hk`, `hdvd`,
  `hodd` hold at the source (`L ≥ 3` odd, `M = L^{i+2}`, `sc = L^k M`, `K = L K'`, `ℓ₁ = L^k`).

This is part of the connection clause of prop:rgnl-finite-locality. Owed (Divergences
NLM1-8.1-M′, DEF-CHAMBER-HK-PHASE): the gauge clause in `…_le_connected` and the norm chain at the
source data.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell LatticeGauge LatticeGauge.Abelian

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [AddCommGroup X]

/-- **The nested contour sum reads the links of its block** (home: `ContourLocality`, after
`norm_complexExtend_nestedContourSumₗ_le_of_block`): two complex link fields agreeing on the links
based in the block of side `L^k` of `x` have the same nested contour sum (the bound at `ε = 0` for
their difference). -/
theorem complexExtend_nestedContourSumₗ_congr_of_block (p : (ι → ℤ) →+ X) {L : ℕ} (hL : Odd L)
    (k : ℕ) (x : ι → ℤ) {A A' : LatticeLink X ι → ℂ}
    (h : ∀ (z : ι → ℤ) (μ : ι), blockIndex (L ^ k) z = blockIndex (L ^ k) x →
      A ⟨p z, μ⟩ = A' ⟨p z, μ⟩) :
    (nestedContourSumₗ p L k x).complexExtend A =
      (nestedContourSumₗ p L k x).complexExtend A' := by
  have h0 := norm_complexExtend_nestedContourSumₗ_le_of_block p hL k x (A := A - A') le_rfl
    fun z μ hz ↦ by rw [Pi.sub_apply, h z μ hz, sub_self, norm_zero]
  rw [mul_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at h0
  exact h0

/-- **A contour average inside one block reads the links of that block** (home:
`ContourLocality`, after `blockIndex_eq_of_min_le_of_le_max`): if both ends `x`, `x + m` lie in
one block of side `a`, the contour average from `x` with offset `m` reads the complex link field
only on the links based in that block (the links of its contours stay in the box of its ends,
`exists_eq_of_mem_pathLinks_of_mem_contourFamily`). -/
theorem complexExtend_contourSumₗ_congr_of_block (p : (ι → ℤ) →+ X) {a : ℕ} (x m : ι → ℤ)
    (hx : blockIndex a (x + m) = blockIndex a x) {A A' : LatticeLink X ι → ℂ}
    (h : ∀ (z : ι → ℤ) (μ : ι), blockIndex a z = blockIndex a x → A ⟨p z, μ⟩ = A' ⟨p z, μ⟩) :
    (contourSumₗ (fun ν ↦ p (Pi.single ν 1)) (p x) m).complexExtend A =
      (contourSumₗ (fun ν ↦ p (Pi.single ν 1)) (p x) m).complexExtend A' := by
  have key : ∀ w ∈ contourFamily m, ∀ l ∈ pathLinks (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) x w,
      A ⟨p l.site, l.dir⟩ = A' ⟨p l.site, l.dir⟩ := fun w hw l hl ↦ by
    obtain ⟨q, hq, -, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hw hl
    rw [sum_zsmul_single_one] at hsite
    refine h l.site l.dir (blockIndex_eq_of_min_le_of_le_max (b := x + m) hx.symm fun ν ↦ ?_)
    have hν := hq ν
    rw [hsite]
    simp only [Pi.add_apply, Int.cast_id] at hν ⊢
    constructor <;> omega
  rw [LinearMap.complexExtend_apply, LinearMap.complexExtend_apply, contourSumₗ_comp,
    contourSumₗ_comp, contourSumₗ_comp, contourSumₗ_comp,
    contourSumₗ_congr (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) x m
      (A := fun l ↦ (A ⟨p l.site, l.dir⟩).re) (A' := fun l ↦ (A' ⟨p l.site, l.dir⟩).re)
      fun w hw l hl ↦ by simp only [key w hw l hl],
    contourSumₗ_congr (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) x m
      (A := fun l ↦ (A ⟨p l.site, l.dir⟩).im) (A' := fun l ↦ (A' ⟨p l.site, l.dir⟩).im)
      fun w hw l hl ↦ by simp only [key w hw l hl]]

end LatticeGauge.Abelian

namespace ExteriorAlgebra

/-- **Two substitutions agreeing on the span of `A` agree on the subalgebra of `A`** (home:
`GeneratorSupport`, after `map_eq_self_of_mem_supportAlg`, its general form). -/
theorem map_congr_of_mem_supportAlg {R κ N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {A : Set κ} {f g : (κ ×ₗ Fin 2 → R) →ₗ[R] N} (hfg : ∀ v ∈ supportSpan R A, f v = g v)
    {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (hx : x ∈ supportAlg R A) : map f x = map g x :=
  AlgHom.adjoin_le_equalizer (map f) (map g) (by
    rintro _ ⟨v, hv, rfl⟩
    change map f (ι R v) = map g (ι R v)
    rw [map_apply_ι, map_apply_ι, hfg v hv]) hx

/-- **A pair substitution reads on the span of `A` only the columns at `A`** (home:
`GeneratorSupport`, after `pairMap_mem_supportSpan`). -/
theorem pairMap_congr_of_mem_supportSpan {R κ κ' : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]
    [Finite κ'] [LinearOrder κ'] {A : Set κ} {P Q P' Q' : Matrix κ' κ R}
    (hP : ∀ j ∈ A, ∀ i, P i j = P' i j) (hQ : ∀ j ∈ A, ∀ i, Q i j = Q' i j)
    {v : κ ×ₗ Fin 2 → R} (hv : v ∈ supportSpan R A) : pairMap P Q v = pairMap P' Q' v := by
  have : Fintype κ' := Fintype.ofFinite κ'
  rw [← Finset.univ_sum_single v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective q
  by_cases hj : j ∈ A
  · rw [single_eq_smul_single, map_smul, map_smul]
    congr 1
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hc with rfl | rfl
    · rw [pairMap_single_zero, pairMap_single_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hP j hj i]
    · rw [pairMap_single_one, pairMap_single_one]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hQ j hj i]
  · rw [mem_supportSpan.1 hv (toLex (j, c)) hj, Pi.single_zero, map_zero, map_zero]

/-- **On the subalgebra of `A` the shift reads only the field on the span of `A`** (home:
`RowSubstitution`, after `fluctuationShift_map_inr`). -/
theorem fluctuationShift_map_inr_congr_of_mem_supportAlg {R κ N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] {A : Set κ} {f g : (κ ×ₗ Fin 2 → R) →ₗ[R] N}
    (hfg : ∀ v ∈ supportSpan R A, f v = g v) {y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hy : y ∈ supportAlg R A) :
    fluctuationShift f (map (LinearMap.inr R N _) y) =
      fluctuationShift g (map (LinearMap.inr R N _) y) := by
  rw [fluctuationShift_map_inr, fluctuationShift_map_inr]
  exact map_congr_of_mem_supportAlg (fun v hv ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hfg v hv]) hy

end ExteriorAlgebra

namespace AffineSignedPerm

section NestedTorus

open EuclideanSpace ZMod

variable {n L k N' : ℕ} [NeZero L] [NeZero N']

omit [NeZero L] [NeZero N'] in
/-- **The nested phase reads the links of its block** (home: `ReconstructionRows`, after
`nestedPhase`): `e^{iqτ_k A}(c)` depends on `A` only on the links based at the sites of `ℤ^{n+1}`
in the block of side `L^k` of the lift of `c` (`complexExtend_nestedContourSumₗ_congr_of_block`). -/
theorem nestedPhase_congr_of_block (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * N')))
    (hL : Odd L) (q : ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ}
    (c : Fin (n + 1) → ZMod (L ^ k * N'))
    (h : ∀ (z : Fin (n + 1) → ℤ) (μ : Fin (n + 1)),
      blockIndex (L ^ k) z = blockIndex (L ^ k) (torusLift c) →
        A (linkEquiv (p z, μ)) = A' (linkEquiv (p z, μ))) :
    nestedPhase p q A c = nestedPhase p q A' c := by
  have hτ : nestedPhaseMap p L k torusLift A (c, 1) =
      nestedPhaseMap p L k torusLift A' (c, 1) := by
    rw [nestedPhaseMap_apply, nestedPhaseMap_apply]
    exact complexExtend_nestedContourSumₗ_congr_of_block p hL k _ fun z μ hz ↦ h z μ hz
  ext
  simp only [nestedPhase, coe_expPhaseC, hτ]

end NestedTorus

/-- **The coarse transport reads the links of its coarse block** (home: `CoarseTransport`, after
`coarseTransportMap_gradient`): `τA(z', z)` runs from the centre `z'` of the block of side
`L^{k+1}` of the unit block `z` to the centre of `z`, both in that block, so it reads `A` only on
the links based in the block of side `L^{k+1}` of `z` (`complexExtend_contourSumₗ_congr_of_block`;
the straight contour stays in the coarse block). -/
theorem coarseTransportMap_congr_of_block {n : ℕ} {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (L k N₁ : ℕ) [NeZero L]
    {A A' : CubicalCell X (Fin (n + 1)) 1 → ℂ} (z : Fin (n + 1) → ZMod N₁)
    (h : ∀ (y : Fin (n + 1) → ℤ) (μ : Fin (n + 1)),
      blockIndex (L ^ (k + 1)) y = blockIndex L (ZMod.torusLift z) →
        A (linkEquiv (p y, μ)) = A' (linkEquiv (p y, μ))) :
    coarseTransportMap p L k N₁ A z = coarseTransportMap p L k N₁ A' z := by
  have hL := NeZero.pos L
  have hc : blockIndex (L ^ (k + 1))
      (blockCenter (L ^ (k + 1)) (blockIndex L (ZMod.torusLift z))) =
        blockIndex L (ZMod.torusLift z) := blockIndex_blockCenter (pow_pos hL _) _
  rw [coarseTransportMap_apply, coarseTransportMap_apply]
  refine complexExtend_contourSumₗ_congr_of_block p _ _ ?_ fun y μ hy ↦ h y μ (hy.trans hc)
  rw [add_sub_cancel, hc, pow_succ, blockIndex_mul, blockIndex_blockCenter (pow_pos hL _)]

section SourcePremises

open EuclideanSpace ZMod

variable {n L k N' K sc : ℕ} [NeZero L] [NeZero N']

/-- **The nested phases over `Y` read the links based over `Y`** (the premise `hψ` of the row
lemmas at the source phases `ψ = e^{iqτ_k A}`): `e^{iqτ_k A}(x, g)` reads the links based in the
block of side `L^k` of `x` (`complexExtend_nestedContourSumₗ_congr_of_block`), which lies in the
cube of `x` when `L^k ∣ s` (`cubeIndex_eq_of_block_eq`). -/
theorem expPhaseC_nestedPhaseMap_congr_of_cubeIndex (hL : Odd L) (hk : L ^ k ∣ sc) (q : ℝ)
    {Y : Finset (Fin (n + 1) → ZMod K)}
    {A₁ A₂ : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ x μ, cubeIndex sc K x ∈ Y → A₁ (linkEquiv (x, μ)) = A₂ (linkEquiv (x, μ)))
    (v : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)))
    (hv : cubeIndex sc K v.1 ∈ Y) :
    expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₁ v =
      expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₂ v := by
  have hτ : nestedPhaseMap (torusCast _) L k torusLift A₁ v =
      nestedPhaseMap (torusCast _) L k torusLift A₂ v := by
    rw [nestedPhaseMap_apply, nestedPhaseMap_apply]
    refine complexExtend_nestedContourSumₗ_congr_of_block _ hL k _ fun z μ hz ↦ hA _ μ ?_
    rw [cubeIndex_eq_of_block_eq hk (isTorusBlocks_torusCoarse (L ^ k) N')
      (torusCoarse_torusCast_of_blockIndex_eq hz)]
    exact hv
  ext
  simp only [coe_expPhaseC, hτ]

/-- **The coarse transports of the coarse blocks meeting `Y` read the links based over `Y`** (the
premise `hψL` of the row lemmas at the source coarse phases `ψ_L = e^{iqτA(z', z)}`): `τA(z', z)`
reads the links based in the block of side `L^{k+1}` of `z` (`coarseTransportMap_congr_of_block`),
which is the coarse block of `z`; it lies in one cube when `L^{k+1} ∣ s`. -/
theorem expPhaseC_coarseTransportMap_congr_of_cubeIndex (hk : L * L ^ k ∣ sc) (q : ℝ)
    {Y : Finset (Fin (n + 1) → ZMod K)}
    {A₁ A₂ : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ x μ, cubeIndex sc K x ∈ Y → A₁ (linkEquiv (x, μ)) = A₂ (linkEquiv (x, μ)))
    (e : Fin (n + 1) → ZMod (L * N')) (x : Fin (n + 1) → ZMod (L ^ k * (L * N')))
    (he : torusBlockIndex L N' e = torusBlockIndex L N' (torusBlockIndex (L ^ k) (L * N') x))
    (hx : cubeIndex sc K x ∈ Y) :
    expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₁ e =
      expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₂ e := by
  have hτ : coarseTransportMap (torusCast _) L k (L * N') A₁ e =
      coarseTransportMap (torusCast _) L k (L * N') A₂ e := by
    refine coarseTransportMap_congr_of_block _ L k _ e fun y μ hy ↦ hA _ μ ?_
    have hb : torusBlockIndex L N' (torusBlockIndex (L ^ k) (L * N') (torusCast _ y)) =
        torusBlockIndex L N' (torusBlockIndex (L ^ k) (L * N') x) := by
      refine Eq.trans ?_ he
      change torusCoarse L N' (torusCoarse (L ^ k) (L * N') (torusCast _ y)) = torusCoarse L N' e
      rw [torusCoarse_torusCoarse_torusCast, hy, blockIndex_torusLift_eq_torusLift_torusCoarse,
        torusCast_torusLift]
    rw [cubeIndex_eq_of_block_eq hk
      (AbelianGauge.isTorusBlocks_torusBlockIndex_comp (ι := Fin (n + 1)) (L ^ k) L N') hb]
    exact hx
  ext
  simp only [coe_expPhaseC, hτ]

end SourcePremises

section Rows

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] (β : X → B)
  (Y : Set X) [DecidablePred (· ∈ Y)] (η b μ h : ℝ)

omit [Fintype X] [Fintype s] in
/-- **A row of the difference of type `i` reads the link under its bond** (home: `Reconstruction`,
after `bondDifferenceC`; `bondPhaseC_congr`). -/
theorem bondDifferenceC_row_congr {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (v : (X × SignedPerm (Fin (n + 1))) × s) (hz : z (bondLink p v.1) = z' (bondLink p v.1))
    (i : Fin (n + 2)) (j : (X × SignedPerm (Fin (n + 1))) × s) :
    bondDifferenceC p γ w ρ z i v j = bondDifferenceC p γ w ρ z' i v j := by
  simp only [bondDifferenceC, Matrix.sub_apply, hoppingMatrix_apply, bondPhaseC_congr p v.1 hz i]

/-- **The first row of a block reads the block** (home: `Reconstruction`, after
`reconstructionInC`): the row of the label `(a, σ)` of `T(z, ψ)` reads the link field only under
the bonds of the sites of the block `a` and the phases only on the block. -/
theorem reconstructionInC_row_congr {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ ψ' : X → ℂˣ}
    (a : B)
    (hz : ∀ v : X × SignedPerm (Fin (n + 1)), β v.1 = a → z (bondLink p v) = z' (bondLink p v))
    (hψ : ∀ x, β x = a → ψ x = ψ' x) (σ : s) (j : (X × SignedPerm (Fin (n + 1))) × s) :
    reconstructionInC p γ w ρ β Y η b μ z ψ (a, σ) j =
      reconstructionInC p γ w ρ β Y η b μ z' ψ' (a, σ) j := by
  have hD : ∀ v : (X × SignedPerm (Fin (n + 1))) × s, β v.1.1 = a → ∀ i,
      bondDifferenceC p γ w ρ z i v j = bondDifferenceC p γ w ρ z' i v j := fun v hv i ↦
    bondDifferenceC_row_congr p γ w ρ v (hz v.1 hv) i j
  unfold reconstructionInC
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [blockAverageUnits_apply]
  split_ifs with hv
  · rw [hψ v.1.1 hv.1]
    congr 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, outDiag,
      Matrix.diagonal_mul, hD v hv.1]
  · rw [zero_mul, zero_mul]

/-- **The second row of a block reads the phases of the block** (home: `Reconstruction`, after
`reconstructionOutC`). -/
theorem reconstructionOutC_row_congr {ψ ψ' : X → ℂˣ} (a : B) (hψ : ∀ x, β x = a → ψ x = ψ' x)
    (σ : s) (j : (X × SignedPerm (Fin (n + 1))) × s) :
    reconstructionOutC p γ w ρ β Y η b h ψ (a, σ) j =
      reconstructionOutC p γ w ρ β Y η b h ψ' (a, σ) j := by
  unfold reconstructionOutC
  rw [Matrix.smul_apply, Matrix.smul_apply]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  unfold outDiag
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
  simp only [blockAverageUnits_apply]
  by_cases hv : β u.1.1 = a ∧ u.2 = σ
  · rw [ite_eq_left hv, ite_eq_left hv, hψ u.1.1 hv.1]
  · rw [ite_eq_right hv, ite_eq_right hv]

end Rows

section Barred

open scoped Kronecker

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] {B : Type*} [DecidableEq B] [Fintype B] (C C' : Matrix s s ℂ)

omit [AddCommGroup X] [DecidableEq s] in
/-- **The barred row of a block reads the row of the block** (home: `Reconstruction`, after
`barRow`): `C⁻¹ T C` acts on the spins only. -/
theorem barRow_row_congr {M M' : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ} (a : B)
    (hM : ∀ σ j, M (a, σ) j = M' (a, σ) j) (σ : s) (j : (X × SignedPerm (Fin (n + 1))) × s) :
    barRow C C' M (a, σ) j = barRow C C' M' (a, σ) j := by
  have hrow : ∀ (N : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) k,
      ((1 : Matrix B B ℂ) ⊗ₖ C' * N) (a, σ) k = ∑ σ', C' σ σ' * N (a, σ') k := fun N k ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    · intro b' _ hb
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb), zero_mul,
        Finset.sum_const_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  simp only [barRow]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [hrow, hM]

end Barred

end AffineSignedPerm

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- **The sites within `R ≤ s/2` of the support of `h_k` lie over `□_k^{~1}`** (home:
`CosCubePartition`, after `mem_cubeSites_cubeNeighbours_of_circleDist_lt`; the geometric check of
the row argument of NLM1 prop:rgnl-finite-locality, QED3.tex:11636–11644 at 31a47c5): on
`(ℤ/n)^ι`, `n = s N`, `h_k` vanishes at distance `3s/4` from the centre of `k`, so a site within
`R` of its support is within `3s/4 + s/2 < 3s/2` of that centre. -/
theorem mem_cubeSites_cubeNeighbours_of_torusSupDist_le [NeZero n] {s N R : ℕ} (hn : s * N = n)
    (hs : 0 < s) (hR : 2 * R ≤ s) {k : ι → ZMod N} {x y : ι → ZMod n}
    (hy : cosCubePartition s k y ≠ 0) (hxy : ZMod.torusSupDist x y ≤ R) :
    x ∈ cubeSites s N (cubeNeighbours k) := by
  refine mem_cubeSites_cubeNeighbours_of_circleDist_lt hn fun μ ↦ ?_
  have h1 := lt_of_cosCubePartition_ne_zero s hs k hy μ
  have h2 : circleDist (x μ - y μ) ≤ R := ZMod.torusSupDist_le_iff.1 hxy μ
  have h3 := circleDist_sub_le (x μ) (y μ) (cubeCorner s n (k μ) + ((s / 2 : ℕ) : ZMod n))
  have h4 : 4 * circleDist (y μ - (cubeCorner s n (k μ) + ((s / 2 : ℕ) : ZMod n))) < 3 * s := by
    have : ((4 * circleDist (y μ - (cubeCorner s n (k μ) + ((s / 2 : ℕ) : ZMod n))) : ℕ) : ℝ) <
        ((3 * s : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- **The link of a path of length at most one joins its two ends** (home: `Path`, after
`pathLinks_cons`). -/
theorem mem_pathLinks_of_length_le_one {X : Type*} [AddGroup X] {e : ι → X} {x : X}
    {w : List (ι × Bool)} (hw : w.length ≤ 1) {l : LatticeLink X ι} (hl : l ∈ pathLinks e x w) :
    (l.site = x ∧ l.site + e l.dir = pathEnd e x w) ∨
      (l.site = pathEnd e x w ∧ l.site + e l.dir = x) := by
  rcases w with _ | ⟨⟨μ, _ | _⟩, _ | ⟨t, w⟩⟩
  · simp at hl
  · rw [pathLinks_cons, pathLinks_nil, List.mem_singleton] at hl
    subst hl
    exact Or.inr ⟨rfl, sub_add_cancel x (e μ)⟩
  · simp at hw
  · rw [pathLinks_cons, pathLinks_nil, List.mem_singleton] at hl
    subst hl
    exact Or.inl ⟨rfl, rfl⟩
  · simp at hw

end LatticeGauge

namespace AffineSignedPerm

section MeanFieldConnection

open Parametrix
open scoped Kronecker

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ} (Γ : Matrix s s ℂ) (π : B₁ → Bc)

/-- **A row of the weakened mean field attached to `Y` reads the connection only over `Y`**
(NLM1 prop:rgnl-finite-locality, QED3.tex:11642–11644 at 31a47c5: the row of `H_k(s'', B)`
"depends on `B` only on bonds meeting" the component, which lies in `Y`): the geometric check of
`weakenedMeanField_apply_congr_connection`. For a corner `k` with `□_k^{~1} ⊆ Y` the rows within
the sup range `R ≤ s/2` of the support of `h_k` lie over `□_k^{~1}`
(`LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le`), and so does the enlarged cube
`W_k`; when the coarse blocks lie in the cubes (`hblk`), the data read there are the link fields
on the links with an end over `Y`, the phases `ψ` over `Y` and the coarse phases `ψ_L` of the
coarse blocks meeting `Y`. -/
theorem weakenedMeanField_apply_congr_of_cubeSites (hn : sc * K = N) (hsc : 0 < sc) {R : ℕ}
    (hR : 2 * R ≤ sc) (a b : ℝ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    {t : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 → c' ∈ Y)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v')
    (hz : ∀ x μ, (cubeIndex sc K x ∈ Y ∨ cubeIndex sc K (x + p (Pi.single μ 1)) ∈ Y) →
      z₁ (linkEquiv (x, μ)) = z₂ (linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), cubeIndex sc K v.1 ∈ Y →
      ψ₁ v = ψ₂ v)
    (hψL : ∀ e x, π e = π (β₁ x) → cubeIndex sc K x ∈ Y → ψL₁ e = ψL₂ e)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) (e : B₁ × s) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b z₁ ψ₁ t x e =
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b z₂ ψ₂ t x e := by
  refine weakenedMeanField_apply_congr_connection γ w ρ p L ℓ₁ β₁ M Γ π hn hsc hR a b hA₁ hA₂ hY
    (fun k hk y ⟨y', hy', hyy'⟩ ↦ ?_) hdvd hodd
    (fun k hk ↦ ⟨fun x μ hx ↦ hz x μ (Or.inl (hk hx)), fun v hv ↦ hψ v (hk hv),
      fun x hx ↦ hψL _ x rfl (hk hx)⟩) hx e
  have hyY : cubeIndex sc K y.1.1 ∈ Y :=
    hk (LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le hn hsc hR hy' hyy')
  refine ⟨fun i ↦ ?_, fun v hv ↦ hψ v (by rw [hblk _ _ hv]; exact hyY),
    fun e he ↦ hψL e y.1.1 he hyY⟩
  unfold bondPhaseC
  split_ifs
  · rw [hz _ _ (Or.inl hyY)]
  · rw [hz (y.1.1 - p (Pi.single (y.1.2.right 0) 1)) _ (Or.inr (by rwa [sub_add_cancel]))]
  · rfl

omit [NeZero K] in
/-- **The rows of the penalized operator over `Y` read the connection only over `Y`** (NLM1
prop:rgnl-finite-locality, QED3.tex:11636–11644 at 31a47c5; `penalizedOperatorC_row_congr`): the
bond phases of a site over `Y` read the links with an end at it, and its unit block and coarse
block lie over `Y` when the coarse blocks lie in the cubes (`hblk`). -/
theorem penalizedOperatorC_row_congr_of_cubeSites (cf : Bool × Bool → ℂ)
    {Y : Finset (Fin (n + 1) → ZMod K)}
    {ψL₁ ψL₂ : B₁ → ℂˣ} {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v')
    (hz : ∀ x μ, (cubeIndex sc K x ∈ Y ∨ cubeIndex sc K (x + p (Pi.single μ 1)) ∈ Y) →
      z₁ (linkEquiv (x, μ)) = z₂ (linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), cubeIndex sc K v.1 ∈ Y →
      ψ₁ v = ψ₂ v)
    (hψL : ∀ e x, π e = π (β₁ x) → cubeIndex sc K x ∈ Y → ψL₁ e = ψL₂ e)
    (y : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (hy : cubeIndex sc K y.1.1 ∈ Y) (y' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ cf y y' =
      penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ cf y y' := by
  refine penalizedOperatorC_row_congr γ w ρ p β₁ M Γ cf π y (fun i ↦ ?_)
    (fun v hv ↦ hψ v (by rw [hblk _ _ hv]; exact hy)) (fun e he ↦ hψL e y.1.1 he hy) y'
  unfold bondPhaseC
  split_ifs
  · rw [hz _ _ (Or.inl hy)]
  · rw [hz (y.1.1 - p (Pi.single (y.1.2.right 0) 1)) _ (Or.inr (by rwa [sub_add_cancel]))]
  · rfl

/-- **A row of the coarse penalty inverse reads the coarse phases of its `L`-block** (home:
`WeakenedLocality`, after `coarsePenaltyInverse_apply_eq_zero`): `𝓑_{k,y}` combines the pieces
of `1 ⊗ Γ` and `P_L` (`penaltyPiece_row_congr`, `blockMeanUnits_row_congr`). -/
theorem coarsePenaltyInverse_row_congr (b c y : ℝ) {ψL₁ ψL₂ : B₁ → ℂˣ} (e : B₁ × s)
    (hψL : ∀ e', π e' = π e.1 → ψL₁ e' = ψL₂ e') (e' : B₁ × s) :
    coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL₁) b c y e e' =
      coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL₂) b c y e e' := by
  rw [coarsePenaltyInverse, coarsePenaltyInverse, Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, penaltyPiece_row_congr Γ e (fun _ _ ↦ rfl)
    (fun σ f ↦ blockMeanUnits_row_congr π (e.1, σ) hψL f) x e']

/-- **A row of the weakened coarse covariance at a unit block of an `L`-block meeting `Y` reads the
connection only over `Y`** (NLM1 prop:rgnl-finite-locality, QED3.tex:11644–11645 at 31a47c5: "at
a column of this row, the corresponding row of `Γ_k(s'', B)` has columns in the same component"):
under the hypotheses of `weakenedMeanField_apply_congr_of_cubeSites` for `F_0`, the row `y` of
`Γ(t) = 𝓑 + a b² 𝓑 𝒬 S_0^{sy}(t) 𝒬♯ 𝓑` agrees at the two connections. The row of `𝓑` reads the
coarse phases of the `L`-block of `y`; `𝓑 𝒬` reaches the sites of that block, which lie over `Y`
and are attached to `Y`; their rows of `S_0^{sy}` agree
(`weakenedSum_perturbedPolymerKernel_apply_congr_operator`) and have columns under cutoffs of
corners with `□_k^{~1} ⊆ Y`, hence over `Y`, where `𝒬♯` and the next `𝓑` agree. -/
theorem weakenedCovariance_apply_congr_of_cubeSites (hn : sc * K = N) (hsc : 0 < sc) {R : ℕ}
    (hR : 2 * R ≤ sc) (a b c : ℝ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (blockPenaltyCoeffs a b c 0) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (blockPenaltyCoeffs a b c 0) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    {t : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 → c' ∈ Y)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v')
    (hz : ∀ x μ, (cubeIndex sc K x ∈ Y ∨ cubeIndex sc K (x + p (Pi.single μ 1)) ∈ Y) →
      z₁ (linkEquiv (x, μ)) = z₂ (linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), cubeIndex sc K v.1 ∈ Y →
      ψ₁ v = ψ₂ v)
    (hψL : ∀ e x, π e = π (β₁ x) → cubeIndex sc K x ∈ Y → ψL₁ e = ψL₂ e)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {y : B₁ × s}
    (hy : ∃ x₀, π (β₁ x₀) = π y.1 ∧ cubeIndex sc K x₀ ∈ Y) (y' : B₁ × s) :
    weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b c z₁ ψ₁ t y y' =
      weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b c z₂ ψ₂ t y y' := by
  obtain ⟨x₀, hx₀, hx₀Y⟩ := hy
  have hsite : ∀ x, π (β₁ x) = π y.1 → cubeIndex sc K x ∈ Y := fun x hx ↦ by
    rw [hblk x x₀ (hx.trans hx₀.symm)]; exact hx₀Y
  have hrowB : ∀ e : B₁ × s, (∃ x, π (β₁ x) = π e.1 ∧ cubeIndex sc K x ∈ Y) → ∀ e',
      coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL₁) b c 0 e e' =
        coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL₂) b c 0 e e' :=
    fun e ⟨x, hx, hxY⟩ e' ↦ coarsePenaltyInverse_row_congr Γ π b c 0 e
      (fun e'' he'' ↦ hψL e'' x (he''.trans hx.symm) hxY) e'
  have hatt : ∀ x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      cubeIndex sc K x.1.1 ∈ Y → ∀ k, cosCubePartition sc k x.1.1 ≠ 0 →
        (cubeNeighbours k ∩ Y).Nonempty := fun x hx k hk ↦
    ⟨_, mem_inter.2 ⟨LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le hn hsc
      (Nat.zero_le _) hk (by rw [ZMod.torusSupDist_self]), hx⟩⟩
  have hrows : ∀ k, cubeNeighbours k ⊆ Y →
      ∀ y₁ : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (∃ y₂ : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k y₂.1.1 ≠ 0 ∧ ZMod.torusSupDist y₁.1.1 y₂.1.1 ≤ R) → ∀ y₂,
      penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (blockPenaltyCoeffs a b c 0) y₁ y₂ =
        penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (blockPenaltyCoeffs a b c 0) y₁ y₂ :=
    fun k hk y₁ ⟨_, hy', hyy'⟩ y₂ ↦ penalizedOperatorC_row_congr_of_cubeSites γ w ρ p β₁ M Γ π
      _ hblk hz hψ hψL y₁
      (hk (LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le hn hsc hR hy' hyy')) y₂
  have hRk : ∀ k, cubeNeighbours k ⊆ Y →
      chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁
          (blockPenaltyCoeffs a b c 0) k =
        chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₂ z₂ ψ₂
            (blockPenaltyCoeffs a b c 0) k :=
    fun k hk ↦ chartPenalizedOperatorC_congr γ w ρ L ℓ₁ β₁ M Γ _ π hn hdvd
      (chartBounds_three_mul_div_two hdvd hodd).1 (chartBounds_three_mul_div_two hdvd hodd).2 k
      (fun x μ hx ↦ hz x μ (Or.inl (hk hx))) (fun v hv ↦ hψ v (hk hv))
      fun x hx ↦ hψL _ x rfl (hk hx)
  have hS : ∀ x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      cubeIndex sc K x.1.1 ∈ Y → ∀ x',
      weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁
            (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (blockPenaltyCoeffs a b c 0))
          cubeNeighbours) t x x' =
      weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₂ z₂ ψ₂
            (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (blockPenaltyCoeffs a b c 0))
          cubeNeighbours) t x x' := fun x hx x' ↦ by
    have h := weakenedSum_perturbedPolymerKernel_apply_congr_operator L ℓ₁ hn hsc hA₁ hA₂ hR hY
      hrows hRk (hatt x hx) x'
    rw [weakenedSum_perturbedPolymerKernelSym, weakenedSum_perturbedPolymerKernelSym,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply, h.1, h.2]
  have hc1 : ∀ x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL₁) b c 0 *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁) y x ≠ 0 →
      π (β₁ x.1.1) = π y.1 := fun x hx ↦ by
    obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero (by rwa [Matrix.mul_apply] at hx)
    have h1 : β₁ x.1.1 = f.1 := by
      by_contra h'
      refine (right_ne_zero_of_mul hf) ?_
      rw [blockAverageUnits_apply]
      exact ite_eq_right_iff.2 fun h'' ↦ absurd h''.1 h'
    have h2 : π y.1 = π f.1 := by
      by_contra h'
      exact (left_ne_zero_of_mul hf) (coarsePenaltyInverse_apply_eq_zero Γ π ψL₁ b c 0 h')
    rw [h1, ← h2]
  have hc2 : ∀ x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ((coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL₁) b c 0 *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁) *
      weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁
            (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (blockPenaltyCoeffs a b c 0))
          cubeNeighbours) t) y x' ≠ 0 →
      cubeIndex sc K x'.1.1 ∈ Y := fun x' hx' ↦ by
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (by rwa [Matrix.mul_apply] at hx')
    have hxY := hsite _ (hc1 x (left_ne_zero_of_mul hx))
    have hW := right_ne_zero_of_mul hx
    rw [weakenedSum_perturbedPolymerKernelSym, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul] at hW
    have hW' := right_ne_zero_of_mul hW
    obtain ⟨k, hkY, hk⟩ := exists_cubeNeighbours_subset_of_weakenedSum_apply_ne_zero L ℓ₁ _ _ hn
      hsc hA₁ hR hY (hatt x hxY) (by
        by_contra hc
        push Not at hc
        exact hW' (by rw [hc.1, hc.2, add_zero]))
    exact hkY (LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le hn hsc
      (Nat.zero_le _) hk (by rw [ZMod.torusSupDist_self]))
  rw [weakenedCovariance, weakenedCovariance, Matrix.add_apply, Matrix.add_apply,
    hrowB y ⟨x₀, hx₀, hx₀Y⟩ y']
  refine congrArg (_ + ·) (Matrix.mul_apply_congr_of_row (fun e ↦ ?_) (fun e he e' ↦ ?_) y')
  · refine Matrix.mul_apply_congr_of_row (fun x' ↦ ?_) (fun x' hx' e ↦ ?_) e
    · refine Matrix.mul_apply_congr_of_row (fun x ↦ ?_) (fun x hx x' ↦ hS x ?_ x') x'
      · refine Matrix.mul_apply_congr_of_row (hrowB y ⟨x₀, hx₀, hx₀Y⟩) (fun f hf x ↦ ?_) x
        have h2 : π y.1 = π f.1 := by
          by_contra h'
          exact hf (coarsePenaltyInverse_apply_eq_zero Γ π ψL₁ b c 0 h')
        rw [blockAverageUnits_apply, blockAverageUnits_apply]
        split_ifs with h
        · rw [hψ x.1 (hsite _ ((congrArg π h.1).trans h2.symm))]
        · rfl
      · exact hsite _ (hc1 x hx)
    · rw [Matrix.smul_apply, Matrix.smul_apply, blockLiftUnits_apply, blockLiftUnits_apply,
        hψ x'.1 (hc2 x' hx')]
  · obtain ⟨x', -, hx'⟩ := exists_ne_zero_of_sum_ne_zero (by rwa [Matrix.mul_apply] at he)
    have hq := right_ne_zero_of_mul hx'
    rw [Matrix.smul_apply, blockLiftUnits_apply] at hq
    refine hrowB e ⟨x'.1.1, ?_, hc2 x' (left_ne_zero_of_mul hx')⟩ e'
    by_contra h'
    exact hq (by rw [ite_eq_right_iff.2 fun h'' ↦ absurd (congrArg π h''.1) h', smul_zero])

/-- **A row of the barred weakened mean field attached to `Y` reads the connection only over `Y`**
(NLM1 prop:rgnl-finite-locality, QED3.tex:11642–11644 at 31a47c5: "the row of `H_k(s'', B)`, and
its barred counterpart"): `H̄ = (1 ⊗ V') H(-B) (1 ⊗ V)` with `1 ⊗ V'` diagonal in the sites, and
`weakenedMeanField_apply_congr_of_cubeSites` at the inverted data. -/
theorem barWeakenedMeanField_apply_congr_of_cubeSites (V V' : Matrix s s ℂ) (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hR : 2 * R ≤ sc) (a b : ℝ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁⁻¹ z₁⁻¹ ψ₁⁻¹
      (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂⁻¹ z₂⁻¹ ψ₂⁻¹
      (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    {t : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 → c' ∈ Y)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v')
    (hz : ∀ x μ, (cubeIndex sc K x ∈ Y ∨ cubeIndex sc K (x + p (Pi.single μ 1)) ∈ Y) →
      z₁ (linkEquiv (x, μ)) = z₂ (linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), cubeIndex sc K v.1 ∈ Y →
      ψ₁ v = ψ₂ v)
    (hψL : ∀ e x, π e = π (β₁ x) → cubeIndex sc K x ∈ Y → ψL₁ e = ψL₂ e)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) (e : B₁ × s) :
    barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b z₁ ψ₁ V V' t x e =
      barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b z₂ ψ₂ V V' t x e := by
  simp only [barWeakenedMeanField]
  refine Matrix.mul_apply_congr_of_row (fun y ↦ ?_) (fun _ _ _ ↦ rfl) e
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun x' _ ↦ ?_
  by_cases hx' : x.1 = x'.1
  · rw [weakenedMeanField_apply_congr_of_cubeSites γ w ρ p L ℓ₁ β₁ M Γ π hn hsc hR a b hA₁ hA₂ hY
      hblk (fun x μ hx ↦ by rw [Pi.inv_apply, Pi.inv_apply, hz x μ hx])
      (fun v hv ↦ by rw [Pi.inv_apply, Pi.inv_apply, hψ v hv])
      (fun e x he hx ↦ by rw [Pi.inv_apply, Pi.inv_apply, hψL e x he hx]) hdvd hodd
      (fun k hk ↦ hx k (by rwa [hx'])) y]
  · simp only [kroneckerMap_apply, Matrix.one_apply_ne hx', zero_mul]

/-- **The local Dirac primitive of `Z` reads the connection only over `Z`** (NLM1
prop:rgnl-finite-locality, QED3.tex:11676–11677 at 31a47c5: "for `G₁` at `k ≥ 1`, the kernel
`M_k(X, ·)` has both indices in `X` and depends on the connection only on bonds meeting `X`"):
the polymer propagators `S(Z)` of the two penalized operators agree
(`perturbedPolymerKernel_congr_of_rows`, `perturbedPolymerKernelLeft_congr_of_rows`; their rows
near the corners of `Z` lie over `Z`), and the ends of their nonzero entries lie under cutoffs of
corners of `Z`, hence over `Z`, where `𝒬` and `𝒬♯` agree. -/
theorem weakenedDiracPrimitive_congr_of_cubeSites (hn : sc * K = N) (hsc : 0 < sc) {R : ℕ}
    (hR : 2 * R ≤ sc) (a b : ℝ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    {Z : Finset (Fin (n + 1) → ZMod K)}
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v')
    (hz : ∀ x μ, (cubeIndex sc K x ∈ Z ∨ cubeIndex sc K (x + p (Pi.single μ 1)) ∈ Z) →
      z₁ (linkEquiv (x, μ)) = z₂ (linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), cubeIndex sc K v.1 ∈ Z →
      ψ₁ v = ψ₂ v)
    (hψL : ∀ e x, π e = π (β₁ x) → cubeIndex sc K x ∈ Z → ψL₁ e = ψL₂ e)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) :
    weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b z₁ ψ₁ Z =
      weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b z₂ ψ₂ Z := by
  have hrows : ∀ k, cubeNeighbours k ⊆ Z →
      ∀ y₁ : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (∃ y₂ : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k y₂.1.1 ≠ 0 ∧ ZMod.torusSupDist y₁.1.1 y₂.1.1 ≤ R) → ∀ y₂,
      penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ)) y₁ y₂ =
        penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (fun _ ↦ ((a * b : ℝ) : ℂ)) y₁ y₂ :=
    fun k hk y₁ ⟨_, hy', hyy'⟩ y₂ ↦ penalizedOperatorC_row_congr_of_cubeSites γ w ρ p β₁ M Γ π
      _ hblk hz hψ hψL y₁
      (hk (LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le hn hsc hR hy' hyy')) y₂
  have hRk : ∀ k, cubeNeighbours k ⊆ Z →
      chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁
          (fun _ ↦ ((a * b : ℝ) : ℂ)) k =
        chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₂ z₂ ψ₂
            (fun _ ↦ ((a * b : ℝ) : ℂ)) k :=
    fun k hk ↦ chartPenalizedOperatorC_congr γ w ρ L ℓ₁ β₁ M Γ _ π hn hdvd
      (chartBounds_three_mul_div_two hdvd hodd).1 (chartBounds_three_mul_div_two hdvd hodd).2 k
      (fun x μ hx ↦ hz x μ (Or.inl (hk hx))) (fun v hv ↦ hψ v (hk hv))
      fun x hx ↦ hψL _ x rfl (hk hx)
  have hS : perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ fun _ ↦ ((a * b : ℝ) : ℂ)) cubeNeighbours Z =
      perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ fun _ ↦ ((a * b : ℝ) : ℂ)) cubeNeighbours
        Z := by
    rw [perturbedPolymerKernelSym, perturbedPolymerKernelSym,
      perturbedPolymerKernel_congr_of_rows L ℓ₁ hA₁ hA₂ cubeNeighbours Z hrows hRk,
      perturbedPolymerKernelLeft_congr_of_rows L ℓ₁ hA₁ hA₂ cubeNeighbours Z hrows hRk]
  have hover : ∀ x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ fun _ ↦ ((a * b : ℝ) : ℂ)) cubeNeighbours Z
        x x' ≠ 0 → cubeIndex sc K x.1.1 ∈ Z ∧ cubeIndex sc K x'.1.1 ∈ Z := by
    intro x x' h
    rw [perturbedPolymerKernelSym, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h
    have h' := right_ne_zero_of_mul h
    have key : (∃ k, cubeNeighbours k ⊆ Z ∧ cosCubePartition sc k x.1.1 ≠ 0) ∧
        ∃ k, cubeNeighbours k ⊆ Z ∧ cosCubePartition sc k x'.1.1 ≠ 0 := by
      by_cases h0 : perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁
            fun _ ↦ ((a * b : ℝ) : ℂ))
          (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ fun _ ↦ ((a * b : ℝ) : ℂ))
          cubeNeighbours Z x x' = 0
      · rw [h0, zero_add] at h'
        exact exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
          chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc k)
            (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
              (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁
                ψ₁ fun _ ↦ ((a * b : ℝ) : ℂ))
              (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ fun _ ↦ ((a * b : ℝ) : ℂ)) k))
          (A := penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ fun _ ↦ ((a * b : ℝ) : ℂ))
          cubeNeighbours Z h'
      · exact exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero (G := fun k ↦
          chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc k)
            (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
              (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁
                ψ₁ fun _ ↦ ((a * b : ℝ) : ℂ))
              (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ fun _ ↦ ((a * b : ℝ) : ℂ)) k))
          (A := penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ fun _ ↦ ((a * b : ℝ) : ℂ))
          cubeNeighbours Z h0
    obtain ⟨⟨k, hk, hkx⟩, k', hk', hkx'⟩ := key
    exact ⟨hk (LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le hn hsc
        (Nat.zero_le _) hkx (by rw [ZMod.torusSupDist_self])),
      hk' (LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le hn hsc
        (Nat.zero_le _) hkx' (by rw [ZMod.torusSupDist_self]))⟩
  ext e e'
  rw [weakenedDiracPrimitive, weakenedDiracPrimitive, Matrix.smul_apply, Matrix.smul_apply, ← hS]
  refine congrArg (_ • ·) ?_
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine sum_congr rfl fun x' _ ↦ sum_congr rfl fun x _ ↦ ?_
  by_cases h0 : perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ fun _ ↦ ((a * b : ℝ) : ℂ)) cubeNeighbours Z
        x x' = 0
  · simp only [h0, mul_zero, zero_mul]
  · obtain ⟨hx, hx'⟩ := hover x x' h0
    rw [blockAverageUnits_apply, blockAverageUnits_apply, blockLiftUnits_apply,
      blockLiftUnits_apply, hψ x.1 hx, hψ x'.1 hx']

/-- **A row of `H_k Γ_k` attached to `Y` reads the connection only over `Y`** (NLM1
prop:rgnl-finite-locality, QED3.tex:11642–11645 at 31a47c5; the columns of `W_k^# = H_k^# Γ̃_k` at
the ordinary legs): a column `e` of the row `x` of `H(t)` is the unit block of a site under the
cutoff of a corner with `□_k^{~1} ⊆ Y`
(`exists_cubeNeighbours_subset_of_weakenedMeanField_apply_ne_zero`), hence of a site over `Y`,
where the row `e` of `Γ(t)` agrees (`weakenedCovariance_apply_congr_of_cubeSites`). -/
theorem weakenedMeanField_mul_weakenedCovariance_apply_congr_of_cubeSites (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hR : 2 * R ≤ sc) (a b c : ℝ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₀₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (blockPenaltyCoeffs a b c 0) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₀₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (blockPenaltyCoeffs a b c 0) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    {t : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 → c' ∈ Y)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v')
    (hz : ∀ x μ, (cubeIndex sc K x ∈ Y ∨ cubeIndex sc K (x + p (Pi.single μ 1)) ∈ Y) →
      z₁ (linkEquiv (x, μ)) = z₂ (linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), cubeIndex sc K v.1 ∈ Y →
      ψ₁ v = ψ₂ v)
    (hψL : ∀ e x, π e = π (β₁ x) → cubeIndex sc K x ∈ Y → ψL₁ e = ψL₂ e)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) (e : B₁ × s) :
    (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b z₁ ψ₁ t *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b c z₁ ψ₁ t) x e =
      (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b z₂ ψ₂ t *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b c z₂ ψ₂ t) x e := by
  refine Matrix.mul_apply_congr_of_row
    (weakenedMeanField_apply_congr_of_cubeSites γ w ρ p L ℓ₁ β₁ M Γ π hn hsc hR a b hA₁ hA₂ hY
      hblk hz hψ hψL hdvd hodd hx) (fun e' he' e'' ↦ ?_) e
  obtain ⟨d, hd, k, hk, hkd⟩ := exists_cubeNeighbours_subset_of_weakenedMeanField_apply_ne_zero
    γ w ρ p L ℓ₁ β₁ M Γ π ψL₁ a b z₁ ψ₁ hn hsc hA₁ hR hY hx he'
  have hde : β₁ d.1.1 = e'.1 := by
    by_contra h'
    exact hd (by rw [blockLiftUnits_apply]; exact ite_eq_right_iff.2 fun h'' ↦ absurd h''.1 h')
  exact weakenedCovariance_apply_congr_of_cubeSites γ w ρ p L ℓ₁ β₁ M Γ π hn hsc hR a b c hA₀₁
    hA₀₂ hY hblk hz hψ hψL hdvd hodd ⟨d.1.1, congrArg π hde,
      hk (LatticeGauge.mem_cubeSites_cubeNeighbours_of_torusSupDist_le hn hsc (Nat.zero_le _) hkd
        (by rw [ZMod.torusSupDist_self]))⟩ e''

end MeanFieldConnection

section SourceRows

/-!
### The rows at the source data

At `τ_k`, `ψ = e^{iqτ_k A}`, `ψ_L = e^{iqτA(z', z)}`, `z = e^{iqA}` (fine torus
`(ℤ/L^k L N')³`, unit blocks of side `L^k`, coarse blocks of side `L^{k+1} ∣ s`) the premises of
the generic row lemmas are proved: the sup range `L^{k+1}`
(`torusSupDist_le_of_penalizedOperatorC_torusBlocks`), the coarse blocks in the cubes
(`cubeIndex_eq_of_block_eq`) and the phases (`expPhaseC_nestedPhaseMap_congr_of_cubeIndex`,
`expPhaseC_coarseTransportMap_congr_of_cubeIndex`). The only connection premise left is that the
two connections agree on the bonds with an end over `Y` (QED3.tex:11587 at 31a47c5).
-/

open EuclideanSpace ZMod
open scoped Kronecker

variable {L k N' K sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (M : ℝ)
  (Γ : Matrix s s ℂ) (q : ℝ)

/-- **A row of `H_k` attached to `Y` reads the connection only on the bonds meeting `Y`, at the
source data** (NLM1 prop:rgnl-finite-locality, QED3.tex:11642–11644 at 31a47c5; the rows of
`J_k^#`): `weakenedMeanField_apply_congr_of_cubeSites` with its premises proved at the source data
(section note). -/
theorem weakenedMeanField_apply_congr_of_bonds (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (a b : ℝ)
    {t : (Fin 3 → ZMod K) → ℂ} {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ → t c₁ ≠ 0 →
      c₁ ∈ Y)
    {A₁ A₂ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) 1 → ℂ}
    (hA : ∀ y μ, (cubeIndex sc K y ∈ Y ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ Y) →
      A₁ (linkEquiv (y, μ)) = A₂ (linkEquiv (y, μ)))
    {x : ((Fin 3 → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin 3)) × s}
    (hx : ∀ j, cosCubePartition sc j x.1.1 ≠ 0 → (cubeNeighbours j ∩ Y).Nonempty)
    (e : (Fin 3 → ZMod (L * N')) × s) :
    weakenedMeanField γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        cubeNeighbours (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₁) a b (expLinkC q A₁)
        (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₁) t x e =
    weakenedMeanField γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        cubeNeighbours (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₂) a b (expLinkC q A₂)
        (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₂) t x e := by
  have hsc : 0 < sc := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne (L ^ k * (L * N')) (by rw [← hn, h0, zero_mul])
  exact weakenedMeanField_apply_congr_of_cubeSites γ w ρ (torusCast _) L ℓ₁
    (torusBlockIndex (L ^ k) (L * N')) M Γ (torusBlockIndex L N') hn hsc hR a b
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ M Γ _ _ _ h)
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ M Γ _ _ _ h) hY
    (fun _ _ h ↦ cubeIndex_eq_of_block_eq hk
      (AbelianGauge.isTorusBlocks_torusBlockIndex_comp (L ^ k) L N') h)
    (fun y μ hy ↦ by simp only [expLinkC, hA y μ (by rwa [torusCast_single] at hy)])
    (fun v hv ↦ expPhaseC_nestedPhaseMap_congr_of_cubeIndex hL (dvd_of_mul_left_dvd hk) q
      (fun y μ hy ↦ hA y μ (Or.inl hy)) v hv)
    (fun e' y he hy ↦ expPhaseC_coarseTransportMap_congr_of_cubeIndex hk q
      (fun y μ hy ↦ hA y μ (Or.inl hy)) e' y he hy) hdvd hodd hx e

/-- **A row of `H_k Γ_k` attached to `Y` reads the connection only on the bonds meeting `Y`, at
the source data** (NLM1 prop:rgnl-finite-locality, QED3.tex:11642–11645 at 31a47c5; the
ordinary-leg columns of `W_k^#`):
`weakenedMeanField_mul_weakenedCovariance_apply_congr_of_cubeSites` with its premises proved at the
source data (section note). -/
theorem weakenedMeanField_mul_weakenedCovariance_apply_congr_of_bonds (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (a b : ℝ) (c : ℝ)
    {t : (Fin 3 → ZMod K) → ℂ} {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ → t c₁ ≠ 0 →
      c₁ ∈ Y)
    {A₁ A₂ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) 1 → ℂ}
    (hA : ∀ y μ, (cubeIndex sc K y ∈ Y ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ Y) →
      A₁ (linkEquiv (y, μ)) = A₂ (linkEquiv (y, μ)))
    {x : ((Fin 3 → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin 3)) × s}
    (hx : ∀ j, cosCubePartition sc j x.1.1 ≠ 0 → (cubeNeighbours j ∩ Y).Nonempty)
    (e : (Fin 3 → ZMod (L * N')) × s) :
    (weakenedMeanField γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        cubeNeighbours (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₁) a b (expLinkC q A₁)
        (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₁) t *
      weakenedCovariance γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        cubeNeighbours (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₁) a b c (expLinkC q A₁)
        (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₁) t) x e =
    (weakenedMeanField γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        cubeNeighbours (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₂) a b (expLinkC q A₂)
        (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₂) t *
      weakenedCovariance γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        cubeNeighbours (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₂) a b c (expLinkC q A₂)
        (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₂) t) x e := by
  have hsc : 0 < sc := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne (L ^ k * (L * N')) (by rw [← hn, h0, zero_mul])
  exact weakenedMeanField_mul_weakenedCovariance_apply_congr_of_cubeSites γ w ρ
    (torusCast _) L ℓ₁
    (torusBlockIndex (L ^ k) (L * N')) M Γ (torusBlockIndex L N') hn hsc hR a b c
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ M Γ _ _ _ h)
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ M Γ _ _ _ h)
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ M Γ _ _ _ h)
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ M Γ _ _ _ h) hY
    (fun _ _ h ↦ cubeIndex_eq_of_block_eq hk
      (AbelianGauge.isTorusBlocks_torusBlockIndex_comp (L ^ k) L N') h)
    (fun y μ hy ↦ by simp only [expLinkC, hA y μ (by rwa [torusCast_single] at hy)])
    (fun v hv ↦ expPhaseC_nestedPhaseMap_congr_of_cubeIndex hL (dvd_of_mul_left_dvd hk) q
      (fun y μ hy ↦ hA y μ (Or.inl hy)) v hv)
    (fun e' y he hy ↦ expPhaseC_coarseTransportMap_congr_of_cubeIndex hk q
      (fun y μ hy ↦ hA y μ (Or.inl hy)) e' y he hy) hdvd hodd hx e

/-- **A row of `H̄_k` attached to `Y` reads the connection only on the bonds meeting `Y`, at the
source data** (NLM1 prop:rgnl-finite-locality, QED3.tex:11642–11644 at 31a47c5; the
ordinary-leg columns of `W̄_k^#`): `barWeakenedMeanField_apply_congr_of_cubeSites` with its
premises proved at the source data (section note). -/
theorem barWeakenedMeanField_apply_congr_of_bonds (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (a b : ℝ) (V V' : Matrix s s ℂ)
    {t : (Fin 3 → ZMod K) → ℂ} {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ → t c₁ ≠ 0 →
      c₁ ∈ Y)
    {A₁ A₂ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) 1 → ℂ}
    (hA : ∀ y μ, (cubeIndex sc K y ∈ Y ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ Y) →
      A₁ (linkEquiv (y, μ)) = A₂ (linkEquiv (y, μ)))
    {x : ((Fin 3 → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin 3)) × s}
    (hx : ∀ j, cosCubePartition sc j x.1.1 ≠ 0 → (cubeNeighbours j ∩ Y).Nonempty)
    (e : (Fin 3 → ZMod (L * N')) × s) :
    barWeakenedMeanField γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        cubeNeighbours (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₁) a b (expLinkC q A₁)
        (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₁) V V' t x e =
    barWeakenedMeanField γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        cubeNeighbours (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₂) a b (expLinkC q A₂)
        (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₂) V V' t x e := by
  have hsc : 0 < sc := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne (L ^ k * (L * N')) (by rw [← hn, h0, zero_mul])
  exact barWeakenedMeanField_apply_congr_of_cubeSites γ w ρ (torusCast _) L ℓ₁
    (torusBlockIndex (L ^ k) (L * N')) M Γ (torusBlockIndex L N') V V' hn hsc hR a b
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ M Γ _ _ _ h)
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ M Γ _ _ _ h) hY
    (fun _ _ h ↦ cubeIndex_eq_of_block_eq hk
      (AbelianGauge.isTorusBlocks_torusBlockIndex_comp (L ^ k) L N') h)
    (fun y μ hy ↦ by simp only [expLinkC, hA y μ (by rwa [torusCast_single] at hy)])
    (fun v hv ↦ expPhaseC_nestedPhaseMap_congr_of_cubeIndex hL (dvd_of_mul_left_dvd hk) q
      (fun y μ hy ↦ hA y μ (Or.inl hy)) v hv)
    (fun e' y he hy ↦ expPhaseC_coarseTransportMap_congr_of_cubeIndex hk q
      (fun y μ hy ↦ hA y μ (Or.inl hy)) e' y he hy) hdvd hodd hx e

/-- **The local Dirac primitive of `Z` reads the connection only on the bonds meeting `Z`, at the
source data** (NLM1 prop:rgnl-finite-locality, QED3.tex:11676–11677 at 31a47c5: "the kernel
`M_k(X, ·)` has both indices in `X` and depends on the connection only on bonds meeting `X`"):
`weakenedDiracPrimitive_congr_of_cubeSites` with its premises proved at the source data (section
note). -/
theorem weakenedDiracPrimitive_congr_of_bonds (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (a b : ℝ) {Z : Finset (Fin 3 → ZMod K)}
    {A₁ A₂ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) 1 → ℂ}
    (hA : ∀ y μ, (cubeIndex sc K y ∈ Z ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ Z) →
      A₁ (linkEquiv (y, μ)) = A₂ (linkEquiv (y, μ))) :
    weakenedDiracPrimitive γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        cubeNeighbours (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₁) a b (expLinkC q A₁)
        (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₁) Z =
    weakenedDiracPrimitive γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        cubeNeighbours (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')) A₂) a b (expLinkC q A₂)
        (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift) A₂) Z := by
  have hsc : 0 < sc := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne (L ^ k * (L * N')) (by rw [← hn, h0, zero_mul])
  exact weakenedDiracPrimitive_congr_of_cubeSites γ w ρ (torusCast _) L ℓ₁
    (torusBlockIndex (L ^ k) (L * N')) M Γ (torusBlockIndex L N') hn hsc hR a b
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ M Γ _ _ _ h)
    (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ M Γ _ _ _ h)
    (fun _ _ h ↦ cubeIndex_eq_of_block_eq hk
      (AbelianGauge.isTorusBlocks_torusBlockIndex_comp (L ^ k) L N') h)
    (fun y μ hy ↦ by simp only [expLinkC, hA y μ (by rwa [torusCast_single] at hy)])
    (fun v hv ↦ expPhaseC_nestedPhaseMap_congr_of_cubeIndex hL (dvd_of_mul_left_dvd hk) q
      (fun y μ hy ↦ hA y μ (Or.inl hy)) v hv)
    (fun e' y he hy ↦ expPhaseC_coarseTransportMap_congr_of_cubeIndex hk q
      (fun y μ hy ↦ hA y μ (Or.inl hy)) e' y he hy) hdvd hodd

end SourceRows

/-- **A pair column of an evaluation matrix reads the pair row of the quotient and the rows at
its sites** (home: `DensityIdentity`, after `evalMatrix_apply_congr`). -/
theorem evalMatrix_apply_inr_congr {V C Q : Type*} [Fintype C] {H H' : Matrix C V ℂ}
    {δ δ' : Matrix Q C ℂ} {q : Q} (hδ : δ q = δ' q) (h : ∀ x, δ q x ≠ 0 → H x = H' x) (v : V) :
    evalMatrix H δ v (Sum.inr q) = evalMatrix H' δ' v (Sum.inr q) := by
  rw [evalMatrix_apply_inr, evalMatrix_apply_inr, ← hδ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hq : δ q x = 0
  · rw [hq, zero_mul, zero_mul]
  · rw [h x hq]

end AffineSignedPerm

namespace AbelianGauge.Extraction

open ExteriorAlgebra AffineSignedPerm

section Substitution

variable {N sc : ℕ} {s B₁ : Type*} [NeZero N] [Fintype s] [Fintype B₁]

omit [NeZero N] [Fintype s] [Fintype B₁] in
/-- The substitution matrix of the local substitution reads only the rows of its unit labels. -/
theorem substRows_substitutionRows_congr [DecidableEq (FirstLeg N sc s B₁)]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (U : Finset (B₁ × s))
    {T₁ T₂ T₁' T₂' : Matrix (B₁ × s) (ChamberSite N × s) ℂ} (h₁ : ∀ a ∈ U, T₁ a = T₁' a)
    (h₂ : ∀ a ∈ U, T₂ a = T₂' a) :
    substRows (U.map Function.Embedding.inl) (substitutionRows (sc := sc) p T₁ T₂) =
      substRows (U.map Function.Embedding.inl) (substitutionRows p T₁' T₂') := by
  ext k j
  simp only [substRows, Matrix.of_apply]
  split_ifs with hj
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hj
    simp only [substitutionRows, Matrix.of_apply, Function.Embedding.inl_apply, Sum.elim_inl,
      h₁ a ha, h₂ a ha]
  · rfl

/-- **The local substitution reads only the rows of its unit labels** (home: `LocalSubstitution`,
after `localSubstitutionMap`). -/
theorem localSubstitutionMap_congr [DecidableEq (FirstLeg N sc s B₁)]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (U : Finset (B₁ × s))
    {T₁ T₂ T₁b T₂b T₁' T₂' T₁b' T₂b' : Matrix (B₁ × s) (ChamberSite N × s) ℂ}
    (h₁ : ∀ a ∈ U, T₁ a = T₁' a) (h₂ : ∀ a ∈ U, T₂ a = T₂' a) (h₁b : ∀ a ∈ U, T₁b a = T₁b' a)
    (h₂b : ∀ a ∈ U, T₂b a = T₂b' a) :
    localSubstitutionMap (sc := sc) p U T₁ T₂ T₁b T₂b =
      localSubstitutionMap p U T₁' T₂' T₁b' T₂b' := by
  unfold localSubstitutionMap
  rw [substRows_substitutionRows_congr p U h₁ h₂, substRows_substitutionRows_congr p U h₁b h₂b]

end Substitution

section Reconstruction

open EuclideanSpace LatticeGauge ZMod

/-- **`sub_{Y,B}` reads the connection only on the links with an end in `Y`** (the
`sub_{Y,B}` part of the connection clause of [NL1, prop:rgnl-finite-locality], QED3.tex:11587
at 31a47c5: "its coefficients depend on `A, 𝒞` only on bonds meeting `Y`"): the rows of the unit
labels over `Y` read the link field under the bonds of their sites (`reconstructionInC_row_congr`)
and the nested phases of their sites, which read the links based in their blocks
(`nestedPhase_congr_of_block`, `torusCoarse_torusCast_of_blockIndex_eq`); the barred rows likewise
at `-A` (`barRow_row_congr`). -/
theorem reconstructionSubstitutionMap_congr {L k N' sc : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
    (w : Fin (2 + 2) → ℝ) (ρ : ℝ)
    [DecidableEq (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))] (C C' : Matrix s s ℂ)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b μ h q : ℝ)
    {A A' : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ}
    (hA : ∀ x ν, (x ∈ Y ∨ x + Pi.single ν 1 ∈ Y) → A (linkEquiv (x, ν)) = A' (linkEquiv (x, ν))) :
    reconstructionSubstitutionMap (torusCast _) γ w ρ (sc := sc) C C' Y b μ h q A =
      reconstructionSubstitutionMap (torusCast _) γ w ρ C C' Y b μ h q A' := by
  have hA' : ∀ x ν, (x ∈ Y ∨ x + Pi.single ν 1 ∈ Y) →
      (-A) (linkEquiv (x, ν)) = (-A') (linkEquiv (x, ν)) := fun x ν hx ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, hA x ν hx]
  have hz : ∀ {A A' : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ},
      (∀ x ν, (x ∈ Y ∨ x + Pi.single ν 1 ∈ Y) → A (linkEquiv (x, ν)) = A' (linkEquiv (x, ν))) →
      ∀ a ∈ unitLabelsOver (L := L) (k := k) (s := s) Y,
      ∀ v : (Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1)),
        torusCoarse (L ^ k) N' v.1 = a.1 →
          expLinkC q A (bondLink (torusCast _) v) = expLinkC q A' (bondLink (torusCast _) v) := by
    intro A A' hA a ha v hv
    have hY : v.1 ∈ Y := (Finset.mem_filter.1 ha).2 v.1 hv
    unfold bondLink expLinkC
    split_ifs
    · rw [hA v.1 (v.2.right 0) (Or.inl hY)]
    · rw [hA (v.1 - torusCast _ (Pi.single (v.2.right 0) 1)) (v.2.right 0)
        (Or.inr (by rwa [torusCast_single, sub_add_cancel]))]
  have hψ : ∀ {A A' : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ},
      (∀ x ν, (x ∈ Y ∨ x + Pi.single ν 1 ∈ Y) → A (linkEquiv (x, ν)) = A' (linkEquiv (x, ν))) →
      ∀ a ∈ unitLabelsOver (L := L) (k := k) (s := s) Y, ∀ c, torusCoarse (L ^ k) N' c = a.1 →
        nestedPhase (torusCast _) q A c = nestedPhase (torusCast _) q A' c := by
    intro A A' hA a ha c hc
    refine nestedPhase_congr_of_block _ hL q c fun z ν hz' ↦ hA _ ν (Or.inl ?_)
    exact (Finset.mem_filter.1 ha).2 _ ((torusCoarse_torusCast_of_blockIndex_eq hz').trans hc)
  unfold reconstructionSubstitutionMap
  refine localSubstitutionMap_congr _ _ (fun a ha ↦ funext fun j ↦ ?_)
    (fun a ha ↦ funext fun j ↦ ?_) (fun a ha ↦ funext fun j ↦ ?_) (fun a ha ↦ funext fun j ↦ ?_)
  · exact reconstructionInC_row_congr _ γ w ρ _ Y _ b μ a.1 (hz hA a ha) (hψ hA a ha) a.2 j
  · exact reconstructionOutC_row_congr _ γ w ρ _ Y _ b h a.1 (hψ hA a ha) a.2 j
  · exact barRow_row_congr C C' a.1 (fun σ j ↦ reconstructionInC_row_congr _ γ w ρ _ Y _ b μ a.1
      (hz hA' a ha) (hψ hA' a ha) σ j) a.2 j
  · exact barRow_row_congr C C' a.1 (fun σ j ↦ reconstructionOutC_row_congr _ γ w ρ _ Y _ b h a.1
      (hψ hA' a ha) σ j) a.2 j

end Reconstruction

section PairRows

/-- **The transport of an admissible pair reads only the bonds meeting the polymer** (home:
`ActivityLegs`, after `HolderPair.IsAdmissible.mono`; NLM1 prop:rgnl-finite-locality,
QED3.tex:11657–11659 at 31a47c5: "Its transport depends only on bonds contained in `X`, or the one
type-`3` bond meeting `X`"): the links of the six paths of an admissible pair lie over `X`; for a
bond `(x, x^{(3)})` of type `3` (`torusDist ≤ 1`) a path has at most one link, which joins the two
photon sites (`mem_pathLinks_of_length_le_one`), one of which lies over `X`. -/
theorem pairTransport_congr_of_isAdmissible {N sc K : ℕ} [NeZero N]
    {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {X : Finset (Fin 3 → ZMod K)} {r : HolderPair N sc} (hr : r.IsAdmissible p sc K X) (q : ℝ)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod N) (Fin 3), (cubeIndex sc K l.site ∈ X ∨
      cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X) → B₁ l = B₂ l) :
    pairTransport q B₁ r.1.1.1 r.1.2.1 = pairTransport q B₂ r.1.1.1 r.1.2.1 := by
  suffices h : ∀ w ∈ contourFamily (torusOffset r.1.1.1 r.1.2.1),
      ∀ l ∈ pathLinks (Pi.single · (1 : ZMod N)) r.1.1.1 w, B₁ l = B₂ l by
    rw [pairTransport, pairTransport, LinearMap.complexExtend_apply,
      LinearMap.complexExtend_apply,
      contourSumₗ_congr (Pi.single · (1 : ZMod N)) r.1.1.1 (torusOffset r.1.1.1 r.1.2.1)
        (A := fun l ↦ (B₁ l).re) (A' := fun l ↦ (B₂ l).re) fun w hw l hl ↦ by
          simp only [h w hw l hl],
      contourSumₗ_congr (Pi.single · (1 : ZMod N)) r.1.1.1 (torusOffset r.1.1.1 r.1.2.1)
        (A := fun l ↦ (B₁ l).im) (A' := fun l ↦ (B₂ l).im) fun w hw l hl ↦ by
          simp only [h w hw l hl]]
  rcases hr with ⟨-, -, h₃⟩ | ⟨h3, h₁⟩
  · exact fun w hw l hl ↦ hB l (Or.inl (h₃ w hw l hl).1)
  intro w hw l hl
  have hd : torusDist r.1.1.1 r.1.2.1 ≤ 1 := by
    rw [h3]; exact torusDist_chamberNeighbor_last_le hp r.1.1
  have hlen : w.length ≤ 1 := by
    rw [length_of_mem_contourFamily hw]
    exact_mod_cast (cast_sum_natAbs_torusOffset r.1.1.1 r.1.2.1).trans_le hd
  have hend : pathEnd (Pi.single · (1 : ZMod N)) r.1.1.1 w = r.1.2.1 := by
    rw [pathEnd_of_mem_contourFamily hw]
    have h1 := pathEnd_axialWord_torusOffset (N := N) r.1.1.1 r.1.2.1
    rwa [pathEnd_axialWord_toList] at h1
  refine hB l ?_
  rcases mem_pathLinks_of_length_le_one hlen hl with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hend] at ht
    change l.site + Pi.single l.dir 1 = _ at ht
    rcases h₁ with h₁ | h₁
    · exact Or.inl (by rw [hs]; exact h₁)
    · exact Or.inr (by rw [ht]; exact h₁)
  · rw [hend] at hs
    change l.site + Pi.single l.dir 1 = _ at ht
    rcases h₁ with h₁ | h₁
    · exact Or.inr (by rw [ht]; exact h₁)
    · exact Or.inl (by rw [hs]; exact h₁)

/-- **A column of an evaluation matrix at a leg admissible for `X` reads the connection only on
the bonds meeting `X`** (the Hölder rows of NLM1 prop:rgnl-finite-locality, QED3.tex:11657–11661 at
31a47c5: "The Hölder row has only the two columns `x, x'` and the entire transport coefficient"): at
an ordinary leg the column is the row of `H` there; at an admissible pair it combines the transport
(`pairTransport_congr_of_isAdmissible`) and the rows at its two sites. The rows read are those at
sites attached to `X` (`cubeNeighbours_inter_nonempty_of_isActivityLeg`). -/
theorem evalMatrix_holderQuotient_apply_congr_of_isActivityLeg {N sc K : ℕ} [NeZero N]
    {s V : Type*} [DecidableEq s] [Fintype s] {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hNK : sc * K = N) (hsc : 2 ≤ sc)
    {X : Finset (Fin 3 → ZMod K)} {ξ : ActivityLeg N sc s} (hξ : IsActivityLeg p sc K X ξ)
    {H H' : Matrix (ChamberSite N × s) V ℂ}
    (hH : ∀ x : ChamberSite N × s,
      (∀ c, cosCubePartition sc c x.1.1 ≠ 0 → (cubeNeighbours c ∩ X).Nonempty) → H x = H' x)
    (D : HolderPair N sc → ℝ) (q : ℝ) {B₁ B₂ : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod N) (Fin 3), (cubeIndex sc K l.site ∈ X ∨
      cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X) → B₁ l = B₂ l) (v : V) :
    evalMatrix H (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2) D
        (fun x ↦ pairTransport q B₁ x.1.1.1 x.1.2.1)) v ξ =
      evalMatrix H' (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2) D
        (fun x ↦ pairTransport q B₂ x.1.1.1 x.1.2.1)) v ξ := by
  rcases ξ with ⟨x, σ⟩ | ⟨r, σ⟩
  · rw [evalMatrix_apply_inl, evalMatrix_apply_inl,
      hH (x, σ) fun c hc ↦ cubeNeighbours_inter_nonempty_of_isActivityLeg hp hNK hsc hξ
        (Or.inl ⟨σ, rfl⟩) hc]
  · have hr : r.IsAdmissible p sc K X := hξ
    refine evalMatrix_apply_inr_congr (funext fun x ↦ ?_) (fun x hx ↦ hH x fun c hc ↦
      cubeNeighbours_inter_nonempty_of_isActivityLeg hp hNK hsc hξ
        (Or.inr ⟨r, σ, rfl, Matrix.holderQuotient_apply_ne_zero hx⟩) hc) v
    simp only [Matrix.holderQuotient, of_apply, pairTransport_congr_of_isAdmissible hp hr q hB]

end PairRows

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction AffineSignedPerm EuclideanSpace ZMod ExteriorAlgebra

section SourceFluctuation

variable {L k N' K sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The columns of `W_k^#` at the legs admissible for `Y` read the connection only on the bonds
meeting `Y`, at the source data** (NLM1 prop:rgnl-finite-locality, QED3.tex:11657–11661 at
31a47c5: "the preceding row argument applies to every row used in `J_k^#` and `W_k^#`"):
`evalMatrix_holderQuotient_apply_congr_of_isActivityLeg` with the rows of `H_k Γ_k`
(`weakenedMeanField_mul_weakenedCovariance_apply_congr_of_bonds`). -/
theorem weakenedFluctuationField_apply_congr_of_bonds (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {s'' : (Fin 3 → ZMod K) → ℂ}
    {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ → s'' c₁ ≠ 0 →
      c₁ ∈ Y)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁ l = B₂ l)
    (e : (Fin 3 → ZMod (L * N')) × s)
    {ξ : ActivityLeg (L ^ k * (L * N')) sc s} (hξ : IsActivityLeg (torusCast _) sc K Y ξ)
    (c' : ℝ) :
    weakenedFluctuationField (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ c' B₁ s'' e (Sum.inr ξ) =
      weakenedFluctuationField (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ c' B₂ s'' e (Sum.inr ξ) := by
  have hp : ∀ μ : Fin 3, torusCast (L ^ k * (L * N')) (Pi.single μ 1) = Pi.single μ 1 :=
    torusCast_single _
  have h2 : 2 ≤ sc :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne (L * L ^ k)))) hR
  have hA : ∀ y μ, (cubeIndex sc K y ∈ Y ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ Y) →
      B₁ (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) =
        B₂ (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) := fun y μ hy ↦ by
    rw [LatticeLink.equivCubicalCell_symm_linkEquiv]; exact hB ⟨y, μ⟩ hy
  simp only [weakenedFluctuationField, fromCols_apply_inr]
  exact evalMatrix_holderQuotient_apply_congr_of_isActivityLeg hp hn h2 hξ
    (fun x hx ↦ funext fun e' ↦
      weakenedMeanField_mul_weakenedCovariance_apply_congr_of_bonds γ w ρ ℓ₁
        (m + ρ / 2 * ∑ i, w i) Γ q hL hn hR hk hdvd hodd a b' c' hY
        (A₁ := fun c ↦ B₁ (LatticeLink.equivCubicalCell.symm c))
        (A₂ := fun c ↦ B₂ (LatticeLink.equivCubicalCell.symm c)) hA hx e') _ q hB e

/-- **The columns of `W̄_k^#` at the legs admissible for `Y` read the connection only on the bonds
meeting `Y`, at the source data** (NLM1 prop:rgnl-finite-locality, QED3.tex:11657–11661 at
31a47c5): `evalMatrix_holderQuotient_apply_congr_of_isActivityLeg` with the rows of `H̄_k`
(`barWeakenedMeanField_apply_congr_of_bonds`) and the transports of `-B`. -/
theorem barWeakenedFluctuationField_apply_congr_of_bonds (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {s'' : (Fin 3 → ZMod K) → ℂ}
    {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ → s'' c₁ ≠ 0 →
      c₁ ∈ Y)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁ l = B₂ l)
    (e : (Fin 3 → ZMod (L * N')) × s)
    {ξ : ActivityLeg (L ^ k * (L * N')) sc s} (hξ : IsActivityLeg (torusCast _) sc K Y ξ)
    (V V' : Matrix s s ℂ) :
    barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ V V' B₁ s'' e (Sum.inr ξ) =
      barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ V V' B₂ s'' e (Sum.inr ξ) := by
  have hp : ∀ μ : Fin 3, torusCast (L ^ k * (L * N')) (Pi.single μ 1) = Pi.single μ 1 :=
    torusCast_single _
  have h2 : 2 ≤ sc :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne (L * L ^ k)))) hR
  have hA : ∀ y μ, (cubeIndex sc K y ∈ Y ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ Y) →
      B₁ (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) =
        B₂ (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) := fun y μ hy ↦ by
    rw [LatticeLink.equivCubicalCell_symm_linkEquiv]; exact hB ⟨y, μ⟩ hy
  simp only [barWeakenedFluctuationField, fromCols_apply_inr]
  exact evalMatrix_holderQuotient_apply_congr_of_isActivityLeg hp hn h2 hξ
    (fun x hx ↦ funext fun e' ↦
      barWeakenedMeanField_apply_congr_of_bonds γ w ρ ℓ₁ (m + ρ / 2 * ∑ i, w i) Γ q hL
        hn hR hk hdvd hodd a b' V V' hY
        (A₁ := fun c ↦ B₁ (LatticeLink.equivCubicalCell.symm c))
        (A₂ := fun c ↦ B₂ (LatticeLink.equivCubicalCell.symm c)) hA hx e') _ q
      (B₁ := -B₁) (B₂ := -B₂) (fun l hl ↦ by rw [Pi.neg_apply, Pi.neg_apply, hB l hl]) e

/-- **The rows of `J_k^#` at the legs admissible for `Y` read the connections only on the bonds
meeting `Y`, at the source data** (NLM1 prop:rgnl-finite-locality, QED3.tex:11657–11661 at
31a47c5: "the preceding row argument applies to every row used in `J_k^#`"): the row of
`J_k^#(B', B)` at a leg is the difference of the columns there of the evaluations at `B'` and `B`
(`evalMatrix_holderQuotient_apply_congr_of_isActivityLeg`, rows of `H_k` by
`weakenedMeanField_apply_congr_of_bonds`). -/
theorem weakenedSharpShift_apply_congr_of_bonds (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {s'' : (Fin 3 → ZMod K) → ℂ}
    {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ → s'' c₁ ≠ 0 →
      c₁ ∈ Y)
    {B₁' B₂' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB' : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁' l = B₂' l)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁ l = B₂ l)
    {ξ : ActivityLeg (L ^ k * (L * N')) sc s} (hξ : IsActivityLeg (torusCast _) sc K Y ξ)
    (j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) :
    weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ B₁' B₁ s'' (Sum.inr ξ) j =
      weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ B₂' B₂ s'' (Sum.inr ξ) j := by
  have hp : ∀ μ : Fin 3, torusCast (L ^ k * (L * N')) (Pi.single μ 1) = Pi.single μ 1 :=
    torusCast_single _
  have h2 : 2 ≤ sc :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne (L * L ^ k)))) hR
  have hA' : ∀ y μ, (cubeIndex sc K y ∈ Y ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ Y) →
      B₁' (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) =
        B₂' (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) := fun y μ hy ↦ by
    rw [LatticeLink.equivCubicalCell_symm_linkEquiv]; exact hB' ⟨y, μ⟩ hy
  have hA : ∀ y μ, (cubeIndex sc K y ∈ Y ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ Y) →
      B₁ (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) =
        B₂ (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) := fun y μ hy ↦ by
    rw [LatticeLink.equivCubicalCell_symm_linkEquiv]; exact hB ⟨y, μ⟩ hy
  rcases j with e | j
  · simp only [weakenedSharpShift, fromBlocks_apply₂₁, transpose_apply, Matrix.sub_apply]
    rw [evalMatrix_holderQuotient_apply_congr_of_isActivityLeg hp hn h2 hξ
      (fun x hx ↦ funext fun e' ↦
      weakenedMeanField_apply_congr_of_bonds γ w ρ ℓ₁ (m + ρ / 2 * ∑ i, w i) Γ q hL hn
        hR hk hdvd hodd a b' hY
        (A₁ := fun c ↦ B₁' (LatticeLink.equivCubicalCell.symm c))
        (A₂ := fun c ↦ B₂' (LatticeLink.equivCubicalCell.symm c)) hA' hx e') _ q hB' e,
      evalMatrix_holderQuotient_apply_congr_of_isActivityLeg hp hn h2 hξ
      (fun x hx ↦ funext fun e' ↦
      weakenedMeanField_apply_congr_of_bonds γ w ρ ℓ₁ (m + ρ / 2 * ∑ i, w i) Γ q hL hn
        hR hk hdvd hodd a b' hY
        (A₁ := fun c ↦ B₁ (LatticeLink.equivCubicalCell.symm c))
        (A₂ := fun c ↦ B₂ (LatticeLink.equivCubicalCell.symm c)) hA hx e') _ q hB e]
  · simp only [weakenedSharpShift, fromBlocks_apply₂₂, Matrix.zero_apply]

/-- **The rows of `J̄_k^#` at the legs admissible for `Y` read the connections only on the bonds
meeting `Y`, at the source data** (NLM1 prop:rgnl-finite-locality, QED3.tex:11657–11661 at
31a47c5): as `weakenedSharpShift_apply_congr_of_bonds`, with the rows of `H̄_k`
(`barWeakenedMeanField_apply_congr_of_bonds`) and the transports of `-B'`, `-B`. -/
theorem barWeakenedSharpShift_apply_congr_of_bonds (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {s'' : (Fin 3 → ZMod K) → ℂ}
    {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ → s'' c₁ ≠ 0 →
      c₁ ∈ Y)
    {B₁' B₂' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB' : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁' l = B₂' l)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁ l = B₂ l)
    {ξ : ActivityLeg (L ^ k * (L * N')) sc s} (hξ : IsActivityLeg (torusCast _) sc K Y ξ)
    (V V' : Matrix s s ℂ) (j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) :
    barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ V V' B₁' B₁ s'' (Sum.inr ξ) j =
      barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ V V' B₂' B₂ s'' (Sum.inr ξ) j := by
  have hp : ∀ μ : Fin 3, torusCast (L ^ k * (L * N')) (Pi.single μ 1) = Pi.single μ 1 :=
    torusCast_single _
  have h2 : 2 ≤ sc :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne (L * L ^ k)))) hR
  have hA' : ∀ y μ, (cubeIndex sc K y ∈ Y ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ Y) →
      B₁' (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) =
        B₂' (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) := fun y μ hy ↦ by
    rw [LatticeLink.equivCubicalCell_symm_linkEquiv]; exact hB' ⟨y, μ⟩ hy
  have hA : ∀ y μ, (cubeIndex sc K y ∈ Y ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ Y) →
      B₁ (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) =
        B₂ (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) := fun y μ hy ↦ by
    rw [LatticeLink.equivCubicalCell_symm_linkEquiv]; exact hB ⟨y, μ⟩ hy
  rcases j with e | j
  · simp only [barWeakenedSharpShift, fromBlocks_apply₂₁, transpose_apply, Matrix.sub_apply]
    rw [evalMatrix_holderQuotient_apply_congr_of_isActivityLeg hp hn h2 hξ
      (fun x hx ↦ funext fun e' ↦
      barWeakenedMeanField_apply_congr_of_bonds γ w ρ ℓ₁ (m + ρ / 2 * ∑ i, w i) Γ q hL
        hn hR hk hdvd hodd a b' V V' hY
        (A₁ := fun c ↦ B₁' (LatticeLink.equivCubicalCell.symm c))
        (A₂ := fun c ↦ B₂' (LatticeLink.equivCubicalCell.symm c)) hA' hx e') _ q
      (B₁ := -B₁') (B₂ := -B₂') (fun l hl ↦ by rw [Pi.neg_apply, Pi.neg_apply, hB' l hl]) e,
      evalMatrix_holderQuotient_apply_congr_of_isActivityLeg hp hn h2 hξ
      (fun x hx ↦ funext fun e' ↦
      barWeakenedMeanField_apply_congr_of_bonds γ w ρ ℓ₁ (m + ρ / 2 * ∑ i, w i) Γ q hL
        hn hR hk hdvd hodd a b' V V' hY
        (A₁ := fun c ↦ B₁ (LatticeLink.equivCubicalCell.symm c))
        (A₂ := fun c ↦ B₂ (LatticeLink.equivCubicalCell.symm c)) hA hx e') _ q
      (B₁ := -B₁) (B₂ := -B₂) (fun l hl ↦ by rw [Pi.neg_apply, Pi.neg_apply, hB l hl]) e]
  · simp only [barWeakenedSharpShift, fromBlocks_apply₂₂, Matrix.zero_apply]

/-- **The `W_k^#` shift of an element with legs over `Y` reads the connection only on the bonds
meeting `Y`, at the source data** (NLM1 prop:rgnl-finite-locality, QED3.tex:11657–11661 at
31a47c5, the shift `ψ^# ↦ ψ^# + W_k^#` of eq:rgnl-finite-activity): on the subalgebra of the unit
labels and the legs admissible for `Y` (where the first activity lies,
`firstActivity_weakenedFirstFamily_mem_supportAlg_isActivityLeg`) the shift reads the columns of
`W_k^#`, `W̄_k^#` only there (`fluctuationShift_map_inr_congr_of_mem_supportAlg`,
`pairMap_congr_of_mem_supportSpan`): zero at the unit labels, and
`weakenedFluctuationField_apply_congr_of_bonds`, `barWeakenedFluctuationField_apply_congr_of_bonds`
at the admissible legs. -/
theorem fluctuationShift_weakenedFluctuationField_congr_of_bonds
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))]
    [LinearOrder ((Fin 3 → ZMod (L * N')) × s)] (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {s'' : (Fin 3 → ZMod K) → ℂ}
    {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ → s'' c₁ ≠ 0 →
      c₁ ∈ Y)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁ l = B₂ l) (c' : ℝ) (V V' : Matrix s s ℂ)
    {y : ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)}
    (hy : y ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K Y ξ})) :
    fluctuationShift (pairMap (weakenedFluctuationField (K := K) (sc := sc) γ w ρ (torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
          (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
          q a b' α ℓ₁ c' B₁ s'')
        (barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
          (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
          q a b' α ℓ₁ V V' B₁ s''))
      (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N')) × s) ×ₗ Fin 2 → ℂ) _) y) =
    fluctuationShift (pairMap (weakenedFluctuationField (K := K) (sc := sc) γ w ρ (torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
          (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
          q a b' α ℓ₁ c' B₂ s'')
        (barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
          (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
          q a b' α ℓ₁ V V' B₂ s''))
      (ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N')) × s) ×ₗ Fin 2 → ℂ) _) y) := by
  refine fluctuationShift_map_inr_congr_of_mem_supportAlg
    (fun v hv ↦ pairMap_congr_of_mem_supportSpan ?_ ?_ hv) hy
  · rintro j (⟨u, rfl⟩ | ⟨ξ, hξ, rfl⟩) i
    · simp only [weakenedFluctuationField, fromCols_apply_inl, Matrix.zero_apply]
    · exact weakenedFluctuationField_apply_congr_of_bonds γ w ρ m Γ q a b' α ℓ₁ hL hn hR hk hdvd
        hodd hY hB i hξ c'
  · rintro j (⟨u, rfl⟩ | ⟨ξ, hξ, rfl⟩) i
    · simp only [barWeakenedFluctuationField, fromCols_apply_inl, Matrix.zero_apply]
    · exact barWeakenedFluctuationField_apply_congr_of_bonds γ w ρ m Γ q a b' α ℓ₁ hL hn hR hk
        hdvd hodd hY hB i hξ V V'

/-- **The real gauge intertwines the `J_k^#` shifts** (home: `WeakenedFluctuationGauge`, after
`barWeakenedSharpShift_sub_gradient`; the `G₂`, `G₃` step of
`map_gaugeSubst_weakenedFirstFamily_sub_gradient`): `G_Λ ∘ shift_{J^#(B' - ∇Λ, B - ∇Λ)} =
shift_{J^#(B', B)} ∘ G_Λ` (`pairMap_diagonal_comp_pairMap_shiftRows`,
`weakenedSharpShift_sub_gradient`, `barWeakenedSharpShift_sub_gradient`). -/
theorem map_gaugeSubst_map_pairMap_shiftRows_weakenedSharpShift_sub_gradient
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))] (V V' : Matrix s s ℂ)
    (B' B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (Λ : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (x : ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite k (ofLex g).1) Λ)
      (ExteriorAlgebra.map (pairMap (shiftRows activityLegSet
          (weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ (B' - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s''))
        (shiftRows activityLegSet
          (barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ V V' (B' - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
            (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s''))) x) =
      ExteriorAlgebra.map (pairMap (shiftRows activityLegSet
          (weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ B' B s''))
        (shiftRows activityLegSet
          (barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ V V' B' B s'')))
        (ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
          (fun g ↦ firstLegSite k (ofLex g).1) Λ) x) := by
  have hφ : ∀ j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')),
      (Circle.exp (q * Λ (firstLegSite k j)) : ℂ) ≠ 0 := fun _ ↦ Circle.coe_ne_zero _
  rw [gaugeSubst_barSign_eq_pairMap, ← AlgHom.comp_apply, map_comp_map,
    pairMap_diagonal_comp_pairMap_shiftRows hφ _ (fun j j' ↦ ?_) (fun j j' ↦ ?_), ← map_comp_map,
    AlgHom.comp_apply]
  · rw [coe_circleExp_firstLegSite, coe_circleExp_firstLegSite]
    exact weakenedSharpShift_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ B Λ s'' B' j j'
  · rw [coe_circleExp_firstLegSite, coe_circleExp_firstLegSite]
    exact barWeakenedSharpShift_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ B Λ s'' V V' B' j j'

/-- **The real gauge carries the `M_k` form at `B - ∇Λ` to that at `B`** (home:
`WeakenedFluctuationGauge`, after `weakenedDiracCell_sub_gradient`; the `G₁` step of
`map_gaugeSubst_weakenedFirstFamily_sub_gradient`, QED3.tex:12348–12349 at 31a47c5: "the
bilinear with kernel `M_k` ... gauge invariant"). -/
theorem map_gaugeSubst_gaussianForm_weakenedDiracCell_sub_gradient
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))]
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (Λ : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ) (X : Finset (Fin 3 → ZMod K)) :
    ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite (sc := sc) k (ofLex g).1) Λ)
      (gaussianForm (fromBlocks (weakenedDiracCell (sc := sc) γ w ρ (torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
          (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q
          a b' ℓ₁ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) X) 0 0 0 :
        Matrix (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))
          (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) ℂ)) =
      gaussianForm (fromBlocks (weakenedDiracCell (sc := sc) γ w ρ (torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
          (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q
          a b' ℓ₁ B X) 0 0 0 :
        Matrix (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))
          (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) ℂ) := by
  have hφ : ∀ j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')),
      (Circle.exp (q * Λ (firstLegSite k j)) : ℂ) ≠ 0 := fun _ ↦ Circle.coe_ne_zero _
  have hcell := weakenedDiracCell_sub_gradient (sc := sc) k γ w ρ m Γ q a b' ℓ₁ B Λ X
  rw [gaugeSubst_barSign_eq_pairMap]
  refine map_pairMap_diagonal_gaussianForm_of_apply_eq hφ fun i j ↦ ?_
  rcases i with e' | g <;> rcases j with e | g' <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, zero_mul, hcell, mul_diagonal, diagonal_mul,
      Circle.exp_neg, Circle.coe_inv]
  rfl

/-- **The `J_k^#` shift of an element with legs admissible for `Y` reads the connections only on
the bonds meeting `Y`, at the source data** (NLM1 prop:rgnl-finite-locality, QED3.tex:11657–11661
at 31a47c5; the shift `ψ^# ↦ ψ^# + J_k^# Ψ` of `G₂`, `G₃`): on the subalgebra of the unit labels
and the legs admissible for `Y` the shift reads the columns of `shiftRows` only there
(`map_congr_of_mem_supportAlg`, `pairMap_congr_of_mem_supportSpan`): identity columns at the unit
labels, and the rows of `J_k^#`, `J̄_k^#` at the admissible legs
(`weakenedSharpShift_apply_congr_of_bonds`, `barWeakenedSharpShift_apply_congr_of_bonds`). -/
theorem map_pairMap_shiftRows_weakenedSharpShift_congr_of_bonds
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))] (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {s'' : (Fin 3 → ZMod K) → ℂ}
    {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ → s'' c₁ ≠ 0 →
      c₁ ∈ Y)
    {B₁' B₂' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB' : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁' l = B₂' l)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁ l = B₂ l) (V V' : Matrix s s ℂ)
    {x : ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K Y ξ})) :
    ExteriorAlgebra.map (pairMap (shiftRows activityLegSet
          (weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ B₁' B₁ s''))
        (shiftRows activityLegSet
          (barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ V V' B₁' B₁ s''))) x =
      ExteriorAlgebra.map (pairMap (shiftRows activityLegSet
          (weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ B₂' B₂ s''))
        (shiftRows activityLegSet
          (barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ V V' B₂' B₂ s''))) x := by
  refine map_congr_of_mem_supportAlg (fun v hv ↦ pairMap_congr_of_mem_supportSpan ?_ ?_ hv) hx
  · rintro j (⟨u, rfl⟩ | ⟨ξ, hξ, rfl⟩) i
    · have hu : (Sum.inl u : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) ∉
          activityLegSet := by simp [activityLegSet]
      simp only [shiftRows, Matrix.of_apply, hu, ↓reduceIte]
    · simp only [shiftRows, Matrix.of_apply,
        weakenedSharpShift_apply_congr_of_bonds γ w ρ m Γ q a b' α ℓ₁ hL hn hR hk hdvd hodd hY
          hB' hB hξ i]
  · rintro j (⟨u, rfl⟩ | ⟨ξ, hξ, rfl⟩) i
    · have hu : (Sum.inl u : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) ∉
          activityLegSet := by simp [activityLegSet]
      simp only [shiftRows, Matrix.of_apply, hu, ↓reduceIte]
    · simp only [shiftRows, Matrix.of_apply,
        barWeakenedSharpShift_apply_congr_of_bonds γ w ρ m Γ q a b' α ℓ₁ hL hn hR hk hdvd hodd hY
          hB' hB hξ V V' i]

/-- **The first families at a gauge on the bonds meeting `Y`** (reduction of the gauge invariance
of `G₁`, `G₂`, `G₃` in the proof of `eq:rgnl-gauge-symmetry`, QED3.tex:12321–12351 at 31a47c5, to
the chamber data at the source phases, NOT the source statement: "in a summand assigned to `Y`,
all parameters outside `Y` vanish ... `B¹` may be replaced by `B - dΛ` in every row used in that
summand"): for `X ⊆ Y`, parameters `σ` whose fermion part vanishes outside `Y`, and connection
pairs with `A¹ = A - ∇λ`, `𝒞¹ = 𝒞 - ∇λ'` on the bonds meeting `Y` and on `near X`, the real gauge
`G_{λ+λ'}` carries `Gᵢ(σ, X)` at `(A¹, 𝒞¹)` to its value at `(A, 𝒞)`. The cells `M_k(X)` and the
rows of `J_k^#`, `J̄_k^#` at the legs of `𝓔(X)`, `y(X)` (admissible for `Y`: `hEs`, `hys`) read
`B¹` only on the bonds meeting `Y` (`weakenedDiracPrimitive_congr_of_bonds`,
`map_pairMap_shiftRows_weakenedSharpShift_congr_of_bonds`), so they are those of `B - ∇Λ`; `𝓔`
enters only through its own gauge clause `hE` at the gauge `(λ, λ')` of the statement and the four
actual pairs of its domain (at `λ = λ' = 0` it is the connection locality of `𝓔`; no global
shift); `y(X)` is gauge invariant (`hy`). -/
theorem map_gaugeSubst_weakenedFirstFamily_of_bonds
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))] {K' : ℕ}
    (hL : Odd L) (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc)
    (hk : L * L ^ k ∣ sc) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    {near : Finset (Fin 3 → ZMod K) → Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3))}
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ))}
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)}
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))
    {X Y : Finset (Fin 3 → ZMod K)} (hXY : X ⊆ Y)
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hσ : ∀ c, σ (.inr c) ≠ 0 → c ∈ Y)
    (A Cc A₁ C₁ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (lam lam' : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ)
    (hE : ∀ X', ∀ p ∈ dom, ∀ p₁ ∈ dom,
      (∀ l ∈ near X', p₁.1 l = p.1 l - (gradient (Pi.single · 1) lam l : ℂ)) →
      (∀ l ∈ near X', p₁.2 l = p.2 l - (gradient (Pi.single · 1) lam' l : ℂ)) →
      ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite k (ofLex g).1) (lam + lam')) (E X' p₁) = E X' p)
    (hA₁ : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        A₁ l = A l - (gradient (Pi.single · 1) lam l : ℂ))
    (hC₁ : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        C₁ l = Cc l - (gradient (Pi.single · 1) lam' l : ℂ))
    (hnA : ∀ l ∈ near X, A₁ l = A l - (gradient (Pi.single · 1) lam l : ℂ))
    (hnC : ∀ l ∈ near X, C₁ l = Cc l - (gradient (Pi.single · 1) lam' l : ℂ))
    (hEs : ∀ ζ, E X ζ ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K Y ξ}))
    (hys : y X ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K Y ξ}))
    (hy : ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (lam + lam')) (y X) = y X)
    (hd : (A, Cc) ∈ dom) (hd₁ : (A₁, C₁) ∈ dom) (hdZ : (A + Zf fun i ↦ σ (.inl i), Cc) ∈ dom)
    (hdZ₁ : (A₁ + Zf fun i ↦ σ (.inl i), C₁) ∈ dom) (i : Fin 3) :
    ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite k (ofLex g).1) (lam + lam'))
      (weakenedFirstFamily (sc := sc) γ w ρ (torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m
        Γ (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' α ℓ₁ V V' Zf A₁ C₁
        E y i X σ) =
      weakenedFirstFamily (sc := sc) γ w ρ (torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m
        Γ (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' α ℓ₁ V V' Zf A Cc
        E y i X σ := by
  have hg : ∀ l, (gradient (Pi.single · 1) (lam + lam') l : ℂ) =
      (gradient (Pi.single · 1) lam l : ℂ) + (gradient (Pi.single · 1) lam' l : ℂ) := fun l ↦ by
    rw [map_add, Pi.add_apply, Complex.ofReal_add]
  have hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        (A₁ + C₁) l = (A + Cc - fun l ↦ (gradient (Pi.single · 1) (lam + lam') l : ℂ)) l :=
    fun l hl ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, hA₁ l hl, hC₁ l hl, hg]
      ring
  have hBZ : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        (A₁ + C₁ + Zf fun i ↦ σ (.inl i)) l = (A + Cc + Zf (fun i ↦ σ (.inl i)) -
          fun l ↦ (gradient (Pi.single · 1) (lam + lam') l : ℂ)) l :=
    fun l hl ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, hA₁ l hl, hC₁ l hl, hg]
      ring
  have hYσ : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ →
      σ (.inr c₁) ≠ 0 → c₁ ∈ Y := fun _ _ c₁ _ h ↦ hσ c₁ h
  have hM : ∀ {B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ},
      (∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
        (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
          B₁ l = B₂ l) →
      weakenedDiracCell (sc := sc) γ w ρ (torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' ℓ₁ B₁ X =
        weakenedDiracCell (sc := sc) γ w ρ (torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' ℓ₁ B₂ X := by
    intro B₁ B₂ hB₁₂
    have hA : ∀ y μ, (cubeIndex sc K y ∈ X ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ X) →
        B₁ (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) =
          B₂ (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) := fun y μ hy ↦ by
      rw [LatticeLink.equivCubicalCell_symm_linkEquiv]
      exact hB₁₂ ⟨y, μ⟩ (hy.imp (fun h ↦ hXY h) fun h ↦ hXY h)
    exact weakenedDiracPrimitive_congr_of_bonds γ w ρ ℓ₁ (m + ρ / 2 * ∑ i, w i) Γ q hL hn hR hk
      hdvd hodd a b' (A₁ := fun c ↦ B₁ (LatticeLink.equivCubicalCell.symm c))
      (A₂ := fun c ↦ B₂ (LatticeLink.equivCubicalCell.symm c)) hA
  have hEZ := hE X (A + Zf fun i ↦ σ (.inl i), Cc) hdZ _ hdZ₁
    (fun l hl ↦ by simp only [Pi.add_apply, hnA l hl]; ring) hnC
  have hE0 := hE X (A, Cc) hd _ hd₁ hnA hnC
  fin_cases i
  · simp only [weakenedFirstFamily, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [hM hB, hM hBZ, map_sub]
    exact congrArg₂ (· - ·)
      (map_gaugeSubst_gaussianForm_weakenedDiracCell_sub_gradient γ w ρ m Γ q a b' ℓ₁ (A + Cc)
        (lam + lam') X)
      (map_gaugeSubst_gaussianForm_weakenedDiracCell_sub_gradient γ w ρ m Γ q a b' ℓ₁
        (A + Cc + Zf fun i ↦ σ (.inl i)) (lam + lam') X)
  · simp only [weakenedFirstFamily, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [map_pairMap_shiftRows_weakenedSharpShift_congr_of_bonds γ w ρ m Γ q a b' α ℓ₁ hL hn hR
      hk hdvd hodd hYσ hBZ hB V V' (hEs _), map_sub,
      map_gaugeSubst_map_pairMap_shiftRows_weakenedSharpShift_sub_gradient γ w ρ m Γ q a b' α ℓ₁
        V V' (A + Cc + Zf fun i ↦ σ (.inl i)) (A + Cc) (lam + lam') (fun c ↦ σ (.inr c)), hEZ,
      hE0]
  · simp only [weakenedFirstFamily, Fin.reduceFinMk, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [map_pairMap_shiftRows_weakenedSharpShift_congr_of_bonds γ w ρ m Γ q a b' α ℓ₁ hL hn hR
      hk hdvd hodd hYσ hBZ hB V V' hys, map_sub,
      map_gaugeSubst_map_pairMap_shiftRows_weakenedSharpShift_sub_gradient γ w ρ m Γ q a b' α ℓ₁
        V V' (A + Cc + Zf fun i ↦ σ (.inl i)) (A + Cc) (lam + lam') (fun c ↦ σ (.inr c)), hy]

end SourceFluctuation

end AbelianGauge

namespace AbelianGauge

open Localization

section LocalFiniteActivity

variable {B ι ι₂ T E E' : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

/-- **Additive maps commute with the localized fluctuation activity of `Y` when they intertwine
its terms** (home: `ChamberChargeBalance`, after `map_finiteActivity`, its local form; NLM1 proof of
prop:rgnl-symmetries, QED3.tex:12321–12322 at 31a47c5: "in a summand assigned to `Y`, all
parameters outside `Y` vanish"): let `R` hold on the polymers `X` of the second localization with
a term reaching `Y`. If `φ` intertwines `sub X` there, carries the first families `Gᵢ` to `G'ᵢ`
at the vertices of the terms of `Loc Gᵢ (X)`, fixes the local terms `I(X) ↦ I'(X)`, and
intertwines the shifts at the vertices of the terms reaching `Y` on a set `S` containing
`E_{≤3}(X)` and `I(X)`, then `φ (F(Y)) = F'(Y)` (`localize_congr_of_vertex`). Only additivity of
`φ` is used (the localizations are integer combinations of values at the real vertices), so `φ`
may be antilinear, as the reality map `𝐊` of eq:rgnl-reality-symmetry (QED3.tex:12286–12288:
"The four actions are continuous ring automorphisms, linear except for `𝐊`"). -/
theorem map_finiteActivity_of_vertex {F' : Type*} [FunLike F' E E'] [AddMonoidHomClass F' E E']
    (φ : F') (𝒳 : Finset (Finset B))
    (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B)
    (sub : Finset B → E →ₗ[ℂ] E) (sub' : Finset B → E' →ₗ[ℂ] E')
    (G : T → Finset B → (ι → ℂ) → E) (G' : T → Finset B → (ι → ℂ) → E')
    (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂) (Y'₂ : Finset B → Finset ι₂ → Finset B)
    (shift : (ι₂ → ℂ) → E →ₗ[ℂ] E) (shift' : (ι₂ → ℂ) → E' →ₗ[ℂ] E') (I : Finset B → E)
    (I' : Finset B → E') (Y : Finset B) (R : Finset B → Prop) (S : Set E)
    (hR : ∀ X ∈ 𝒴, ∀ P ⊆ univ \ P₀₂ X, Y'₂ X P = Y → R X)
    (hsub : ∀ X, R X → ∀ x, φ (sub X x) = sub' X (φ x))
    (hG : ∀ X, R X → ∀ i, ∀ X' ∈ 𝒳, ∀ P ⊆ univ \ P₀ X', Y' X' P = X → ∀ t : ι → ℂ,
      (∀ j, t j = 0 ∨ t j = 1) → (∀ j, t j ≠ 0 → j ∈ P₀ X' ∪ P) → φ (G i X' t) = G' i X' t)
    (hS : ∀ X, R X → firstActivity 𝒳 P₀ Y' sub G X ∈ S ∧ I X ∈ S)
    (hshift : ∀ X ∈ 𝒴, ∀ P ⊆ univ \ P₀₂ X, Y'₂ X P = Y → ∀ t : ι₂ → ℂ,
      (∀ j, t j = 0 ∨ t j = 1) → (∀ j, t j ≠ 0 → j ∈ P₀₂ X ∪ P) → ∀ x ∈ S,
        φ (shift t x) = shift' t (φ x))
    (hI : ∀ X, R X → φ (I X) = I' X) :
    φ (finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y) =
      finiteActivity 𝒳 P₀ Y' sub' G' 𝒴 P₀₂ Y'₂ shift' I' Y := by
  have hE₃ : ∀ X, R X →
      φ (firstActivity 𝒳 P₀ Y' sub G X) = firstActivity 𝒳 P₀ Y' sub' G' X := by
    intro X hX
    simp only [firstActivity, map_sum, hsub X hX, map_localize φ]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _
      (localize_congr_of_vertex 𝒳 P₀ Y' X (hG X hX i))
  rw [finiteActivity, finiteActivity, map_localize φ]
  refine localize_congr_of_vertex 𝒴 P₀₂ Y'₂ Y fun X hX P hP hXP t ht ht' ↦ ?_
  have hRX := hR X hX P hP hXP
  simp only [secondFamily, map_add, map_sub,
    hshift X hX P hP hXP t ht ht' _ (hS X hRX).1, hshift X hX P hP hXP t ht ht' _ (hS X hRX).2,
    hE₃ X hRX, hI X hRX]

end LocalFiniteActivity

open Extraction AffineSignedPerm EuclideanSpace ZMod ExteriorAlgebra in
/-- **The localized fluctuation activity at a gauge on the bonds meeting `Y`** (reduction of the
gauge identity of `F` in the proof of `eq:rgnl-gauge-symmetry`, QED3.tex:12321–12354 at 31a47c5,
to the chamber activity at the source data `τ_k`, `ψ_L = e^{iqτB(z', z)}`, NOT the source
statement, which is about `E_k^#`): if `A¹ = A - ∇λ`, `𝒞¹ = 𝒞 - ∇λ'` on the bonds meeting `Y`
and on `near X` for every `X ⊆ Y`, the product `G^u × G` of the real gauges `G_{λ+λ'}` carries
`F(Y)` at `(A¹, 𝒞¹)` to `F(Y)` at `(A, 𝒞)`. Every term of `F(Y)` belongs to a polymer `X ⊆ Y`
at parameters vanishing outside `Y` (`map_finiteActivity_of_vertex`); there `sub_{X,B¹}`
(`reconstructionSubstitutionMap_congr`), the first families
(`map_gaugeSubst_weakenedFirstFamily_of_bonds`) and the `W_k^#` shift of elements with legs
admissible for `Y` (`fluctuationShift_weakenedFluctuationField_congr_of_bonds`; the legs by
`firstActivity_weakenedFirstFamily_mem_supportAlg_isActivityLeg`,
`localInteraction_mem_supportAlg_of_mem`) read `B¹` only on the bonds meeting `Y`, so the global
covariances at `B - ∇Λ` apply. `𝓔` enters only through its own gauge clause `hE` at the gauge
`(λ, λ')` of the statement and the actual pairs of its domain (`hd`, `hd₁`, `hdZ`, `hdZ₁`; no
global shift of the connections; at `λ = λ' = 0` `hE` is the connection locality of `𝓔`, and
this statement is `chamberFiniteActivity_congr_of_meets` in `ChamberScaledCorrectionLocality`),
with its legs over its polymer (`hEs`, the leg clause of `𝓔 ∈ K_k^x`); `y` is gauge invariant
with legs over its polymer (`hy`, `hys`). -/
theorem map_prodMap_gaugeSubst_chamberFiniteActivity_of_bonds {L k N' K K' sc : ℕ} [NeZero L]
    [NeZero N'] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (q a b' α : ℝ)
    (ℓ₁ : ℕ) [NeZero ℓ₁] [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))]
    [LinearOrder ((Fin 3 → ZMod (L * N')) × s)] (hL : Odd L) (hn : sc * K = L ^ k * (L * N'))
    (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    {near : Finset (Fin 3 → ZMod K) → Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3))}
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ))}
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)}
    (hEs : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K X ξ}))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (A Cc A₁ C₁ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (lam lam' : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ)
    (hE : ∀ X', ∀ p ∈ dom, ∀ p₁ ∈ dom,
      (∀ l ∈ near X', p₁.1 l = p.1 l - (gradient (Pi.single · 1) lam l : ℂ)) →
      (∀ l ∈ near X', p₁.2 l = p.2 l - (gradient (Pi.single · 1) lam' l : ℂ)) →
      ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite k (ofLex g).1) (lam + lam')) (E X' p₁) = E X' p)
    (hy : ∀ X, ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (lam + lam')) (y X) = y X)
    (hys : ∀ X, y X ∈ supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K X ξ}))
    {Y : Finset (Fin 3 → ZMod K)}
    (hA₁ : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        A₁ l = A l - (gradient (Pi.single · 1) lam l : ℂ))
    (hC₁ : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        C₁ l = Cc l - (gradient (Pi.single · 1) lam' l : ℂ))
    (hnA : ∀ X ⊆ Y, ∀ l ∈ near X, A₁ l = A l - (gradient (Pi.single · 1) lam l : ℂ))
    (hnC : ∀ X ⊆ Y, ∀ l ∈ near X, C₁ l = Cc l - (gradient (Pi.single · 1) lam' l : ℂ))
    (hd : (A, Cc) ∈ dom) (hd₁ : (A₁, C₁) ∈ dom)
    (hdZ : ∀ σ, (∀ c, σ c = 0 ∨ σ c = 1) → (A + Zf σ, Cc) ∈ dom)
    (hdZ₁ : ∀ σ, (∀ c, σ c = 0 ∨ σ c = 1) → (A₁ + Zf σ, C₁) ∈ dom) :
    ExteriorAlgebra.map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite (sc := sc) k (Sum.inl (ofLex g).1)) (lam + lam')).prodMap
        (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1)
          (lam + lam')))
      (chamberFiniteActivity γ w ρ (torusCast _) (torusBlockIndex (L ^ k) (L * N')) m Γ
        (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' α ℓ₁ c' V V'
        bT μT hT ν' m' E y 𝒳 Zf (A₁, C₁) Y) =
      chamberFiniteActivity γ w ρ (torusCast _) (torusBlockIndex (L ^ k) (L * N')) m Γ
        (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' α ℓ₁ c' V V'
        bT μT hT ν' m' E y 𝒳 Zf (A, Cc) Y := by
  have hg : ∀ l, (gradient (Pi.single · 1) (lam + lam') l : ℂ) =
      (gradient (Pi.single · 1) lam l : ℂ) + (gradient (Pi.single · 1) lam' l : ℂ) := fun l ↦ by
    rw [map_add, Pi.add_apply, Complex.ofReal_add]
  have hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        (A₁ + C₁) l = (A + Cc - fun l ↦ (gradient (Pi.single · 1) (lam + lam') l : ℂ)) l :=
    fun l hl ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, hA₁ l hl, hC₁ l hl, hg]
      ring
  have hmono : ∀ {X : Finset (Fin 3 → ZMod K)}, X ⊆ Y →
      ∀ {F : ExteriorAlgebra ℂ
        (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)},
      F ∈ supportAlg ℂ (Set.range Sum.inl ∪
        Sum.inr '' {ξ | IsActivityLeg (torusCast (L ^ k * (L * N'))) sc K X ξ}) →
      F ∈ supportAlg ℂ (Set.range Sum.inl ∪
        Sum.inr '' {ξ | IsActivityLeg (torusCast (L ^ k * (L * N'))) sc K Y ξ}) :=
    fun hXY _ hF ↦ supportAlg_mono (Set.union_subset_union_right _
      (Set.image_mono fun _ hξ ↦ IsActivityLeg.mono hXY hξ)) hF
  unfold chamberFiniteActivity
  rw [show (A₁, C₁).1 + (A₁, C₁).2 = A₁ + C₁ from rfl, show (A, Cc).1 + (A, Cc).2 = A + Cc from rfl]
  refine (AlgHom.toLinearMap_apply _ _).symm.trans ?_
  refine map_finiteActivity_of_vertex _ 𝒳 _ _ _ _ _ _ 𝒳 _ _ _ _ _ _ Y (· ⊆ Y)
    {x | ∃ z ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (torusCast (L ^ k * (L * N'))) sc K Y ξ}),
      ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N')) × s) ×ₗ Fin 2 → ℂ) _) z = x}
    (fun X _ P _ hXP ↦ Finset.subset_union_left.trans hXP.subset) ?_ ?_ ?_ ?_ ?_
  · intro X (hX : X ⊆ Y) x
    simp only [AlgHom.toLinearMap_apply]
    rw [reconstructionSubstitutionMap_congr hL γ w ρ V V' {x | cubeIndex sc K x ∈ X} bT μT hT q
      (A' := fun c ↦ (A + Cc - fun l ↦ (gradient (Pi.single · 1) (lam + lam') l : ℂ))
        (LatticeLink.equivCubicalCell.symm c)) fun x ν hx ↦ by
      simp only [LatticeLink.equivCubicalCell_symm_linkEquiv]
      exact hB ⟨x, ν⟩ (hx.imp (fun h ↦ hX (by exact h)) fun h ↦ hX (by exact h))]
    exact map_prodMap_gaugeSubst_map_prodMap_reconstructionSubstitutionMap_sub_gradient (k := k)
      γ w ρ q V V' lam lam' _ bT μT hT (A + Cc) x
  · intro X (hX : X ⊆ Y) i X' _ P _ hXP t ht ht'
    simp only [AlgHom.toLinearMap_apply]
    have hU : X' ∪ P.biUnion (Polymer.weakeningCells L) ⊆ Y := hXP.trans_subset hX
    have hX'Y : X' ⊆ Y := Finset.union_subset_left hU
    have hσ : ∀ c, t (.inr c) ≠ 0 → c ∈ Y := fun c hc ↦ by
      rcases Finset.mem_union.1 (ht' _ hc) with h | h
      · exact hX'Y ((Finset.mem_filter.1 h).2 (Finset.mem_singleton_self c))
      · exact Finset.union_subset_right hU
          (Finset.mem_biUnion.2 ⟨_, h, Finset.mem_singleton_self c⟩)
    rw [map_prodMap_map_inr]
    exact congrArg _ (map_gaugeSubst_weakenedFirstFamily_of_bonds γ w ρ m Γ q a b' α ℓ₁ hL hn hR
      hk hdvd hodd V V' Zf y hX'Y t hσ A Cc A₁ C₁ lam lam' hE hA₁ hC₁ (hnA X' hX'Y) (hnC X' hX'Y)
      (fun ζ ↦ hmono hX'Y (supportAlg_mono Set.subset_union_right (hEs X' ζ)))
      (hmono hX'Y (supportAlg_mono Set.subset_union_right (hys X'))) (hy X') hd hd₁
      (hdZ _ fun c ↦ ht (.inl c)) (hdZ₁ _ fun c ↦ ht (.inl c)) i)
  · intro X (hX : X ⊆ Y)
    refine ⟨⟨_, hmono hX (firstActivity_weakenedFirstFamily_mem_supportAlg_isActivityLeg γ w ρ
      (torusCast _) (torusBlockIndex (L ^ k) (L * N')) m Γ
      (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N') q a b' α ℓ₁ V V' bT μT
      hT (ψc := expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
      (fun c ↦ (A₁ + C₁) (LatticeLink.equivCubicalCell.symm c)) Zf A₁ C₁ hEs hys 𝒳 X), ?_⟩,
      ⟨_, ?_, rfl⟩⟩
    · refine (AlgHom.toLinearMap_apply _ _).symm.trans
        (map_firstActivity _ 𝒳 _ _ _ _ (fun _ x ↦ ?_) _ X)
      simp only [AlgHom.toLinearMap_apply]
      exact (map_prodMap_map_inr _ _ x).symm
    · exact hmono hX (supportAlg_mono Set.subset_union_right
        (localInteraction_mem_supportAlg_of_mem _ ν' m' (hEs X (A₁, C₁))
          (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩))
  · rintro X _ P _ hXP t _ ht' _ ⟨z, hz, rfl⟩
    simp only [AlgHom.toLinearMap_apply]
    rw [fluctuationShift_weakenedFluctuationField_congr_of_bonds γ w ρ m Γ q a b' α ℓ₁ hL hn hR hk
      hdvd hodd (fun _ _ c₁ _ h ↦ hXP.subset (ht' c₁ h)) hB c' V V' hz]
    exact map_prodMap_gaugeSubst_fluctuationShift_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ c' V V'
      (A + Cc) (lam + lam') t _
  · intro X (hX : X ⊆ Y)
    simp only [AlgHom.toLinearMap_apply]
    exact map_prodMap_gaugeSubst_map_inr_localInteraction q lam lam' ν' m'
      (hE X (A, Cc) hd _ hd₁ (hnA X hX) (hnC X hX))

end AbelianGauge

namespace AbelianGauge.Extraction

/-- **A bond with an end point over `X` is near `X` at every radius** (home: `ChainPairGeometry`,
after `mem_nearLinks_of_cb_mem`). -/
theorem mem_nearLinks_of_meets {ι : Type*} [DecidableEq ι] {T K : ℕ} (R : ℕ)
    {cb : (ι → ZMod T) → ι → ZMod K} {X : Finset (ι → ZMod K)} {l : LatticeLink (ι → ZMod T) ι}
    (hl : cb l.site ∈ X ∨ cb (l.site + Pi.single l.dir 1) ∈ X) : l ∈ nearLinks R cb X := by
  rcases hl with hl | hl
  · exact ⟨l.site, hl, Or.inl fun σ ↦ by simp⟩
  · exact ⟨l.site + Pi.single l.dir 1, hl, Or.inr fun σ ↦ by simp [LatticeLink.target]⟩

/-- **The bonds near a polymer increase with the polymer** (home: `ChainPairGeometry`, after
`nearLinks_mono`). -/
theorem nearLinks_subset_of_subset {ι : Type*} [DecidableEq ι] {T K : ℕ} (R : ℕ)
    (cb : (ι → ZMod T) → ι → ZMod K) {X X' : Finset (ι → ZMod K)} (h : X ⊆ X') :
    nearLinks R cb X ⊆ nearLinks R cb X' :=
  fun _ ⟨y, hy, hl⟩ ↦ ⟨y, h hy, hl⟩

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction LatticeGauge.Abelian AffineSignedPerm ZMod in
/-- **`E_k^#` at a gauge on the bonds at distance at most one from the polymer, at the source
data** (reduction of eq:rgnl-gauge-symmetry, QED3.tex:12262, 12266–12270 at 31a47c5, NOT the
source statement: the leg clauses `hEs`, `hys` of `𝓔`, `y` and the domain premises `hdom`,
`hdomZ` are premises here, Divergences NLM1-8.1-M′): the source's local form, `A¹ = A - ∇λ`,
`𝒞¹ = 𝒞 - ∇λ'` "on all bonds at distance at most `1` from `Y`" — periodic sup distance on the
fine torus (QED3.tex:4262), mesh `L^{-k}`, so `nearLinks (L^k) (cubeIndex sc K)` — gives
`G_{λ+λ'} E_k^#(Y; A¹, 𝒞¹) = E_k^#(Y; A, 𝒞)` for pairs in `dom`, at `τ_k`,
`ψ_L = e^{iqτB(z', z)}` and the unit site `c_k`, for `𝓔` gauge covariant on `domE` with its
gauge clause read on bonds at distance at most one (`hnear`). The local terms are the lifts of
`F(z, Y)` (`isGaugeCovariant_fluctuationActivity_liftContinuous`), carried to each other at every
box point by `map_prodMap_gaugeSubst_chamberFiniteActivity_of_bonds`: the bonds meeting `Y` and
those near `X ⊆ Y` are near `Y` (`mem_nearLinks_of_meets`, `nearLinks_subset_of_subset`). -/
theorem isGaugeCovariant_chamberFluctuationLogarithm_nearLinks {L k M K K' sc : ℕ} [NeZero L]
    [NeZero M] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (q a b' α : ℝ)
    (ℓ₁ : ℕ) [NeZero ℓ₁]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (hL : Odd L)
    (hn : sc * K = L ^ k * (L * (M * K'))) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ) (m' : ℂ)
    {near : Finset (Fin 3 → ZMod K) →
      Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3))}
    {domE : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}
    (hE : IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) near domE E)
    (hnear : ∀ X, near X ⊆ nearLinks (L ^ k) (cubeIndex sc K) X)
    (hEs : ∀ X ζ, E X ζ ∈ ExteriorAlgebra.supportAlg ℂ
      (Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K X ξ}))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (hy : ∀ (lam : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) X,
      ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite k (ofLex g).1) lam) (y X) = y X)
    (hys : ∀ X, y X ∈ ExteriorAlgebra.supportAlg ℂ
      (Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K X ξ}))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K)))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))} (hdom : dom ⊆ domE)
    (hdomZ : ∀ ζ ∈ dom, ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L
      (M * K'), Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) →
      (ζ.1 + weakenedBasisFluctuation (L ^ k) L M K M K' k b (fun c ↦ (z c : ℝ)) σ, ζ.2) ∈
        domE) :
    IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (nearLinks (L ^ k) (cubeIndex sc K)) dom
      (chamberFluctuationLogarithm γ w ρ (torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
        (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L (M * K'))
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * (M * K')))) q a b' α ℓ₁ c'
        V V' bT μT hT ν' m' E y 𝒳 b p₀ wW wl 𝒴 Λ) :=
  isGaugeCovariant_fluctuationActivity_liftContinuous wl wW (fun _ ↦ 1)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (Pi.single · 1) q _ _ _ _ dom
    (fun _ _ h ↦ nearLinks_subset_of_subset _ _ h)
    (fun lam ↦ map_gaugeSubst_barSign_gaussianForm_diagonal q
      (fun u ↦ firstLegSite (sc := sc) k (Sum.inl u)) lam _)
    (fun lam ↦ det_gaugeSubst_barSign q (fun u ↦ firstLegSite (sc := sc) k (Sum.inl u)) lam)
    Subtype.val _ Λ fun _ lam lam' p hp p₁ hp₁ h₁ h₂ Φ ↦
      map_prodMap_gaugeSubst_chamberFiniteActivity_of_bonds (N' := M * K')
        (Zf := weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (Φ c : ℝ)) γ w ρ
        m Γ q a b' α ℓ₁ hL hn hR hk hdvd hodd c' V V' bT μT hT ν' m' hEs y 𝒳 p.1 p.2 p₁.1 p₁.2
        lam lam' (fun X ↦ hE X lam lam') (hy _) hys (fun l hl ↦ h₁ l (mem_nearLinks_of_meets _ hl))
        (fun l hl ↦ h₂ l (mem_nearLinks_of_meets _ hl))
        (fun X hX l hl ↦ h₁ l (nearLinks_subset_of_subset _ _ hX (hnear X hl)))
        (fun X hX l hl ↦ h₂ l (nearLinks_subset_of_subset _ _ hX (hnear X hl)))
        (hdom hp) (hdom hp₁) (hdomZ p hp Φ) (hdomZ p₁ hp₁ Φ)

open Extraction LatticeGauge.Abelian AffineSignedPerm ZMod in
/-- **`E_k^#` at a gauge on the bonds at distance at most one, on `R̃_k^- × 𝔛_k`, at the source
data** (reduction of eq:rgnl-gauge-symmetry, QED3.tex:12262, 12266–12270 at 31a47c5, NOT the
source statement: the leg clauses `hEs`, `hys` of `𝓔`, `y` are premises here; at the source
activities they are `…_nearLinks_of_mem_chamberActivitySpace`):
`isGaugeCovariant_chamberFluctuationLogarithm_nearLinks` on the domain `R̃_k^- × 𝔛_k` of `E_k^#`,
for `𝓔` gauge covariant on a domain containing `R̃_k × 𝔛_k` (`hdomU`). Both domain premises are
`contourDomain_mem` at `t = 1` (charge condition `e^{1/4} + e^ε ≤ 1`, `r₁ ≥ 1`), for the box
field `Z(σ; z)` regular at the vertices `σ` (`hZbox`) and for `Z = 0`, as in the global form
`isGaugeCovariant_chamberFluctuationLogarithm_sub_gradient_of_mem_splitGaugeDomain`. -/
theorem isGaugeCovariant_chamberFluctuationLogarithm_nearLinks_of_mem_splitGaugeDomain
    {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (hL : Odd L)
    (hn : sc * K = L ^ k * (L * (M * K'))) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ) (m' : ℂ)
    {near : Finset (Fin 3 → ZMod K) →
      Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3))}
    {domE : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}
    (hE : IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) near domE E)
    (hnear : ∀ X, near X ⊆ nearLinks (L ^ k) (cubeIndex sc K) X)
    (hEs : ∀ X ζ, E X ζ ∈ ExteriorAlgebra.supportAlg ℂ
      (Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K X ξ}))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (hy : ∀ (lam : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) X,
      ExteriorAlgebra.map (gaugeSubst q (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ firstLegSite k (ofLex g).1) lam) (y X) = y X)
    (hys : ∀ X, y X ∈ ExteriorAlgebra.supportAlg ℂ
      (Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K X ξ}))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K)))
    {e ε R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ domE)
    (hZbox : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (weakenedBasisFluctuation (L ^ k) L M K M K' k b (fun c ↦ (z c : ℝ)) σ)) :
    IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (nearLinks (L ^ k) (cubeIndex sc K))
      (splitGaugeDomain (L ^ k) (L * (M * K')) M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (chamberFluctuationLogarithm γ w ρ (torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
        (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L (M * K'))
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * (M * K')))) q a b' α ℓ₁ c'
        V V' bT μT hT ν' m' E y 𝒳 b p₀ wW wl 𝒴 Λ) :=
  isGaugeCovariant_chamberFluctuationLogarithm_nearLinks γ w ρ m Γ q a b' α ℓ₁ hL hn hR hk hdvd
    hodd c' V V' bT μT hT ν' m' hE hnear hEs y hy hys 𝒳 b p₀ wW wl 𝒴 Λ (fun ζ hζ ↦ hdomU (by
      have h := (contourDomain_mem (t := 1) he he1 hε hcharge (Set.mem_prod.1 hζ).1
        (Set.mem_prod.1 hζ).2 (isLocallyRegular_zero (by positivity) (by positivity)
          (by positivity)) (by rw [norm_one]; exact hr₁)).1
      rwa [smul_zero, add_zero] at h))
    fun ζ hζ z σ hσ ↦ hdomU (by
      have h := (contourDomain_mem (t := 1) he he1 hε hcharge (Set.mem_prod.1 hζ).1
        (Set.mem_prod.1 hζ).2 (hZbox z σ hσ) (by rw [norm_one]; exact hr₁)).1
      rwa [one_smul] at h)

open Extraction LatticeGauge.Abelian AffineSignedPerm ZMod ExteriorAlgebra in
/-- **`E_k^#` at a gauge on the bonds at distance at most one, on `R̃_k^- × 𝔛_k`, at the source
data and the source activities** (reduction of eq:rgnl-gauge-symmetry, QED3.tex:12262,
12266–12270 at 31a47c5, NOT the source statement: the domain premises `r₁ ≥ 1`, `hZbox` and the
constants `hR`, `hk`, `hdvd`, `hodd` are premises here, Divergences NLM1-8.1-M′):
`…_nearLinks_of_mem_splitGaugeDomain` at the chamber generators (`s = Fin 2 ⊕ Fin 2`,
`sc = L^k M`, `K = L K'` cubes), the charge `q = e` and the incoming data of the step: the
normalized remainder `R 𝓔'` of the zero extension of `𝓔 ∈ K_k^{x,ℂ}` at the cube map of the
sites, and `y = 0`. Every premise on `𝓔` is the activity-space membership: its gauge clause on
`nearLinks (L^k)` (`isGaugeCovariant_remainderFamily_of_mem_chamberActivitySpace` at
`firstLegSite`, `near` = the space's own bonds at distance one) and its leg locality
(`remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace`). The constants hold
at the source (`chamberLocality_conditions`: `L ≥ 3` odd, `M = L^{i+2}`, `ℓ₁ = L^k`); `r₁ ≥ 1`
is `contourRadii_le`, `hZbox` at the chain constants
`exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`. -/
theorem isGaugeCovariant_chamberFluctuationLogarithm_nearLinks_of_mem_chamberActivitySpace
    {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hR : 2 * (L * L ^ k) ≤ L ^ k * M) (hk : L * L ^ k ∣ L ^ k * M)
    (hdvd : L * ℓ₁ ∣ L ^ k * M) (hodd : Odd (L ^ k * M / (L * ℓ₁))) (c' : ℝ)
    (V V' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    {e ε R θ κ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R)
    (𝒮 : Finset (Finset (Fin 3 → ZMod (L * K')))) (ν : ℝ)
    (σs : Finset (Fin 3 → ZMod (L * K')) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    (hZbox : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k b (fun c ↦ (z c : ℝ)) σ)) :
    IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (nearLinks (L ^ k) (cubeIndex (L ^ k * M) (L * K')))
      (splitGaugeDomain (L ^ k) (L * (M * K')) M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
        differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (chamberFluctuationLogarithm γ w ρ (torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
        (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L (M * K'))
        (expPhaseC e (coarseTransportMap (torusCast _) L k (L * (M * K')))) e a b' α ℓ₁ c'
        V V' bT μT hT ν' m'
        (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν σs 0
          (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X ζ))) 0 𝒳 b p₀ wW wl 𝒴 Λ) :=
  isGaugeCovariant_chamberFluctuationLogarithm_nearLinks_of_mem_splitGaugeDomain
    (sc := L ^ k * M) (K := L * K') γ w ρ m Γ e a b' α ℓ₁ hL (by ring) hR hk hdvd hodd c' V V' bT
    μT hT ν' m'
    (isGaugeCovariant_remainderFamily_of_mem_chamberActivitySpace h𝓔 (firstLegSite k)
      (fun _ ↦ rfl) _ 𝒮 ν σs) (fun _ ↦ subset_rfl)
    (remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace h𝓔 𝒮 ν σs) 0
    (fun _ _ ↦ map_zero _) (fun _ ↦ zero_mem _) 𝒳 b p₀ wW wl 𝒴 Λ he he1 hε hcharge hr₁ subset_rfl
    hZbox

end AbelianGauge

namespace AbelianGauge

/-- **The source constants of the locality lemmas** (home: `ChamberScaledCorrection`, after
`chamberSide_conditions`; the witness of the premises `hn`, `hR`, `hk`, `hdvd`, `hodd` of
`map_prodMap_gaugeSubst_chamberFiniteActivity_of_bonds` and
`isGaugeCovariant_chamberFluctuationLogarithm_nearLinks`): at odd `L ≥ 3`, the photon weakening
scale `M = L^{i+2} ≥ L²` (QED3.tex:6071–6073 at 31a47c5), cube side `sc = L^k M`, `K = L K'`
cubes and `ℓ₁ = L^k`: `sc K = L^k (L (M K'))`, `2 L^{k+1} ≤ sc`, `L^{k+1} ∣ sc` and `sc/L^{k+1}`
odd. -/
theorem chamberLocality_conditions {L : ℕ} (hL : Odd L) (hL3 : 3 ≤ L) (k i K' : ℕ) :
    L ^ k * L ^ (i + 2) * (L * K') = L ^ k * (L * (L ^ (i + 2) * K')) ∧
      2 * (L * L ^ k) ≤ L ^ k * L ^ (i + 2) ∧ L * L ^ k ∣ L ^ k * L ^ (i + 2) ∧
      Odd (L ^ k * L ^ (i + 2) / (L * L ^ k)) := by
  have hb : 1 ≤ L ^ i := Nat.one_le_pow _ _ hL.pos
  have he : L ^ k * L ^ (i + 2) = L * L ^ k * (L * L ^ i) := by ring
  refine ⟨by ring, ?_, ⟨L * L ^ i, he⟩, ?_⟩
  · calc 2 * (L * L ^ k) = L * L ^ k * 2 := by ring
      _ ≤ L * L ^ k * (L * L ^ i) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = L ^ k * L ^ (i + 2) := he.symm
  · rw [he, Nat.mul_div_cancel_left _ (Nat.mul_pos hL.pos (Nat.pow_pos hL.pos))]
    exact hL.mul hL.pow

end AbelianGauge
