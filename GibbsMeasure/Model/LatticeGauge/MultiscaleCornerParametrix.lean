/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.ChartLocalOperator
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCoarse
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalkCover

/-!
# The parametrix of `Q'G'²Q'*` at the cubes of the print: (3.95)

T. Bałaban, CMP 99 (1985), 389, (3.87) and (3.95), p. 411, at the family `𝒟` of p. 408 (the
cubes `c + [-M L^j, M L^j)^ι` of `coverCentres`), the corrected cutoffs `coverCutoff` and the
corrected localisation `Ω_n(□) = Ω_n ∩ B_n` (`isDomainSequence_inter_patchBox`). For each cube `□`
the local coarse operator `Q'G'²_□Q'*` is `cornerGreenSq` of the localized sequence on its own
coarse lattice (the corners of the cells of `Ω_n(□)` in `Ω₀(□)`), `C_□` its inverse (p. 409), read
on the global coarse lattice along the partial chart of the corners that are corners of both
geometries; `□̃` is the box `c + [-2M L^j, 2M L^j)^ι`.

* `IsDomainSequence.layer_inter_patchBox_eq_of_mem_coverCentres`: on the common box
  `c + [-4M L^j, 4M L^j)^ι` of a cube of `𝒟` the localized and the global layers agree;
* `cellKernelMatrix_gaugeAverageKernel_apply_eq_of_layer_eq`: the row of a cell corner of the
  averaging with the gauge average kernels reads the geometry only through the layer of the
  corner;
* `cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq`: **(3.95)**
  `Q'G'²Q'* C₀ = 1 + ∑ (1 - □̃) Q'G'²Q'* h C h + ∑ □̃ Q'(G'² - G'²_□)Q'* h C h
  + ∑ [□̃ Q'G'²_□Q'*, h] C h`, the commutator taken on the local coarse lattice
  (`Matrix.mul_sum_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal_eq`), for every domain
  sequence with `Ω₀` the torus and invertible local coarse operators;
* `exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`: Theorem 3.2 for the localized
  sequences (p. 409): under the plaquette class the local coarse operators are invertible and
  `|C_□(i, i')| ℓ^{(d+4)/2} ℓ'^{(d+4)/2} ≤ B e^{-b ρ}` in the local scales, uniformly;
* `exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq`: (3.95) under the hypotheses of
  Theorem 3.9 (the plaquette class in the place of (3.35), `M`, `A`, `ϱ` large), invertibility
  discharged;
* `exists_nonconstant_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq`: at a depth-`1` witness
  with `Ω₁` proper, a non-constant field and a non-constant cutoff.

The next steps of Theorem 3.9: the bounds of the three sums (`MultiscaleCornerParametrixBound`,
`exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le`) and `‖R‖ < 1` with the series
(3.96) (`exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`, in the weight `w_t`:
`exists_weightedRowNorm_ringInverse_cornerGreenSq_le`). Not done here or there: the difference
(3.97) of the localized propagators `G'_{□,0}` and `G'_□` (the second sum of (3.95) is bounded
with the global `G'`); the strength of (3.48) for the series (3.96) (the weight `w_t` is weaker);
the walk form (3.98)–(3.99) with the factors localized by the expansion of `G'` over `𝒟'` (the
weaker form over all walks of cubes with the global `G'`:
`exists_isUnit_and_hasSum_walkProd_cornerGreenSq`).
-/

@[expose] public section

open Finset Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

namespace LatticeGauge.Multiscale

section Agreement

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The localized and the global layers agree on the common box of a cube of `𝒟`** (CMP 99
(1985), 389, p. 408, at the corrected localisation `Ω_n ∩ B_n` of rs57 §2.4–2.5): for a domain
sequence with `8 |ι| M ≤ ϱ L`, a cube `c ∈ 𝒟_j` and the margin `2 r₀ ≤ L^k N`, every site of
`c + [-4ML^j, 4ML^j)^ι` has the same layer for `Ω_n ∩ B_n` and for `Ω`: the box contains a site of
layer `j` of the cube's big block and so misses `Ω_{j+2}`
(`IsDomainSequence.notMem_of_mem_torusBox`, `layer_inter_patchBox_eq`). -/
theorem _root_.LatticeGauge.IsDomainSequence.layer_inter_patchBox_eq_of_mem_coverCentres
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hϱ : 8 * Fintype.card ι * M ≤ ϱ * L)
    {A j : ℕ} {c : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k) {z : ι → ZMod (towerSize L N k)}
    (hz : z ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (4 * (M * L ^ j)))) :
    layer k (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n))
      z = layer k Ω z := by
  have hL := NeZero.pos L
  have hm : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL _)
  have hr₀ : 5 * (M * L ^ j) ≤ patchRadius L M A j 0 := by
    simp only [patchRadius, Nat.zero_le, ↓reduceIte]
    omega
  obtain ⟨-, ε, hε, hsub⟩ := mem_coverCentres.1 hc
  have hcorner : c + ε ∈ torusBox (c + ε) (M * L ^ j) := by
    rw [mem_torusBox_iff_val]
    intro μ
    simpa using hm
  have hlev := (mem_filter.1 (hsub hcorner)).2
  rw [mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _)] at hlev
  obtain ⟨hlev0, hlevj⟩ := hlev
  have hzW : c + ε ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (4 * (M * L ^ j))) :=
    torusBox_sub_subset (by omega) (by omega) c (torusBox_add_subset_torusBox_sub hε hcorner)
  refine layer_inter_patchBox_eq hΩ h0 hz fun hj2 ↦ ?_
  have hz' : c + ε ∉ Ω (j + 1) := fun h ↦ by
    have := (hΩ.mem_iff_le_layer (by omega) hlev0).1 h
    omega
  refine hΩ.notMem_of_mem_torusBox hj2 hzW hz' ?_ hz
  have hLj : (0 : ℝ) ≤ (L : ℝ) ^ j := by positivity
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hϱ' : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by exact_mod_cast hϱ
  push_cast
  rw [pow_succ]
  nlinarith

end Agreement

section RowAgreement

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L N K k : ℕ} [NeZero L] [NeZero N] {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The row of a cell corner of the gauge averaging reads the geometry only through the layer of
the corner** (CMP 99 (1985), 389, (3.19)): if `r` is a cell corner for `Ω` and the two
multiscale geometries give it the same layer, the rows `r` of the averagings with the gauge
average kernels agree (`layerCorner_eq_iff`: the cells of `r` coincide). -/
theorem cellKernelMatrix_gaugeAverageKernel_apply_eq_of_layer_eq
    (hgeom : IsMultiscaleGeometry L k Ω) (hgeom' : IsMultiscaleGeometry L k Ω')
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {r : (ι → ZMod (towerSize L N K)) × κ} (hr : layerCorner L k Ω r.1 = r.1)
    (hlr : layer k Ω r.1 = layer k Ω' r.1) (y : (ι → ZMod (towerSize L N K)) × κ) :
    cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U) r y =
      cellKernelMatrix L k Ω' (gaugeAverageKernel L N K F k Ω' U) r y := by
  have hL0 : 0 < L := hgeom.one_le
  have hr' : layerCorner L k Ω' r.1 = r.1 := by
    rw [layerCorner, ← hlr]
    exact hr
  have hiff : layerCorner L k Ω y.1 = r.1 ↔ layerCorner L k Ω' y.1 = r.1 := by
    rw [layerCorner_eq_iff hL0 hgeom.nested hgeom.block hr,
      layerCorner_eq_iff hL0 hgeom'.nested hgeom'.block hr', hlr]
  simp only [cellKernelMatrix, of_apply]
  by_cases hy : layerCorner L k Ω y.1 = r.1
  · rw [ite_eq_left hy, ite_eq_left (hiff.1 hy)]
    simp only [gaugeAverageKernel, hlr]
  · rw [ite_eq_right hy, ite_eq_right fun h ↦ hy (hiff.2 h)]

end RowAgreement

section Coarse

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The identity (3.95) of T. Bałaban, CMP 99 (1985), 389, p. 411, at the cubes of the print.**
For a domain sequence `Ω` with `Ω₀` the torus, `8 |ι| M ≤ ϱ L`, `M ∣ N`, `2M ≤ N`, the margins
`2 r₀ ≤ L^k N` of the localized sequences `Ωl □ = Ω_n ∩ B_n` (`M₀ ∣ N`, `M₀ L ∣ M`, `M₀ ∣ A`),
contours `F`, a field `U` and `a`: with `Q'` the averaging with the gauge average kernels,
`K = Q'G'²Q'*` the global coarse operator (`cornerGreenSq univ`), `K'_□` the coarse operator of
`Ωl □` on its own coarse lattice, assumed invertible, `C_□ = K'_□⁻¹` read along the chart `π □` of
the common corners, `Kᵍ_□ = Q' G'_□² Q'*` with `G'_□` the propagator of `Ωl □` extended by zero
along `σ □` and the global `Q'`, the cutoffs `h_□ = coverCutoff`, and `□̃ = c + [-2m, 2m)^ι`
(`m = M L^j`):
`K C₀ = 1 + ∑ (1 - □̃) K h C h + ∑ □̃ (K - Kᵍ) h C h + ∑ res (⁅□̃ K'_□, h⁆ C_□ h) ext`,
`C₀ = ∑ h C h`, the last sum the commutator of (3.95) on the local coarse lattice. The objects
`D`, `Ωl`, `π`, `σ` are named by their defining equations. -/
theorem cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq {L N k M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))} (hΩ : IsDomainSequence L N k M ϱ Ω)
    (h0 : Ω 0 = univ) (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N)
    (hϱ : 8 * Fintype.card ι * M ≤ ϱ * L) {M₀ A : ℕ} (hM₀N : M₀ ∣ N) (hM₀M : M₀ * L ∣ M)
    (hM₀A : M₀ ∣ A) (hmarg : ∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    (D : Finset (ℕ × (ι → ZMod (towerSize L N k))))
    (hD : D = (range (k + 1) ×ˢ univ).filter fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1)
    (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k)))
    (hΩl : ∀ β n, Ωl β n = Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n))
    (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ)
    (hπ : ∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm)
    (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
      {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))})
    (hσ : ∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) :
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    (∀ β, IsUnit (K' β)) →
    cornerGreenSq univ L k Ω U Q a * ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) *
        cutoffDiagonal (h β) =
      1 + ∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ) := by
  intro Q Ql K' Kg h e h' e' hK'
  have hL0 : 0 < L := NeZero.pos L
  have hDm : ∀ β : D, β.1.1 ≤ k ∧ β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦ by
    have hβ := β.2
    simp only [hD, mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact ⟨Nat.lt_succ_iff.1 hβ.1, hβ.2⟩
  have hΩl' : ∀ β, Ωl β = fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n) :=
    fun β ↦ funext (hΩl β)
  have hgeom := hΩ.isMultiscaleGeometry
  have hgeoml : ∀ β, IsMultiscaleGeometry L k (Ωl β) := fun β ↦ by
    rw [hΩl' β]
    exact (isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A (mem_coverCentres.1 (hDm β).2).1
      (hmarg _ (hDm β).1)).isMultiscaleGeometry
  have hπ' : ∀ β y x, π β y = some x ↔ x.1 = y.1 := fun β y x ↦ by
    rw [hπ β]
    exact ofInjOn_val_trans_symm_eq_some_iff
  have hσ' : ∀ β t s, σ β t = some s ↔ s.1 = t.1 := fun β t s ↦ by
    rw [hσ β]
    exact ofInjOn_val_trans_symm_eq_some_iff
  -- the box `□̃`: layer agreement, membership in the local domain, and the cutoff inside it
  have hbox : ∀ (β : D) (z : ι → ZMod (towerSize L N k)), z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) →
      layer k (Ωl β) z = layer k Ω z ∧ z ∈ Ωl β 0 := fun β z hz ↦ by
    have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
      simp only [patchRadius, Nat.zero_le, ↓reduceIte]
      omega
    have hm0 := hmarg _ (hDm β).1
    refine ⟨?_, ?_⟩
    · rw [hΩl' β]
      exact hΩ.layer_inter_patchBox_eq_of_mem_coverCentres hM hϱ (hDm β).2 hm0
        (torusBox_sub_subset (by omega) (by omega) _ hz)
    · rw [hΩl β 0, h0]
      exact mem_inter.2 ⟨mem_univ _, torusBox_sub_subset (by omega) (by omega) _ hz⟩
  have hcut : ∀ (β : D) (z : ι → ZMod (towerSize L N k)),
      coverCutoff L N k M Ω β.1.1 β.1.2 z ≠ 0 → z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) :=
    fun β z hz ↦ by
      have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
        simp only [patchRadius, Nat.zero_le, ↓reduceIte]
        omega
      have hm0 := hmarg _ (hDm β).1
      have hm : 0 < M * L ^ β.1.1 := Nat.mul_pos hM (pow_pos hL0 _)
      have hb : coverBump (M * L ^ β.1.1) β.1.2 z ≠ 0 := fun hb ↦ hz (by
        rw [coverCutoff, hb, zero_div])
      exact torusBox_sub_subset (by omega) (by omega) _ (mem_torusBox_of_coverBump_ne_zero hm hb)
  have hpart : ∀ x : CornerIndex L k Ω univ κ, ∑ β, h β x ^ 2 = 1 := by
    subst hD
    exact fun x ↦ (hΩ.sum_coverCutoff_sq_coe hM hMN hN h0 x.1.1).1
  have hf' : ∀ β y x, π β y = some x → h' β y = h β x := fun β y x hyx ↦ by
    simp only [h', h, (hπ' β y x).1 hyx]
  have he' : ∀ β y x, π β y = some x → e' β y = e β x := fun β y x hyx ↦ by
    simp only [e', e, (hπ' β y x).1 hyx]
  have he : ∀ β x, h β x ≠ 0 → e β x = 1 := fun β x hx ↦ by
    simp only [e]
    exact ite_eq_left (hcut β _ hx)
  have heπ : ∀ β x, e β x ≠ 0 → ∃ y, π β y = some x := fun β x hx ↦ by
    have hz : x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) := by
      by_contra hn
      exact hx (by simp only [e]; exact ite_eq_right hn)
    have hlc : layerCorner L k (Ωl β) x.1.1 = x.1.1 := by
      rw [layerCorner, (hbox β _ hz).1]
      exact x.2.1
    exact ⟨⟨x.1, hlc, (hbox β _ hz).2⟩, (hπ' β _ x).2 rfl⟩
  have hf'0 : ∀ β y, π β y = none → h' β y = 0 := fun β y hy ↦ by
    by_contra hne
    have hne' : coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1 ≠ 0 := hne
    have hc := coverCutoff_ne_zero_patch hΩ hM hϱ (hDm β).2 (hmarg _ (hDm β).1) hne'
    have key : ∀ p, layer k (Ωl β) p = layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
        (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) p :=
      fun p ↦ by rw [hΩl' β]
    have hlay : layer k (Ωl β) y.1.1 = layer k Ω y.1.1 := (key _).trans hc.2.1
    have hgc : layerCorner L k Ω y.1.1 = y.1.1 := by
      rw [layerCorner, ← hlay]
      exact y.2.1
    rw [(hπ' β y ⟨y.1, hgc, mem_univ _⟩).2 rfl] at hy
    exact Option.some_ne_none _ hy
  have hrow : ∀ (β : D) (x : CornerIndex L k Ω univ κ), x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) →
      ∀ s, Q x.1 s = Ql β x.1 s := fun β x hx s ↦
    cellKernelMatrix_gaugeAverageKernel_apply_eq_of_layer_eq hgeom (hgeoml β) F U x.2.1
      (hbox β _ hx).1.symm s
  have hσt : ∀ β t, ∃ s, σ β t = some s := fun β t ↦ ⟨⟨t.1, mem_univ _⟩, (hσ' β t _).2 rfl⟩
  have hK : ∀ β y w x z, π β y = some x → π β w = some z → e β x ≠ 0 → h β z ≠ 0 →
      Kg β x z = K' β y w := fun β y w x z hyx hwz hex hfz ↦ by
    have hx : x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) := by
      by_contra hn
      exact hex (by simp only [e]; exact ite_eq_right hn)
    have hz := hcut β _ hfz
    simp only [Kg, K', cornerGreenSq, Matrix.nonsing_inv_eq_ringInverse]
    refine mul_chartInverse_mul_chartInverse_mul_conjTranspose_apply (σ β) (hσt β) _ _ _
      (fun t s hts ↦ ?_) (fun t s hts ↦ ?_)
    · simp only [averageOn, submatrix_apply]
      rw [(hσ' β t s).1 hts, ← (hπ' β y x).1 hyx]
      exact hrow β x hx t.1
    · simp only [averageOn, submatrix_apply]
      rw [(hσ' β t s).1 hts, ← (hπ' β w z).1 hwz]
      exact hrow β z hz t.1
  exact mul_sum_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal_eq π _ hK' hpart hf' hf'0 he'
    he heπ hK

end Coarse

section LocalCoarse

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- **Theorem 3.2 for the localized sequences of the cubes of `𝒟`** (T. Bałaban, CMP 99 (1985),
389, p. 409: the operators `C_□ = (Q'G'²_□Q'*)⁻¹` constructed for the sequence `Ω_n(□)` satisfy the
inequalities of Theorem 3.2 correspondingly), at the corrected localisation `Ω_n ∩ B_n`. For
`L ≥ 2` and `a > 0` there are `B ≥ 0`, a rate `b > 0`, a separation `ϱ₁` and `ε₁ > 0`, depending
on `d`, the number of colours, `L` and `a` only, such that for every domain sequence with `Ω₀` the
torus and `ϱ₁ ≤ ϱ`, `ϱ₁ ≤ 2A`, `ϱ₁ ≤ M`, every `M₀` with `M₀ ∣ N`, `M₀ L ∣ M`, `M₀ ∣ A`, every
centre `c` on the grid of side `M L^j` with the margin `2 r₀ ≤ L^k N`, contours `F` and field with
`‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₁` (the
plaquette class, in the place of (3.35)): the coarse operator `K'` of `Ωc = Ω_n ∩ B_n` on its own
coarse lattice is invertible and
`|K'⁻¹(i, i')| ℓ(i)^{(d+4)/2} ℓ(i')^{(d+4)/2} ≤ B e^{-b ρ(i, i')}` in the scales and the layer
distance of `Ωc` (`exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map` at
`Ωc`, with the local separation `min ϱ (2A) M` of `isDomainSequence_inter_patchBox`, the local
plaquette bound from `ℓ_Ωc ≤ ℓ_Ω`, and `Ωc₀` a union of cells of `Ωc`). -/
theorem exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B b ϱ₁ ε₁ : ℝ, 0 ≤ B ∧ 0 < b ∧ 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M →
      M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ∀ (j : ℕ) (c : ι → ZMod (towerSize L N k)), (∀ ν, M * L ^ j ∣ (c ν).val) →
      2 * patchRadius L M A j 0 ≤ towerSize L N k →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ Ωc : ℕ → Finset (ι → ZMod (towerSize L N k)), Ωc = (fun n ↦ Ω n ∩ torusBox
        (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
        (2 * patchRadius L M A j n)) →
      IsUnit (cornerGreenSq (Ωc 0) L k Ωc U (cellKernelMatrix L k Ωc
          (gaugeAverageKernel L N k F k Ωc U)) a) ∧
      ∀ i i' : CornerIndex L k Ωc (Ωc 0) κ,
      ‖(cornerGreenSq (Ωc 0) L k Ωc U (cellKernelMatrix L k Ωc
          (gaugeAverageKernel L N k F k Ωc U)) a)⁻¹ i i'‖ *
          (Real.sqrt (layerScale L k Ωc i.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ωc i'.1.1 ^ (Fintype.card ι + 4))) ≤
        B * Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ωc i.1.1 i'.1.1)) := by
  obtain ⟨B, b, ϱ₀, ε₁, hB, hb, hε₁, H⟩ :=
    exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map ι κ
      (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at H
  delta _root_.id at H
  refine ⟨B, b, ϱ₀, ε₁, hB, hb, hε₁, fun N k M M₀ A _ ϱ Ω hΩ h0 hϱ hA hM hM₀N hM₀M hM₀A j c hc
    hmarg F hF U ε hε hεε hU Ωc hΩc ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hDS : IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M)) Ωc := by
    rw [hΩc]
    exact isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A hc hmarg
  have hsep : ∀ j', 1 ≤ j' → j' < k → ∀ x ∉ Ωc j', ∀ y ∈ Ωc (j' + 1), ϱ₀ * (L : ℝ) ^ j' <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun j' hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_min hϱ (le_min hA hM)) (by positivity)) (hDS.separated_of_one_le j' hj hjk x hx y hy)
  have hUc : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        ε / layerScale L k Ωc p.site ^ 2 := fun p ↦ by
    rw [hΩc]
    exact (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR
        (Nat.findGreatest_mono_left (fun n hn ↦ (mem_inter.1 hn).1) k)) 2))
  have hsub : Ωc 1 ⊆ Ωc 0 := fun x hx ↦ by
    rw [hΩc] at hx ⊢
    exact mem_inter.2 ⟨by rw [h0]; exact mem_univ _, torusBox_sub_subset
      (patchRadius_le_of_le L M A j (Nat.zero_le 1)) hmarg c (mem_inter.1 hx).2⟩
  have hS : ∀ x, layerCorner L k Ωc x ∈ Ωc 0 → x ∈ Ωc 0 := fun x hx ↦
    (mem_iff_layerCorner_mem_of_subset hDS.isMultiscaleGeometry hsub x).2 hx
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  exact H N k k Ωc hDS.isMultiscaleGeometry le_rfl hsep o ho ho' F hF U ε hε hεε hUc (Ωc 0) hS

end LocalCoarse

section CoarseAssembly

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- **(3.95) of T. Bałaban, CMP 99 (1985), 389, p. 411, under the hypotheses of Theorem 3.9**
(the plaquette class `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₁`, in the place of (3.35); `M`, `A` and the
separation at least `ϱ₁`): for `L ≥ 2` and `a > 0` there are `ϱ₁` and `ε₁ > 0`, depending on `d`,
the number of colours, `L` and `a` only, such that the local coarse operators of the cubes of `𝒟`
are invertible (`exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`) and the identity
`cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq` holds:
`K C₀ = 1 + ∑ (1 - □̃) K h C h + ∑ □̃ (K - Kᵍ) h C h + ∑ res (⁅□̃ K'_□, h⁆ C_□ h) ext`. -/
theorem exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₁ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < M → M ∣ N → 2 * M ≤ N →
      8 * Fintype.card ι * M ≤ ϱ * L → ϱ₁ ≤ ϱ → ϱ₁ ≤ 2 * A → ϱ₁ ≤ M →
      M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (gaugeAverageKernel L N k F k (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    (∀ β, IsUnit (K' β)) ∧
    cornerGreenSq univ L k Ω U Q a * ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) *
        cutoffDiagonal (h β) =
      1 + ∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ) := by
  obtain ⟨B, b, ϱ₁, ε₁, -, -, hε₁, H⟩ :=
    exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le ι κ hL ha
  refine ⟨ϱ₁, ε₁, hε₁, fun N k M M₀ A _ ϱ Ω hΩ h0 hM hMN hN hϱ8 hϱ hA hM' hM₀N hM₀M hM₀A hmarg
    F hF U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e h' e'
  have hK' : ∀ β, IsUnit (K' β) := fun β ↦ by
    have hβ := β.2
    simp only [hD, mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact (H N k M M₀ A ϱ Ω hΩ h0 hϱ hA hM' hM₀N hM₀M hM₀A β.1.1 β.1.2
      (mem_coverCentres.1 hβ.2).1 (hmarg _ (Nat.lt_succ_iff.1 hβ.1)) F hF U ε hε hεε hU (Ωl β)
      (funext (hΩl β))).1
  exact ⟨hK', cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq hΩ h0 hM hMN hN hϱ8 hM₀N hM₀M
    hM₀A hmarg F U a D hD Ωl hΩl π hπ σ hσ hK'⟩

end CoarseAssembly

section CoarseWitness

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **(3.95) at a non-constant witness**
(`exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq` at the depth-`1` data
`exists_nonconstant_isDomainSequence_one`): for
`d ≥ 2` (directions `μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus `(ℤ/L N)^ι`, `M`, `ϱ`, a
domain sequence of depth `1` with `Ω₀` the whole torus and `Ω₁` a big block of side `M L`
(nonempty and proper), a field `U` that is not constant (the plaquette class at `ε₁` holds at the
data (`exists_nonconstant_isDomainSequence_one`); the witness's type does not record it), and a cube
of `𝒟` whose cutoff is not constant, at which the local coarse operators of the cubes are invertible
and (3.95) holds (with `A = M`, the gauge average kernels of the contour family `contourFamily`). -/
theorem exists_nonconstant_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ (N M : ℕ) (_ : NeZero N) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
      (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)),
      IsDomainSequence L N 1 M ϱ Ω ∧ Ω 0 = univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
      (∃ l l', U l ≠ U l') ∧
      (∃ β ∈ ((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
        β.2 ∈ coverCentres L N 1 M Ω β.1), ∃ x y,
          coverCutoff L N 1 M Ω β.1 β.2 x ≠ coverCutoff L N 1 M Ω β.1 β.2 y) ∧
    let D := (range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
      β.2 ∈ coverCentres L N 1 M Ω β.1
    let Ωl := fun (β : D) (n : ℕ) ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M M β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M M β.1.1 n)
    let π := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        CornerIndex L 1 (Ωl β) (Ωl β 0) κ ≃. CornerIndex L 1 Ω univ κ)
    let σ := fun β : D ↦ ((ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm :
        {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ Ωl β 0} ≃.
          {x : (ι → ZMod (towerSize L N 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))})
    let Q := cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)
    let Ql := fun β : D ↦
      cellKernelMatrix L 1 (Ωl β) (gaugeAverageKernel L N 1 contourFamily 1 (Ωl β) U)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L 1 (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L 1 Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L 1 (Ωl β) U (Ql β) a)) *
      (averageOn univ L 1 Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L 1 Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N 1 M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L 1 (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N 1))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    (∀ β, IsUnit (K' β)) ∧
    cornerGreenSq univ L 1 Ω U Q a * ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) *
        cutoffDiagonal (h β) =
      1 + ∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L 1 Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L 1 Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ) := by
  obtain ⟨ϱ₁, ε₁, hε₁, H⟩ := exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq ι κ hL ha
  obtain ⟨N, M, _, ϱ, Ω, U, hΩ, h0, hne, hout, hUne, hβ, -, hM5, hMN, hN, hML, hϱ13, hϱ, hA,
    hϱM, hLM, -, hmarg, hU⟩ := exists_nonconstant_isDomainSequence_one ι κ hL hμν ϱ₁ hε₁ 0 0
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR
    linarith only [h1, h2, h4, hϱ13]
  refine ⟨N, M, inferInstance, ϱ, Ω, U, hΩ, h0, hne, hout, hUne, hβ, ?_⟩
  intro D Ωl π σ
  exact H N 1 M 1 M ϱ Ω hΩ h0 (by omega) hMN hN h8 hϱ hA hϱM (one_dvd _) (by rwa [one_mul])
    (one_dvd _) hmarg contourFamily isContourChoice_contourFamily U ε₁ hε₁.le le_rfl hU D rfl Ωl
    (fun _ _ ↦ rfl) π (fun _ ↦ rfl) σ (fun _ ↦ rfl)

end CoarseWitness

end LatticeGauge.Multiscale

/-- info: 'LatticeGauge.IsDomainSequence.layer_inter_patchBox_eq_of_mem_coverCentres'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsDomainSequence.layer_inter_patchBox_eq_of_mem_coverCentres

/-- info: 'LatticeGauge.Multiscale.cellKernelMatrix_gaugeAverageKernel_apply_eq_of_layer_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.cellKernelMatrix_gaugeAverageKernel_apply_eq_of_layer_eq

/-- info: 'LatticeGauge.Multiscale.cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq

/-- info: 'LatticeGauge.Multiscale.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le

/-- info: 'LatticeGauge.Multiscale.exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq

/--
info: 'LatticeGauge.Multiscale.exists_nonconstant_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq
