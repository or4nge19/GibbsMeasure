/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevelLinear
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerInverse
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality
public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormOperator
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAverage
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineAverage
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCoarse
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# CMP 99 (3.115) on `N(Q')` for the print's averages on a domain

T. Bałaban, CMP 99 (1985), 389, p. 418: "Iterating this identity we obtain finally
`Q_j D λ = D^{L^jη}_{Ū^j} Q'_j λ = D̄^j Q'_j λ` (3.115) ... In particular they imply that the
average `QA` are invariant with respect to gauge transformations `λ` satisfying `Q'λ = 0`, i.e.
`λ ∈ N(Q')`"; the second equality of (3.121), p. 420, uses it on `Ω₀` with Dirichlet
conditions. Said first: the print's averages `Q_j(U)` of (3.15) and `Q'_j(U)` of (3.18)–(3.19),
p. 393, are read as the carrier's tower averages with the contour family (`towerBlockSumAverage`,
`towerGaugeAverage`, a READING over the block average of CMP 109 (1987), (0.4)); the averages
`Q'` of the cells are the cell matrix of their kernels (`gaugeAverageKernel`).

* `towerGaugeAverage_eq_zero_of_add_le`: the tower of the averages of gauge functions vanishes
  below a level at which it vanishes;
* `towerGaugeAverage_apply_eq_zero_of_layer_le`: on a multiscale geometry, the average of the
  level `K - j` vanishes at a block of layers at most `j` if the averages of all cells vanish;
* `mulVec_levelBasis_repr_towerLevelLineSum`: the matrix of the print's line sums on the
  coordinates of a field is the sum-normalised block-sum average of the field;
* `mulVec_torusDiffMatrix_adjointColour_towerLevelLineSum_eq_zero`: the line sums of the
  gradient of a real gauge function whose cell averages vanish vanish, from (3.115) for the
  tower (`exists_towerBlockSumAverage_gaugeDirection`);
* `mulVec_torusDiffMatrix_adjointColour_towerLevelLineSum_eq_zero_of_rows`,
  `mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero_of_rows`: the same two with
  the identity (3.115) assumed only at the rows of the matrix (the only place the proofs read it);
* `exists_mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero`: **(3.115) on
  `N(Q')` on a domain**: the premise `h3115` of
  `landau_mul_torusDiff_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero` at the
  print's averages, complex coordinates, every row of the levels meeting the domain.

WEAKER THAN THE PRINT, FIRST: the kernel consequence of (3.115), not the identity; the hypothesis
on the background is that its loops of every level are within a radius `r₀` of `1`
(`TowerLoopsNear`), in the place of (3.35); `r₀` depends on `ι`, the algebra and `L`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.15)–(3.19), p. 393, (3.113)–(3.115), p. 418, (3.121), p. 420.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The averages of gauge functions vanish below a level at which they vanish** (the tower
`Q'_i(U) = Q'(Ū^{i+1}(U)) ∘ Q'_{i+1}(U)` of T. Bałaban, CMP 99 (1985), 389, (3.19), p. 393):
if `Q'_{t+d}(U) ω = 0` then `Q'_t(U) ω = 0`, `t + d ≤ K`. -/
theorem towerGaugeAverage_eq_zero_of_add_le {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A} :
    ∀ d t : ℕ, t + d ≤ K → towerGaugeAverage F U (t + d) ω = 0 →
      towerGaugeAverage F U t ω = 0
  | 0, _, _, h => h
  | d + 1, t, hK, h => by
    rw [towerGaugeAverage_apply_of_lt F U (by omega : t < K) ω,
      towerGaugeAverage_eq_zero_of_add_le U d (t + 1) (by omega)
        (by rwa [show t + 1 + d = t + (d + 1) by omega])]
    exact map_zero _

/-- **The average of a block vanishes when the averages of its cells vanish** (T. Bałaban,
CMP 99 (1985), 389, (3.19), p. 393, the tower of the averages of gauge functions): on a
multiscale geometry of depth `k ≤ K`, if the average of `ω` of the level of every cell vanishes
at the cell, then at every site `ct` of the level `K - j` whose block has layers at most `j`,
`Q'_{K-j}(U) ω (ct) = 0`: the block is the union of the cells it meets, and the average of the
part of `ω` on a cell vanishes from the level of the cell on. -/
theorem towerGaugeAverage_apply_eq_zero_of_layer_le {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (hkK : k ≤ K) {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A}
    (hcell : ∀ c, layerCorner L k Ω c = c →
      towerGaugeAverage F U (K - layer k Ω c) ω (towerIndex L N K (K - layer k Ω c) c) = 0)
    {j : ℕ} (hj : j ≤ K) {ct : ι → ZMod (towerSize L N (K - j))}
    (hz : ∀ x, towerIndex L N K (K - j) x = ct → layer k Ω x ≤ j) :
    towerGaugeAverage F U (K - j) ω ct = 0 := by
  have hcellIff : ∀ c, layerCorner L k Ω c = c → ∀ x, (layerCorner L k Ω x = c ↔
      towerIndex L N K (K - layer k Ω c) x = towerIndex L N K (K - layer k Ω c) c) := by
    intro c hc x
    rw [layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc,
      towerIndex_eq_iff (Nat.sub_le K _), Nat.sub_sub_self ((layer_le k Ω c).trans hkK)]
  set ωc : (ι → ZMod (towerSize L N K)) → (ι → ZMod (towerSize L N K)) → selfAdjoint A :=
    fun c x ↦ if layerCorner L k Ω x = c then ω x else 0 with hωc
  have hpart : ∀ c, layerCorner L k Ω c = c → layer k Ω c ≤ j →
      towerGaugeAverage F U (K - j) (ωc c) = 0 := by
    intro c hc hcj
    have hzero : towerGaugeAverage F U (K - layer k Ω c) (ωc c) = 0 := by
      funext s
      rw [Pi.zero_apply]
      by_cases hs : s = towerIndex L N K (K - layer k Ω c) c
      · have h0 := towerGaugeAverage_apply_eq_zero_of_cell hF U (Nat.sub_le K (layer k Ω c)) s
          (ω := ω - ωc c) fun x hx ↦ by
            have hxc : layerCorner L k Ω x = c := (hcellIff c hc x).2 (hx.trans hs)
            simp [hωc, hxc]
        rw [map_sub, Pi.sub_apply, sub_eq_zero] at h0
        rw [← h0, hs]
        exact hcell c hc
      · exact towerGaugeAverage_apply_eq_zero_of_cell hF U (Nat.sub_le K (layer k Ω c)) s
          fun x hx ↦ by
            have hxc : layerCorner L k Ω x ≠ c := fun h ↦
              hs (hx.symm.trans ((hcellIff c hc x).1 h))
            simp [hωc, hxc]
    exact towerGaugeAverage_eq_zero_of_add_le U (j - layer k Ω c) (K - j) (by omega)
      (by rw [show K - j + (j - layer k Ω c) = K - layer k Ω c by omega]; exact hzero)
  set C := univ.filter fun c ↦ layerCorner L k Ω c = c ∧ towerIndex L N K (K - j) c = ct
  have hsum := towerGaugeAverage_apply_eq_zero_of_cell hF U (Nat.sub_le K j) ct
    (ω := ω - ∑ c ∈ C, ωc c) fun x hx ↦ by
      have hmem : layerCorner L k Ω x ∈ C := by
        refine mem_filter.2 ⟨mem_univ _,
          layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x, ?_⟩
        rw [← hx, towerIndex_eq_iff (Nat.sub_le K j), Nat.sub_sub_self hj]
        exact blockCorner_eq_of_le hgeom.one_le (hz x hx)
          (blockCorner_blockCorner hgeom.one_le _ x)
      rw [Pi.sub_apply, Finset.sum_apply]
      simp only [hωc]
      rw [Finset.sum_ite_eq, ite_eq_left hmem, sub_self]
  rw [map_sub, Pi.sub_apply, sub_eq_zero, map_sum, Finset.sum_apply] at hsum
  rw [hsum]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  obtain ⟨-, hcc, hct⟩ := mem_filter.1 hc
  rw [hpart c hcc (hz c hct), Pi.zero_apply]

/-- **The print's line sums on the coordinates of a field**: for the matrix `Q` of the
sum-normalised block-sum averages on the bonds of the levels (the carrier's `Q^B_{K-j}(U)`, a
READING of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389, (3.15), p. 393) and a field `Y` of the
finest level, the row `((j, y, μ), a)` of `Q` applied to the coordinates of `Y` is
`L^{dj}` times the coordinate `a` of `Q^B_{K-j}(U) Y` on the link of level `K - j` of `(y, μ)`. -/
theorem mulVec_levelBasis_repr_towerLevelLineSum (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {S : Finset (ι → ZMod (towerSize L N K))}
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (r : LevelBond S L k Ω × κ) :
    (Q *ᵥ fun p ↦ ((b.repr (Y ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) r =
      (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        b.repr (towerBlockSumAverage contourFamily U (K - r.1.1.1.1) Y
          ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩) r.2 : ℝ) : ℂ) := by
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (levelBasis b K)
    (levelBasis b (K - r.1.1.1.1)) (towerBlockSumAverage contourFamily U (K - r.1.1.1.1)) Y)
    (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
  simp only [levelBasis_repr_apply] at h
  rw [← h, hQ]
  simp only [mulVec, dotProduct, of_apply]
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Fintype.sum_equiv (LatticeLink.equivProd.prodCongr (Equiv.refl κ)).symm _ _ fun p ↦ ?_
  change _ = (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
    (LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
      (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
        (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) *
      (levelBasis b K).repr Y (⟨p.1.1, p.1.2⟩, p.2)) : ℝ) : ℂ)
  simp only [levelBasis_repr_apply]
  push_cast
  ring

/-- **The line sums of a gauge direction whose cell averages vanish, from the rows**: as
`mulVec_torusDiffMatrix_adjointColour_towerLevelLineSum_eq_zero`, with the identity
`Q^B_{K-j}(U) D(U) ω = D(Ū^{K-j}(U)) Q'_{K-j}(U) ω` assumed only at the link of level `K - j` of
each bond `(j, y, μ)` of the levels (`hrow`), the only place where the proof reads it. -/
theorem mulVec_torusDiffMatrix_adjointColour_towerLevelLineSum_eq_zero_of_rows
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (hkK : k ≤ K) {S : Finset (ι → ZMod (towerSize L N K))}
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A}
    (hrow : ∀ ρ : LevelBond S L k Ω,
      towerBlockSumAverage contourFamily U (K - ρ.1.1.1) (gaugeDirection (Pi.single · 1) U ω)
          ⟨towerIndex L N K (K - ρ.1.1.1) ρ.1.1.2, ρ.1.2⟩ =
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - ρ.1.1.1))
          (towerGaugeAverage contourFamily U (K - ρ.1.1.1) ω)
          ⟨towerIndex L N K (K - ρ.1.1.1) ρ.1.1.2, ρ.1.2⟩)
    (hcell : ∀ c, layerCorner L k Ω c = c → towerGaugeAverage contourFamily U (K - layer k Ω c) ω
      (towerIndex L N K (K - layer k Ω c) c) = 0) :
    Q *ᵥ (torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e)) *ᵥ
      fun q ↦ ((b.repr (ω q.1) q.2 : ℝ) : ℂ)) = 0 := by
  have hD : torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e)) *ᵥ
      (fun q ↦ ((b.repr (ω q.1) q.2 : ℝ) : ℂ)) =
      -fun p ↦ ((b.repr (gaugeDirection (Pi.single · 1) U ω ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ) := by
    funext ⟨⟨x, μ⟩, α⟩
    rw [Pi.neg_apply]
    exact torusDiffMatrix_adjointColour_mulVec b hτ hb U ω x μ α
  funext ρ
  have hj : (ρ.1.1.1.1 : ℕ) ≤ K := (Nat.le_of_lt_succ ρ.1.1.1.1.2).trans hkK
  obtain ⟨hcorner, hsite, htarget, -, -⟩ := ρ.1.2
  have hLn : L ^ (ρ.1.1.1.1 : ℕ) ∣ towerSize L N K :=
    (pow_dvd_pow L (Nat.le_of_lt_succ ρ.1.1.1.1.2)).trans hgeom.pow_dvd
  have h1 : towerGaugeAverage contourFamily U (K - ρ.1.1.1.1) ω
      (towerIndex L N K (K - ρ.1.1.1.1) ρ.1.1.1.2) = 0 :=
    towerGaugeAverage_apply_eq_zero_of_layer_le isContourChoice_contourFamily U hgeom hkK hcell hj
      fun x hx ↦ by
        have h := (towerIndex_eq_iff (Nat.sub_le K _)).1 hx
        rw [Nat.sub_sub_self hj, hcorner] at h
        exact hsite x h
  have h2 : towerGaugeAverage contourFamily U (K - ρ.1.1.1.1) ω
      (towerIndex L N K (K - ρ.1.1.1.1) ρ.1.1.1.2 + Pi.single ρ.1.1.2 1) = 0 :=
    towerGaugeAverage_apply_eq_zero_of_layer_le isContourChoice_contourFamily U hgeom hkK hcell hj
      fun x hx ↦ by
        rw [← towerIndex_add_single_pow (Nat.sub_le K _) ρ.1.1.1.2 ρ.1.1.2,
          towerIndex_eq_iff (Nat.sub_le K _), Nat.sub_sub_self hj] at hx
        have hs : (Pi.single ρ.1.1.2 ((L ^ (ρ.1.1.1.1 : ℕ) : ℕ) : ZMod (towerSize L N K)) :
            ι → ZMod (towerSize L N K)) =
            (L ^ (ρ.1.1.1.1 : ℕ)) • (Pi.single ρ.1.1.2 1 : ι → ZMod (towerSize L N K)) := by
          funext ν
          by_cases hν : ν = ρ.1.1.2
          · subst hν
            simp
          · simp [hν]
        rw [hs, blockCorner_add_pow_smul_single hgeom.one_le hLn, hcorner] at hx
        exact htarget x hx
  have hg : gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - ρ.1.1.1.1))
      (towerGaugeAverage contourFamily U (K - ρ.1.1.1.1) ω)
        ⟨towerIndex L N K (K - ρ.1.1.1.1) ρ.1.1.1.2, ρ.1.1.2⟩ = 0 := by
    refine Subtype.ext ?_
    rw [coe_gaugeDirection_apply]
    simp only [LatticeLink.target]
    rw [h1, h2]
    simp
  rw [hD, mulVec_neg, Pi.neg_apply, mulVec_levelBasis_repr_towerLevelLineSum b U hQ,
    hrow ρ.1, hg]
  simp

/-- **The line sums of a gauge direction whose cell averages vanish** (T. Bałaban, CMP 99
(1985), 389, (3.115), p. 418, for the carrier's tower averages): if the print's identity
`Q^B_i(U) D(U) ω = D(Ū^i(U)) Q'_i(U) ω` holds at every level (`hL2`) and the average of the
level of every cell of a multiscale geometry vanishes at the cell, the matrix `Q` of the line
sums on the bonds of the levels annihilates the covariant differences at `Ad U` of the
coordinates of `ω`: each row reads `Q'_{K-j}(U) ω` at the two end points of its link of level
`K - j`, blocks of layers at most `j`. -/
theorem mulVec_torusDiffMatrix_adjointColour_towerLevelLineSum_eq_zero
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (hkK : k ≤ K) {S : Finset (ι → ZMod (towerSize L N K))}
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A}
    (hL2 : ∀ i ≤ K, towerBlockSumAverage contourFamily U i (gaugeDirection (Pi.single · 1) U ω) =
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i)
        (towerGaugeAverage contourFamily U i ω))
    (hcell : ∀ c, layerCorner L k Ω c = c → towerGaugeAverage contourFamily U (K - layer k Ω c) ω
      (towerIndex L N K (K - layer k Ω c) c) = 0) :
    Q *ᵥ (torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e)) *ᵥ
      fun q ↦ ((b.repr (ω q.1) q.2 : ℝ) : ℂ)) = 0 :=
  mulVec_torusDiffMatrix_adjointColour_towerLevelLineSum_eq_zero_of_rows b hτ hb U hgeom hkK hQ
    (fun _ ↦ congrFun (hL2 _ (Nat.sub_le K _)) _) hcell

end Tower

/-- **(3.115) on `N(Q')` on a domain, from the rows**: on a multiscale geometry of depth `k ≤ K`
and a domain `S` that is a union of cells, for `Q` the matrix of the print's line sums on the
bonds of the levels meeting `S`, if for every real gauge function `ω` and every bond `(j, y, μ)`
of the levels meeting `S` the identity `Q^B_{K-j}(U) D(U) ω = D(Ū^{K-j}(U)) Q'_{K-j}(U) ω` holds
at the link of level `K - j` of the bond (`hrow`), then every gauge function `v` on the fields of
`S` whose cell averages vanish has line sums of its covariant differences at `Ad U` equal to `0`.
No condition on the background beyond `hrow`. -/
theorem mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero_of_rows
    {L : ℕ} [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hkK : k ≤ K)
    (hgeom : IsMultiscaleGeometry L k Ω) {S : Finset (ι → ZMod (towerSize L N K))}
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    (hrow : ∀ (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (ρ : LevelBond S L k Ω),
      towerBlockSumAverage contourFamily U (K - ρ.1.1.1) (gaugeDirection (Pi.single · 1) U ω)
          ⟨towerIndex L N K (K - ρ.1.1.1) ρ.1.1.2, ρ.1.2⟩ =
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - ρ.1.1.1))
          (towerGaugeAverage contourFamily U (K - ρ.1.1.1) ω)
          ⟨towerIndex L N K (K - ρ.1.1.1) ρ.1.1.2, ρ.1.2⟩)
    (v : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → ℂ)
    (hv : averageOn S L k Ω (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
      contourFamily k Ω U c z (selfAdjoint.adjointColour b τ hτ hb))) *ᵥ v = 0) :
    Q.submatrix id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) *ᵥ
      ((torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))).submatrix
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} →
          (ι → ZMod (towerSize L N K)) × κ) *ᵥ v) = 0 := by
  set w := Function.extend (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} →
    (ι → ZMod (towerSize L N K)) × κ) v 0 with hw
  have hw_out : ∀ q : (ι → ZMod (towerSize L N K)) × κ, q.1 ∉ S → w q = 0 := fun q h ↦ by
    rw [hw, Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ h (hi ▸ i.2), Pi.zero_apply]
  set ωR : (ι → ZMod (towerSize L N K)) → selfAdjoint A := fun x ↦ ∑ a, (w (x, a)).re • b a
    with hωR
  set ωI : (ι → ZMod (towerSize L N K)) → selfAdjoint A := fun x ↦ ∑ a, (w (x, a)).im • b a
    with hωI
  have hrR : ∀ x a, b.repr (ωR x) a = (w (x, a)).re := fun x a ↦ by
    simp only [hωR, b.repr_sum_self]
  have hrI : ∀ x a, b.repr (ωI x) a = (w (x, a)).im := fun x a ↦ by
    simp only [hωI, b.repr_sum_self]
  have hRS : ∀ x, x ∉ S → ωR x = 0 := fun x hx ↦ by
    simp only [hωR]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hw_out (x, a) hx, Complex.zero_re, zero_smul]
  have hIS : ∀ x, x ∉ S → ωI x = 0 := fun x hx ↦ by
    simp only [hωI]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hw_out (x, a) hx, Complex.zero_im, zero_smul]
  have hwRI : w = (fun q ↦ ((b.repr (ωR q.1) q.2 : ℝ) : ℂ)) +
      Complex.I • fun q ↦ ((b.repr (ωI q.1) q.2 : ℝ) : ℂ) := by
    funext q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrR, hrI, mul_comm Complex.I]
    exact (Complex.re_add_im (w q)).symm
  -- the cell averages in coordinates
  have hav : ∀ (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A)
      (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c → ∀ a : κ,
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb)) *ᵥ
        fun q ↦ ((b.repr (ω q.1) q.2 : ℝ) : ℂ)) (c, a) =
        (((L : ℝ) ^ (Fintype.card ι * layer k Ω c) *
          b.repr (towerGaugeAverage contourFamily U (K - layer k Ω c) ω
            (towerIndex L N K (K - layer k Ω c) c)) a : ℝ) : ℂ) := by
    intro ω c hc a
    have h := congrArg (fun z : EuclideanSpace ℂ κ ↦ z a)
      (towerGaugeAverage_toLp_eq_cellKernelMatrix_mulVec b τ hτ hb isContourChoice_contourFamily
        hgeom hkK U hc ω)
    simp only [PiLp.smul_apply, euclideanField, Complex.real_smul] at h
    have hm : (((L : ℝ) ^ (Fintype.card ι * layer k Ω c) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _).ne'
    rw [Complex.ofReal_mul, h, Complex.ofReal_inv, mul_inv_cancel_left₀ hm]
  have key : ∀ x y : ℝ, (x : ℂ) + Complex.I * (y : ℂ) = 0 → x = 0 ∧ y = 0 := fun x y h ↦
    ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
  -- the cell averages of the real and imaginary fields vanish
  have hcellOf : ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      (∀ x, x ∉ S → ω x = 0) →
      (∀ c, layerCorner L k Ω c = c → c ∈ S → ∀ a,
        (L : ℝ) ^ (Fintype.card ι * layer k Ω c) *
          b.repr (towerGaugeAverage contourFamily U (K - layer k Ω c) ω
            (towerIndex L N K (K - layer k Ω c) c)) a = 0) →
      ∀ c, layerCorner L k Ω c = c → towerGaugeAverage contourFamily U (K - layer k Ω c) ω
        (towerIndex L N K (K - layer k Ω c) c) = 0 := by
    intro ω hωS hQω c hc
    by_cases hcS : c ∈ S
    · apply b.repr.injective
      ext a
      rw [map_zero, Finsupp.zero_apply]
      exact (mul_eq_zero.1 (hQω c hc hcS a)).resolve_left
        (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _).ne'
    · refine towerGaugeAverage_apply_eq_zero_of_cell isContourChoice_contourFamily U
        (Nat.sub_le K _) _ fun x hx ↦ hωS x fun hxS ↦ hcS ?_
      have h := (towerIndex_eq_iff (Nat.sub_le K _)).1 hx
      rw [Nat.sub_sub_self ((layer_le k Ω c).trans hkK)] at h
      have hxc : layerCorner L k Ω x = c :=
        (layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc).2 h
      exact hxc ▸ hS x hxS
  have hQRI : ∀ c, layerCorner L k Ω c = c → c ∈ S → ∀ a,
      (L : ℝ) ^ (Fintype.card ι * layer k Ω c) *
          b.repr (towerGaugeAverage contourFamily U (K - layer k Ω c) ωR
            (towerIndex L N K (K - layer k Ω c) c)) a = 0 ∧
        (L : ℝ) ^ (Fintype.card ι * layer k Ω c) *
          b.repr (towerGaugeAverage contourFamily U (K - layer k Ω c) ωI
            (towerIndex L N K (K - layer k Ω c) c)) a = 0 := by
    intro c hc hcS a
    have e : (averageOn S L k Ω (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
        contourFamily k Ω U c z (selfAdjoint.adjointColour b τ hτ hb))) *ᵥ v) ⟨(c, a), hc, hcS⟩ =
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb)) *ᵥ w) (c, a) := by
      rw [hw, ← Matrix.submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective]
      rfl
    have h0 := congrFun hv ⟨(c, a), hc, hcS⟩
    rw [e, Pi.zero_apply, hwRI, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hav ωR c hc a, hav ωI c hc a] at h0
    exact key _ _ h0
  have hR := mulVec_torusDiffMatrix_adjointColour_towerLevelLineSum_eq_zero_of_rows b hτ hb U
    hgeom hkK hQ (hrow ωR) (hcellOf ωR hRS fun c hc hcS a ↦ (hQRI c hc hcS a).1)
  have hI := mulVec_torusDiffMatrix_adjointColour_towerLevelLineSum_eq_zero_of_rows b hτ hb U
    hgeom hkK hQ (hrow ωI) (hcellOf ωI hIS fun c hc hcS a ↦ (hQRI c hc hcS a).2)
  have hDw : Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
      ((torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))).submatrix
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} →
          (ι → ZMod (towerSize L N K)) × κ) *ᵥ v) 0 =
      torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e)) *ᵥ w := by
    funext p
    by_cases hp : p.1.1 ∈ S ∨ p.1.1 + Pi.single p.1.2 1 ∈ S
    · refine (Subtype.val_injective.extend_apply _ _ (⟨p, hp⟩ : BondOn S κ)).trans ?_
      rw [hw, ← Matrix.submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective]
      rfl
    · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hp (hi ▸ i.2), Pi.zero_apply]
      symm
      simp only [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases h0 : q.1 = p.1.1
      · rw [hw_out q (by rw [h0]; exact fun h ↦ hp (Or.inl h)), mul_zero]
      · by_cases h1 : q.1 = p.1.1 + Pi.single p.1.2 1
        · rw [hw_out q (by rw [h1]; exact fun h ↦ hp (Or.inr h)), mul_zero]
        · rw [torusDiffMatrix_apply_eq_zero _ h0 h1, zero_mul]
  rw [Matrix.submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective, hDw, hwRI, mulVec_add,
    mulVec_smul, mulVec_add, mulVec_smul, hR, hI, smul_zero, add_zero]

/-- Said first: the print's averages `Q_j(U)` of (3.15) and `Q'_j(U)` of (3.18)–(3.19) (T.
Bałaban, CMP 99 (1985), 389, p. 393) are read as the carrier's tower averages with the contour
family, the averages of the cells as the cell matrix of their kernels; the operators are on
the fields of a domain `S` with Dirichlet conditions on `Sᶜ` (p. 417), `S` a union of cells (the
corner of the cell of a site of `S` is in `S`). WEAKER THAN THE PRINT: the kernel consequence of
(3.115), not the identity; the loops of every level of the background within `r₀` of `1`
(`TowerLoopsNear`) in the place of (3.35), `r₀` chosen after `ι`, the algebra and `L`.

**CMP 99 (3.115) on `N(Q')` on a domain** (p. 418: "the average QA are invariant with respect
to gauge transformations λ satisfying Q'λ = 0, i.e. λ ∈ N(Q')"; p. 420, the second equality of
(3.121)): there is `r₀ > 0` such that on every tower, at every background whose loops of every
level are within `r₀` of `1`, on every multiscale geometry of depth `k ≤ K` and every domain `S`
that is a union of cells, for `Q` the matrix of the print's line sums on the bonds of the levels
meeting `S` and every gauge function `v` on the fields of `S` (complex coordinates in the basis
`b`) whose cell averages vanish (`averageOn S … Q'(U) v = 0`), the line sums of its covariant
differences at `Ad U` on the `1`-forms of `S` vanish: the premise `h3115` of
`landau_mul_torusDiff_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero`. -/
theorem exists_mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero
    {L : ℕ} [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ r₀ > 0, ∀ (N K : ℕ) [NeZero N]
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      TowerLoopsNear A L N K r₀ U → ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      k ≤ K → IsMultiscaleGeometry L k Ω → ∀ S : Finset (ι → ZMod (towerSize L N K)),
      (∀ x ∈ S, layerCorner L k Ω x ∈ S) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ v : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → ℂ,
      averageOn S L k Ω (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
          contourFamily k Ω U c z (selfAdjoint.adjointColour b τ hτ hb))) *ᵥ v = 0 →
      Q.submatrix id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) *ᵥ
        ((torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))).submatrix
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} →
            (ι → ZMod (towerSize L N K)) × κ) *ᵥ v) = 0 := by
  obtain ⟨r₀, hr₀, H⟩ := exists_towerBlockSumAverage_gaugeDirection (ι := ι) (A := A) (L := L)
  exact ⟨r₀, hr₀, fun N K _ U hU k Ω hkK hgeom S hS Q hQ v hv ↦
    mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero_of_rows b hτ hb U hkK hgeom hS
      hQ (fun ω _ ↦ congrFun (H N K U hU isContourChoice_contourFamily (Nat.sub_le K _) ω).1 _)
      v hv⟩

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.mulVec_torusDiffMatrix_adjointColour_towerLevelLineSum_eq_zero_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mulVec_torusDiffMatrix_adjointColour_towerLevelLineSum_eq_zero_of_rows

/-- info:
'LatticeGauge.Multiscale.mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero_of_rows
