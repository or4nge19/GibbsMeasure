/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FlatSectorColumn
public import GibbsMeasure.Model.LatticeGauge.TowerLineJet

/-!
# The centred constant curvature background: a frame of the sector column at every flux

The centred sector column `C(N, s)` of the charge sector block at the constant curvature
background `U_s = curvatureBackground L N K t₀ θ c s` is read on the finest torus of side
`M = L^K N`, and `U_s` is the field of the cover `ℤ^ι` only at the fluxes `s` quantized on that
torus: at other fluxes the seam of the fundamental domain `[0, M)^ι` runs next to the origin
column, whose negative neighbours sit at lifts `M - 1` (`torusCurvatureField_corner`). A jet of the
column in `s` needs ONE family defined at every small `s`. This file gives the background of that
family on a FIXED side: the curvature background of twist `c - θ(a, ·)` translated by the half
period `a = ⌊M / 2⌋ 𝟙`, whose seam is antipodal to the origin.

* `torusCurvatureField_torusCast_add_of_mem`: for an integer shift `a` and a link `(z, μ)` of `ℤ^ι`
  with `z + a`, `z + a + e_μ` in `[0, M)^ι`, the torus field of twist `c - θ(a, ·)` at the class of
  `(z + a, μ)` is `B_{θ,c}(z, μ) = θ(z, e_μ) + c_μ`, at every curvature, with no quantization;
* `centredCurvatureBackground`: the translated background `W_s`;
* `centredCurvatureBackground_apply_of_valMinAbs`: **near the origin `W_s` is the field of the
  cover at every flux**: on a link whose site has centred lift `ẑ` with `2 (|ẑ_a| + 1) < M`,
  `W_s = exp (i s B_{θ,c}(ẑ, μ) t₀)`;
* `centredCurvatureBackground_zero`, `eventually_towerLoopsNear_centredCurvatureBackground`:
  `W_0 = 1`, and for every `r > 0` the loops of every level of `W_s` are within `r` of `1` for `s`
  near `0` (the neighbourhood depends on the side).

**Locality in the background** (one radius for all volumes), for a family `S j` of link sets
closed under reading (`towerIndexBall_mem_of_mem_blockAverageReadLinks`: the balls around the
sites of a fine site):

* `exists_towerConstraint_gaussianStepMatrix_apply_congr`: two backgrounds with loops near `1`
  that agree on `S K` have the same entries of the composed constraint `Q_k` at every coarse
  coordinate whose link lies in `S (K - k)` (`towerAverageDeriv_apply_congr`);
* `exists_towerConstraint_gaussianStepMatrix_apply_congr_of_mem`: the same for the whole column
  of a finest coordinate `y` when `S (K - k)` contains the links at whose ends lie the sites of
  the level `K - k` of the ends of the link of `y`;
* `towerHessianMatrix_add_towerSlice_apply_congr`: the entry of the block `H + Sᵀ S` between two
  finest coordinates is the same at two backgrounds that agree on the plaquettes of their links
  and whose composed constraints have the same two columns (`towerHessianMatrix_apply_congr`; the
  axial slices do not depend on the background);
* `exists_fromBlocks_towerHessianMatrix_apply_congr`: **the saddle matrix
  `[[H + Sᵀ S, Qᵀ], [-Q, 0]]`**: its entry between two indices read inside `S` (a coarse
  coordinate with link in `S (K - k)`; a finest coordinate whose plaquettes lie in `S K` and whose
  near coarse links of every level `K - m`, `m ≤ k`, lie in `S (K - m)`) is the same at two
  backgrounds with loops near `1` that agree on `S K`.

At the quantized fluxes the field `U_s` of every side is the field of the cover at every lift
(`lineField_torusCurvatureField_torusCast_of_isLinkQuantizedAlong`), so near the origin it agrees
with `W_s` of any fixed side. The chart indices of the centred column are read inside a ball
family of radii independent of the side (`exists_fromBlocks_towerHessianMatrix_chart_apply_congr`,
`SectorColumnBall`); the comparison of the column at `U_s` with the column at `W_s` through the two
covers is `exists_fromBlocks_curvatureBackground_chart_eq_centred` (`SectorColumnChain`) and, with
the phases, `eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred`; the
analyticity of the entries at `W_s` in `s` and the jet of the column are in `TowerAnalyticFamily`
and `SectorColumnFrame` (`exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred`).
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

section Frame

variable {ι : Type*} [DecidableEq ι]

/-- **The torus field on a shifted fundamental domain is the field of the cover**, at every
curvature, with no quantization: for an integer shift `a` and a link `l = (z, μ)` of `ℤ^ι` with
`z + a` and `z + a + e_μ` in `[0, M)^ι`, the torus field of twist `c - θ(a, ·)` at the class of
`(z + a, μ)` is `B_{θ,c}(z, μ) = θ(z, e_μ) + c_μ`: the lift of the site is `z + a`, the link
does not wrap, and `θ(a, e_μ)` is absorbed by the twist. -/
theorem torusCurvatureField_torusCast_add_of_mem {M : ℕ} [NeZero M]
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (a : ι → ℤ) (l : LatticeLink (ι → ℤ) ι)
    (h₀ : ∀ i, 0 ≤ l.site i + a i) (h₁ : ∀ i, l.site i + a i + 1 < M) :
    torusCurvatureField M θ (fun μ ↦ c μ - θ a (Pi.single μ 1)) 0
        ⟨ZMod.torusCast M (l.site + a), l.dir⟩ = linearCurvatureField θ c l := by
  obtain ⟨z, μ⟩ := l
  dsimp only at h₀ h₁
  have hl : ZMod.torusLift (ZMod.torusCast M (z + a)) = z + a :=
    ZMod.torusLift_torusCast_of_mem M (fun i ↦ h₀ i) (fun i ↦ by
      have := h₁ i; simp only [Pi.add_apply]; omega)
  have ht : ZMod.torusLift (ZMod.torusCast M (z + a) + Pi.single μ 1) =
      z + a + Pi.single μ 1 := by
    rw [← ZMod.torusCast_single, ← map_add]
    refine ZMod.torusLift_torusCast_of_mem M (fun i ↦ ?_) (fun i ↦ ?_)
    · have := h₀ i
      by_cases hi : i = μ
      · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hi]; omega
    · have := h₁ i
      by_cases hi : i = μ
      · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hi]; omega
  have hw : torusWrap (⟨ZMod.torusCast M (z + a), μ⟩ : LatticeLink (ι → ZMod M) ι) = 0 := by
    simp only [torusWrap, LatticeLink.target_mk, hl, ht]
    abel
  simp only [torusCurvatureField]
  rw [hw, hl]
  simp only [linearCurvatureField, map_zero, AddMonoidHom.zero_apply, map_add,
    AddMonoidHom.add_apply]
  ring

end Frame

section Centred

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  [NeZero L] [NeZero N]

variable (L N K) in
/-- **The centred constant curvature background** of curvature `s θ` and twist `s c` on the
finest torus `(ℤ/M)^ι`, `M = L^K N`: the background `curvatureBackground` of twist
`s (c - θ(a, ·))`, translated by `a = ⌊M / 2⌋ 𝟙` (`fieldShift`). Its seam is antipodal to the
origin: near the origin it is the constant curvature field `exp (i s B_{θ,c} t₀)` of the cover at
the centred lift, at EVERY `s`, with no flux quantization
(`centredCurvatureBackground_apply_of_valMinAbs`). -/
noncomputable def centredCurvatureBackground (t₀ : selfAdjoint A)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s : ℝ) :
    LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
  fieldShift (ZMod.torusCast (towerSize L N K) fun _ ↦ ((towerSize L N K / 2 : ℕ) : ℤ))
    (curvatureBackground L N K t₀ θ
      (fun μ ↦ c μ - θ (fun _ ↦ ((towerSize L N K / 2 : ℕ) : ℤ)) (Pi.single μ 1)) s)

omit [Fintype ι] in
/-- **Near the origin the centred background is the field of the cover, at every flux**: on a
link whose site has centred lift `ẑ` with `2 (|ẑ_a| + 1) < M` in every coordinate, the centred
background is `exp (i s B_{θ,c}(ẑ, μ) t₀)`, `B_{θ,c}(z, μ) = θ(z, e_μ) + c_μ`
(`torusCurvatureField_torusCast_add_of_mem`). -/
theorem centredCurvatureBackground_apply_of_valMinAbs (t₀ : selfAdjoint A)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s : ℝ)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (hl : ∀ a, 2 * (|(l.site a).valMinAbs| + 1) < towerSize L N K) :
    centredCurvatureBackground L N K t₀ θ c s l =
      lineField t₀ (s • linearCurvatureField θ c) ⟨fun a ↦ (l.site a).valMinAbs, l.dir⟩ := by
  have hzl : ZMod.torusCast (towerSize L N K) (fun i ↦ (l.site i).valMinAbs) = l.site :=
    ZMod.torusCast_valMinAbs _ l.site
  have h₀ : ∀ i, 0 ≤ (l.site i).valMinAbs + ((towerSize L N K / 2 : ℕ) : ℤ) := fun i ↦ by
    have h1 := hl i
    have h2 := neg_abs_le (l.site i).valMinAbs
    omega
  have h₁ : ∀ i, (l.site i).valMinAbs + ((towerSize L N K / 2 : ℕ) : ℤ) + 1 <
      towerSize L N K := fun i ↦ by
    have h1 := hl i
    have h2 := le_abs_self (l.site i).valMinAbs
    omega
  have key := torusCurvatureField_torusCast_add_of_mem (M := towerSize L N K) θ c
    (fun _ ↦ ((towerSize L N K / 2 : ℕ) : ℤ)) ⟨fun i ↦ (l.site i).valMinAbs, l.dir⟩ h₀ h₁
  dsimp only at key
  have hT := torusCurvatureField_smul (towerSize L N K) s θ
    (fun μ ↦ c μ - θ (fun _ ↦ ((towerSize L N K / 2 : ℕ) : ℤ)) (Pi.single μ 1)) 0
  rw [smul_zero] at hT
  have hsite : l.site + ZMod.torusCast (towerSize L N K)
      (fun _ ↦ ((towerSize L N K / 2 : ℕ) : ℤ)) = ZMod.torusCast (towerSize L N K)
        ((fun i ↦ (l.site i).valMinAbs) + fun _ ↦ ((towerSize L N K / 2 : ℕ) : ℤ)) := by
    rw [map_add, hzl]
  simp only [centredCurvatureBackground, fieldShift_apply, curvatureBackground, lineField, hsite]
  rw [hT, Pi.smul_apply, key, Pi.smul_apply]

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- At the flux `0` the centred background is the flat background `1`. -/
theorem centredCurvatureBackground_zero (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) : centredCurvatureBackground L N K t₀ θ c 0 = 1 := by
  funext l
  simp only [centredCurvatureBackground, fieldShift_apply, curvatureBackground_zero,
    Pi.one_apply]

/-- **Near the flux `0` the loops of the centred background are near `1`**: for every `r > 0`,
for `s` near `0` the loops of every level of `centredCurvatureBackground L N K t₀ θ c s` are
within `r` of `1` (its links `exp (s i T t₀)` are analytic in `s`, and it is `1` at `s = 0`;
`eventually_towerLoopsNear`). The neighbourhood depends on the side. -/
theorem eventually_towerLoopsNear_centredCurvatureBackground (t₀ : selfAdjoint A)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      TowerLoopsNear A L N K r (centredCurvatureBackground L N K t₀ θ c s) := by
  refine eventually_towerLoopsNear (fun l ↦ ?_) (centredCurvatureBackground_zero t₀ θ c) hr
  simp only [centredCurvatureBackground, fieldShift_apply, coe_curvatureBackground_apply]
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticAt_id.smul analyticAt_const)

end Centred

section Locality

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

/-- **Locality in the background of the composed constraint**, with one radius for all volumes:
there is `r > 0` such that on every tower, for a family `S j` of link sets closed under reading
and two backgrounds whose loops of every level are within `r` of `1` and which agree on `S K`, the
entry of `Q_k = Matrix.towerConstraint (gaussianStepMatrix b ·) k` between a coordinate of the
level `K - k` whose link lies in `S (K - k)` and any coordinate of the finest level is the same
at the two backgrounds (`exists_towerConstraint_gaussianStepMatrix_uniform`,
`levelBasis_repr_apply`, `towerAverageDeriv_apply_congr`). -/
theorem exists_towerConstraint_gaussianStepMatrix_apply_congr
    (b : Module.Basis κ ℝ (selfAdjoint A)) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N] {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)},
      (∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) →
      ∀ U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        TowerLoopsNear A L N K r U → TowerLoopsNear A L N K r U' → (∀ l ∈ S K, U l = U' l) →
        ∀ k ≤ K, ∀ c : levelCoordIndex ι κ L N (K - k), c.1 ∈ S (K - k) →
          ∀ y : levelCoordIndex ι κ L N K,
            Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
                (gaussianStepMatrix b U) k c y =
              Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
                (gaussianStepMatrix b U') k c y := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerConstraint_gaussianStepMatrix_uniform (ι := ι) (L := L) b
  obtain ⟨r₂, hr₂, H₂⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ S hS U U' hU hU' hUU k hk c hc y ↦ ?_⟩
  have hle : ∀ {V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {r : ℝ},
      TowerLoopsNear A L N K (min r₁ r₂) V → min r₁ r₂ ≤ r → TowerLoopsNear A L N K r V :=
    fun hV hr i hi c t ht ↦ (hV i hi c t ht).trans_le hr
  have hd : DifferentiableAt ℝ (levelCoord U (K - k)) 0 :=
    (analyticAt_levelCoord U hr₂ (fun hf h₀ ↦ H₂ hf h₀) (hle hU (min_le_right _ _))
      (Nat.sub_le K k)).differentiableAt
  have hd' : DifferentiableAt ℝ (levelCoord U' (K - k)) 0 :=
    (analyticAt_levelCoord U' hr₂ (fun hf h₀ ↦ H₂ hf h₀) (hle hU' (min_le_right _ _))
      (Nat.sub_le K k)).differentiableAt
  have e := towerAverageDeriv_apply_congr (Y := levelBasis b K y) (Y' := levelBasis b K y) hS hUU
    (fun _ _ ↦ rfl) (Nat.sub_le K k) hd hd' hc
  rw [H₁ N K U (hle hU (min_le_left _ _)) k hk, H₁ N K U' (hle hU' (min_le_left _ _)) k hk,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, levelBasis_repr_apply,
    levelBasis_repr_apply]
  exact congrArg (fun Z ↦ b.repr Z c.2) e

/-- **The columns of the composed constraint are local in the background**: with the radius of
`exists_towerConstraint_gaussianStepMatrix_apply_congr`, if `S (K - k)` contains every link of the
level `K - k` at whose ends lie the sites of the level `K - k` of the two ends of the link of a
finest coordinate `y`, then the column `y` of `Q_k` is the same at two backgrounds that agree on
`S K` (off those links both entries vanish, `towerConstraint_gaussianStepMatrix_apply_eq_zero`). -/
theorem exists_towerConstraint_gaussianStepMatrix_apply_congr_of_mem
    (b : Module.Basis κ ℝ (selfAdjoint A)) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N] {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)},
      (∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) →
      ∀ U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        TowerLoopsNear A L N K r U → TowerLoopsNear A L N K r U' → (∀ l ∈ S K, U l = U' l) →
        ∀ k ≤ K, ∀ y : levelCoordIndex ι κ L N (K - 0),
          (∀ c : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι,
            towerIndex L N (K - 0) (K - k) y.1.site ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - k)))) →
            towerIndex L N (K - 0) (K - k) (y.1.site + Pi.single y.1.dir 1) ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - k)))) →
            c ∈ S (K - k)) →
          ∀ c : levelCoordIndex ι κ L N (K - k),
            Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
                (gaussianStepMatrix b U) k c y =
              Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
                (gaussianStepMatrix b U') k c y := by
  obtain ⟨r, hr, H⟩ := exists_towerConstraint_gaussianStepMatrix_apply_congr (ι := ι) (L := L) b
  refine ⟨r, hr, fun N K _ S hS U U' hU hU' hUU k hk y hy c ↦ ?_⟩
  by_cases hc : towerIndex L N (K - 0) (K - k) y.1.site ∈
        ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
          Finset (ι → ZMod (towerSize L N (K - k)))) ∧
      towerIndex L N (K - 0) (K - k) (y.1.site + Pi.single y.1.dir 1) ∈
        ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
          Finset (ι → ZMod (towerSize L N (K - k))))
  · exact H N K hS U U' hU hU' hUU k hk c (hy c.1 hc.1 hc.2) y
  · rw [not_and_or] at hc
    rw [towerConstraint_gaussianStepMatrix_apply_eq_zero b U hk c y hc,
      towerConstraint_gaussianStepMatrix_apply_eq_zero b U' hk c y hc]

open scoped Matrix in
/-- **Locality in the background of the block `H + Sᵀ S`**: the entry of
`towerHessianMatrix b τ univ U k 0 + Sᵀ S` (`S` the composed slice of the axial slices) between
two finest coordinates `y`, `y'` is the same at two backgrounds `U`, `U'` that agree on the four
links of every plaquette containing the link of `y` or of `y'` (`towerHessianMatrix_apply_congr`)
and whose composed constraints `Q_m`, `m ≤ k`, have the same columns `y` and `y'` (the axial
slices do not depend on the background, so the columns `y`, `y'` of `S` agree). -/
theorem towerHessianMatrix_add_towerSlice_apply_congr (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (htr : ∀ a b, τ (a * b) = τ (b * a)) (o : List ι) {N K : ℕ} [NeZero N]
    (U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ}
    (y y' : levelCoordIndex ι κ L N (K - 0))
    (hH : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (y.1 ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩] ∨
      y'.1 ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩]) →
      ∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩],
        U l = U' l)
    (hQ : ∀ m ≤ k, ∀ c : levelCoordIndex ι κ L N (K - m),
      Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) m c y =
        Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U') m c y ∧
      Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) m c y' =
        Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U') m c y') :
    (towerHessianMatrix b τ Finset.univ U k 0 +
      (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U)
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)ᵀ *
      Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U)
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)
      y y' =
    (towerHessianMatrix b τ Finset.univ U' k 0 +
      (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U')
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)ᵀ *
      Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U')
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)
      y y' := by
  have hcol : ∀ x : levelCoordIndex ι κ L N (K - 0),
      (∀ m ≤ k, ∀ c : levelCoordIndex ι κ L N (K - m),
        Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U) m c x =
          Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U') m c x) →
      ∀ g, Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
          (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k g x =
        Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U') (levelAxialSlice ι κ L N K o k 0)
          (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k g x := by
    intro x hx g
    rcases g with g | ⟨j, g⟩
    · simp only [Matrix.towerSlice, Matrix.fromRows_apply_inl]
    · simp only [Matrix.towerSlice, Matrix.fromRows_apply_inr, Matrix.of_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [hx ((j : ℕ) + 1) j.2 c]
  rw [Matrix.add_apply, Matrix.add_apply]
  refine congrArg₂ (· + ·) (towerHessianMatrix_apply_congr b τ htr Finset.univ U U' k y y'
    fun p _ ↦ hH p) ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [hcol y (fun m hm c ↦ (hQ m hm c).1) g, hcol y' (fun m hm c ↦ (hQ m hm c).2) g]

open scoped Matrix in
/-- **Locality in the background of the saddle matrix**: there is `r > 0` such that on every
tower, for a family `S j` of link sets closed under reading and two backgrounds with loops of every
level within `r` of `1` that agree on `S K`, the entry of `Σ = [[H + Sᵀ S, Qᵀ], [-Q, 0]]` between
two indices is the same at the two backgrounds when each index is *read inside `S`*: a coarse
coordinate of the level `K - k` whose link lies in `S (K - k)`, or a finest coordinate `y` such
that `S K` contains the links of every plaquette containing the link of `y` and, for every
`m ≤ k`, `S (K - m)` contains every link of the level `K - m` at whose ends lie the sites of the
level `K - m` of the ends of the link of `y`
(`exists_towerConstraint_gaussianStepMatrix_apply_congr`,
`exists_towerConstraint_gaussianStepMatrix_apply_congr_of_mem`,
`towerHessianMatrix_add_towerSlice_apply_congr`). -/
theorem exists_fromBlocks_towerHessianMatrix_apply_congr (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (htr : ∀ a b, τ (a * b) = τ (b * a)) (o : List ι) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N] {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)},
      (∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) →
      ∀ U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        TowerLoopsNear A L N K r U → TowerLoopsNear A L N K r U' → (∀ l ∈ S K, U l = U' l) →
        ∀ k ≤ K, ∀ i j : levelCoordIndex ι κ L N (K - 0) ⊕ levelCoordIndex ι κ L N (K - k),
          (∀ x ∈ [i, j], Sum.elim (fun y : levelCoordIndex ι κ L N (K - 0) ↦
              (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                y.1 ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι),
                  ⟨p.site, p.dir2⟩, ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
                  ⟨p.site + Pi.single p.dir2 1, p.dir1⟩] →
                ∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι),
                  ⟨p.site, p.dir2⟩, ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
                  ⟨p.site + Pi.single p.dir2 1, p.dir1⟩], l ∈ S K) ∧
              ∀ m ≤ k, ∀ c : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι,
                towerIndex L N (K - 0) (K - m) y.1.site ∈
                    ({c.site, c.site + Pi.single c.dir 1} :
                      Finset (ι → ZMod (towerSize L N (K - m)))) →
                towerIndex L N (K - 0) (K - m) (y.1.site + Pi.single y.1.dir 1) ∈
                    ({c.site, c.site + Pi.single c.dir 1} :
                      Finset (ι → ZMod (towerSize L N (K - m)))) →
                c ∈ S (K - m))
            (fun c : levelCoordIndex ι κ L N (K - k) ↦ c.1 ∈ S (K - k)) x) →
          Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 +
              (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
                (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
                (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)ᵀ *
              Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
                (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
                (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)
            (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
              (gaussianStepMatrix b U) k)ᵀ
            (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
              (gaussianStepMatrix b U) k) 0 i j =
          Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U' k 0 +
              (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
                (gaussianStepMatrix b U') (levelAxialSlice ι κ L N K o k 0)
                (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)ᵀ *
              Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
                (gaussianStepMatrix b U') (levelAxialSlice ι κ L N K o k 0)
                (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)
            (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
              (gaussianStepMatrix b U') k)ᵀ
            (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
              (gaussianStepMatrix b U') k) 0 i j := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerConstraint_gaussianStepMatrix_apply_congr (ι := ι) (L := L) b
  obtain ⟨r₂, hr₂, H₂⟩ :=
    exists_towerConstraint_gaussianStepMatrix_apply_congr_of_mem (ι := ι) (L := L) b
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ S hS U U' hU hU' hUU k hk i j hij ↦ ?_⟩
  have hle : ∀ {V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {r : ℝ},
      TowerLoopsNear A L N K (min r₁ r₂) V → min r₁ r₂ ≤ r → TowerLoopsNear A L N K r V :=
    fun hV hr i hi c t ht ↦ (hV i hi c t ht).trans_le hr
  have hQ : ∀ c : levelCoordIndex ι κ L N (K - k), c.1 ∈ S (K - k) →
      ∀ y : levelCoordIndex ι κ L N (K - 0),
        Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U) k c y =
          Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U') k c y := fun c hc y ↦
    H₁ N K hS U U' (hle hU (min_le_left _ _)) (hle hU' (min_le_left _ _)) hUU k hk c hc y
  have hY : ∀ y : levelCoordIndex ι κ L N (K - 0),
      (∀ m ≤ k, ∀ c : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι,
        towerIndex L N (K - 0) (K - m) y.1.site ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N (K - m)))) →
        towerIndex L N (K - 0) (K - m) (y.1.site + Pi.single y.1.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N (K - m)))) →
        c ∈ S (K - m)) →
      ∀ m ≤ k, ∀ c : levelCoordIndex ι κ L N (K - m),
        Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U) m c y =
          Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U') m c y := fun y hy m hm c ↦
    H₂ N K hS U U' (hle hU (min_le_right _ _)) (hle hU' (min_le_right _ _)) hUU m
      (hm.trans hk) y (hy m hm) c
  have hi := hij i (List.mem_cons_self ..)
  have hj := hij j (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rcases i with y | c <;> rcases j with y' | c'
  · simp only [Matrix.fromBlocks_apply₁₁]
    exact towerHessianMatrix_add_towerSlice_apply_congr b τ htr o U U' y y'
      (fun p hp l hl ↦ hUU l (hp.elim (fun h ↦ hi.1 p h l hl) (fun h ↦ hj.1 p h l hl)))
      (fun m hm c ↦ ⟨hY y hi.2 m hm c, hY y' hj.2 m hm c⟩)
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply]
    exact hQ c' hj y
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
    rw [hQ c hi y']
  · simp only [Matrix.fromBlocks_apply₂₂]

end Locality

end LatticeGauge

/-- info:
'LatticeGauge.torusCurvatureField_torusCast_add_of_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusCurvatureField_torusCast_add_of_mem

/-- info:
'LatticeGauge.centredCurvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.centredCurvatureBackground

/-- info:
'LatticeGauge.centredCurvatureBackground_apply_of_valMinAbs' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.centredCurvatureBackground_apply_of_valMinAbs

/-- info:
'LatticeGauge.centredCurvatureBackground_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.centredCurvatureBackground_zero

/-- info:
'LatticeGauge.eventually_towerLoopsNear_centredCurvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventually_towerLoopsNear_centredCurvatureBackground

/-- info:
'LatticeGauge.exists_towerConstraint_gaussianStepMatrix_apply_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerConstraint_gaussianStepMatrix_apply_congr

/-- info:
'LatticeGauge.exists_towerConstraint_gaussianStepMatrix_apply_congr_of_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerConstraint_gaussianStepMatrix_apply_congr_of_mem

/-- info:
'LatticeGauge.towerHessianMatrix_add_towerSlice_apply_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_add_towerSlice_apply_congr

/-- info:
'LatticeGauge.exists_fromBlocks_towerHessianMatrix_apply_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fromBlocks_towerHessianMatrix_apply_congr
