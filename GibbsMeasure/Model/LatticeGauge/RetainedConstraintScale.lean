/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintC
public import GibbsMeasure.Model.LatticeGauge.TowerStep
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexAxialBall
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegionDomain
public import GibbsMeasure.Model.LatticeGauge.LocalCoulombGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatMinimizer
public import GibbsMeasure.Model.LatticeGauge.BlockSumChart
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence
public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.ClosedBall

/-!
# The scale of the retained rows: no uniform right inverse at constant spacing; the layered chart

`exists_linearizingChange_structureNewCoordC_curlBall` (`RetainedConstraintC`) straightens the
normalised retained rows `Φ(Z)_j = (L^{K-j} η)⁻¹ Q_{K-j}(U, Z)` on the curl-aware space at the
constant spacing `η` (`torusCurlScaling`: `‖Z‖ ≤ r` iff `‖Z(l)‖ ≤ r η` and `‖curl Z(p)‖ ≤ r η²`),
for every right inverse `h` of `Φ′(0)` with `‖h‖ ≤ η′`, on the ball of radius
`min (r / 8) (1 / (4 (24 M / r²) η′ + 1))`. CMP 102b (157) (F.md:87–91, Proposition 3 at `U₀ = 1`)
needs this with the source `H` and a radius independent of the depth. This file shows that the
constant-spacing space cannot carry it: at the trivial background the finest level reads the field
itself, so every right inverse lifts a unit datum on one link of a finest plaquette whose other
links carry the datum `0`; that plaquette has curl `η`, of weight `η⁻²`.

* `fderiv_towerNewCoordC_one_self`: at `U = 1` the continuation of the finest level has derivative
  the identity at `0` (`exists_fderiv_towerNewCoordC`, `towerBlockSumAverage_self`, on the real and
  imaginary parts).
* `fderiv_scaledStructureNewCoordC_one_last`: the normalised rows of the finest level have
  derivative `η⁻¹ Z` at `0`.
* `inv_le_norm_of_fderiv_scaledStructureNewCoordC_one`: **every right inverse `h` of `Φ′(0)` at
  `U = 1` has `η⁻¹ ≤ ‖h‖`** as soon as the four links of one plaquette of the finest torus are rows
  of the finest level; at the source spacing `η = L^{-K}` this is `L^K ≤ ‖h‖`, so `η′` and the
  radius of (157) obtained through `RetainedConstraintC` depend on the depth.
* `mem_retainedBonds_last_of_trivial`: witness of the row hypothesis at the retained bonds
  (`retainedBonds`) of the domain sequence with `Ω₀` the torus and every later domain empty.

Consequence (Divergences E2-ROUTE; the norm of CMP 102b (152), extract F l.63): at `η = L^{-K}`
the uniform chart weighs every
link by the scale `L^K` of the coarsest layer (`η⁻¹ ‖Z‖`, `η⁻² ‖curl Z‖`); the source norm of
(152) (CMP 102b (43); rs103 (1.1)) weighs a link of layer `j` by `L^j` (`L^j η |A| = L^j |Z|`,
`Z = η A`) and its differences by `L^{2j}`, i.e. the curl-aware space of `curlScaling` at the
site-dependent scale `L^{-j(x)}`. (157) at source strength needs the chart estimate of
`exists_towerNewCoordC_curlBall` in that multiscale space (rs28 `l6.md` §9 slice 3).

**The layered chart (the norm of CMP 102b (152), extract F l.63, at the site-dependent scale).**
In that space the chart of the retained rows has a radius
independent of the depth, at the trivial background of CMP 102b §F (F.md:101):

* `layerCurlScaling`: `curlScaling` at `sc(x) = L^{-j(x)}` (`(layerScale L K Ω x)⁻¹`).
* `exists_cut_towerNewCoordC_domain`: for a link `b` of level `i` with an end point in
  `Λ_{K-i}` of a domain sequence with separation `(d (d + 3) + 2) L ≤ ϱ`, a linear cut-off `E`
  to the cone of `b` with `Q_{K-i}(U, Z)_b = Q_{K-i}(U, E Z)_b` maps the layered ball of radius
  `s` into the curl-aware ball at the constant spacing `L^{-(K-i)}` of radius `(L² + 2 L) s`.
* `exists_towerNewCoordC_domain`: hence (with `exists_towerNewCoordC_curlBall_level`) the chart
  `Q_{K-i}(1, ·)_b` vanishes at `0`, is holomorphic and bounded by `M` on the layered ball of
  radius `r`, `r`, `M` depending on `d`, `L`, `A` only.
* `exists_structureNewCoordC_domain`: all the retained rows at once.
* `exists_linearizingChange_structureNewCoordC_domain`: CMP 102b (157) on the layered ball,
  reduced to a right inverse `h` of `Φ′(0)` with `‖h‖ ≤ η′`; the source `H` is one, with `η′`
  independent of the depth (`exists_rightInverse_towerFlatVariationalH`, below).
* `exists_rightInverse_structureNewCoordC_one_layer_zero`: witness of the right-inverse hypothesis
  (depth `0`, extension by zero, `‖h‖ ≤ 4`).
* `fderiv_towerNewCoordC_one`, `fderiv_structureNewCoordC_one_layer`: `Φ′(0)` at `U = 1` is, row
  by row, the block-sum average `Q^B_j(1)` of its level on the real and imaginary parts (the map
  which, in Lie-algebra coordinates and for `contourFamily`, is `L^{-d(K-j)}` times the line sums
  of the geometry, `toMatrix_towerBlockSumAverage_one_mulVec_levelBond`).

**The flat `H` on the retained rows (CMP 102b §C, extract C l.7–11, at `U = 1`).**

* `towerBlockSumAverage_one_coe`, `towerBlockSumAverage_one_realPart_add_imaginaryPart`: (L4) in
  the algebra: for the contour family `contourFamily`, `Φ′(0)` of the level `i` is `L^{-d (K-i)}`
  times the line sums of the block of the link (Bałaban's `L^j η Q_j` at `η = 1`).
* `isLevelBond_towerCorner_of_mem_retainedBonds`, `retainedLevelBond`,
  `retainedLevelBond_injective`, `sum_retainedLevelBond_le`: a retained row read at its corner is
  a bond of the levels of the multiscale geometry, distinct rows giving distinct bonds.
* `towerFlatVariationalH`: the flat variational `H` (`Multiscale.flatVariationalH` at one colour,
  acting on `A`-valued data, the data of a row of level `j` weighted by `m^d`, `m = L^{K-j}`) on
  the retained rows, with values in the layered space; `towerFlatVariationalH_apply`.
* `fderiv_structureNewCoordC_one_towerFlatVariationalH`: `Φ′(0) H = 1` from `Q H = 1`;
  `norm_towerFlatVariationalH_le`: `‖H‖ ≤ 2 B₀ C` from the kernel bounds of (161) and a count
  `∑_c m_c⁻¹ Ψ(x, c) ≤ ℓ(x)⁻¹ C`.
* `towerFlatLandau`, `towerFlatLandau_towerFlatVariationalH`: the Landau rows `R ∂*` on the
  layered space and `R ∂* H = 0`.
* `exists_rightInverse_towerFlatVariationalH`: **CMP 102b C.md:7–13 at `U = 1` in the layered
  norm**: `Φ′(0) H = 1`, `R ∂* H = 0` and `‖H‖ ≤ η′` with `η′` depending on `d` and `L` only, for
  domain sequences separated by `ϱ ≥ ϱ₀`.
* `exists_linearizingChange_towerFlatVariationalH`: **CMP 102b (157) at `U₀ = 1` with the source
  `H`**: the change `A = A′ − H D(A′)` on a layered ball of radius `a₃` independent of the
  volume, the depth, the domains and the order, with the printed constants (`A` in the ball of
  radius `9 c` is the image of exactly one `A′` with `‖A′‖ ≤ 36 c`, for `36 c ≤ a₃`).
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The background of `Z₀ = 0` is the trivial field**: `unitaryField 0 = 1`. -/
theorem unitaryField_zero {Y : Type*} (h0 : fieldStar (0 : Y → A) = 0) :
    unitaryField (0 : Y → A) h0 = 1 := by
  funext l
  ext
  simp

/-- **At the trivial background the finest level of the continuation has derivative the
identity at `0`**: `Q_0(1, ·)′(0) Z = Z` for every complex field `Z` (`towerBlockSumAverage_self`
on the real and imaginary parts, `exists_fderiv_towerNewCoordC`). -/
theorem fderiv_towerNewCoordC_one_self (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ)
    [NeZero N] (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    fderiv ℂ (towerNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) K)
      0 Z = Z := by
  obtain ⟨r, hr, H⟩ := exists_fderiv_towerNewCoordC (ι := ι) (A := A) (L := L)
  have hU := towerLoopsNear_one (ι := ι) (A := A) (L := L) (N := N) (K := K) hr
  have hdec : Z = (fun l ↦ ((realPart (Z l) : selfAdjoint A) : A)) +
      I • fun l ↦ ((imaginaryPart (Z l) : selfAdjoint A) : A) := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, realPart_add_I_smul_imaginaryPart]
  conv_lhs => rw [hdec, map_add, map_smul]
  rw [H N K 1 hU F le_rfl, H N K 1 hU F le_rfl, towerBlockSumAverage_self]
  conv_rhs => rw [hdec]
  rfl

/-- **The normalised rows of the finest level at the trivial background**: the derivative at `0`
of `Φ = scaledStructureNewCoordC` (all the levels at once) has `η⁻¹ Z` on every row `c` of the
finest level (`fderiv_towerNewCoordC_one_self`; the scale of the finest level is
`(L^0 η)⁻¹ = η⁻¹`). -/
theorem fderiv_scaledStructureNewCoordC_one_last [FiniteDimensional ℂ A]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N] {η : ℝ} (hη : 0 < η)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (Z : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)) (c : R (Fin.last K)) :
    fderiv ℂ (fun Z : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) ↦
        scaledStructureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          R η (ScaledSup.toFun Z)) 0 Z (Fin.last K) c =
      ((η⁻¹ : ℝ) : ℂ) • ScaledSup.toFun Z c.1 := by
  obtain ⟨r, hr, H⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  have hU := towerLoopsNear_one (ι := ι) (A := A) (L := L) (N := N) (K := K) hr
  set T := (ScaledSup.equiv (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) :
    ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) →L[ℂ]
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A) with hT
  have hT0 : T 0 = 0 := map_zero T
  have hcomp (j : Fin (K + 1)) (b : R j) : HasFDerivAt
      (fun Z : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) ↦
        scaledStructureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          R η (ScaledSup.toFun Z) j b)
      (((((L : ℝ) ^ (K - (j : ℕ)) * η)⁻¹ : ℝ) : ℂ) • ((ContinuousLinearMap.proj b.1).comp
        ((fderiv ℂ (towerNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary A) j) 0).comp T))) 0 := by
    have hg : HasFDerivAt (towerNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary A) j) (fderiv ℂ (towerNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary A) j) 0) (T 0) := by
      rw [hT0]
      exact (H N K 1 hU F j.is_le).2.1.differentiableAt.hasFDerivAt
    have h1 := hg.comp (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
      T.hasFDerivAt
    have h2 := (hasFDerivAt_pi'.1 h1) b.1
    exact h2.const_smul ((((L : ℝ) ^ (K - (j : ℕ)) * η)⁻¹ : ℝ) : ℂ)
  have hd := (differentiableAt_pi.2 fun j ↦ differentiableAt_pi.2 fun b ↦
    (hcomp j b).differentiableAt).hasFDerivAt
  have h2 := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hd (Fin.last K)) c
  have key := congrArg (fun M ↦ M Z) (h2.unique (hcomp (Fin.last K) c))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, FunLike.coe_smul,
    Pi.smul_apply] at key
  have hs : ((((L : ℝ) ^ (K - ((Fin.last K : Fin (K + 1)) : ℕ)) * η)⁻¹ : ℝ) : ℂ) =
      ((η⁻¹ : ℝ) : ℂ) := by
    simp
  rw [key, hs]
  congr 1
  exact congrFun (fderiv_towerNewCoordC_one_self F N K (ScaledSup.toFun Z)) c.1

/-- **No depth-uniform right inverse of the flat retained rows on the uniform chart** (CMP 102b
(157), F.md:87–91, through `exists_linearizingChange_structureNewCoordC_curlBall`): at the trivial
background (the background of `Z₀ = 0`, `unitaryField_zero`), for every contour choice, if the
four links of a plaquette `p` of the finest torus (of side `> 1`) are rows of the finest level,
every right inverse `h` of the derivative at `0` of the normalised rows
`Φ = scaledStructureNewCoordC` on the curl-aware space at the constant spacing `η` has
`η⁻¹ ≤ ‖h‖`. Proof: the datum `1` on the first link of `p` and `0` on the other rows is lifted to
a field `Z = h w` equal to `η` on that link and `0` on the three others
(`fderiv_scaledStructureNewCoordC_one_last`), so `curl Z(p) = η` and `‖Z‖ ≥ η⁻² η`. At the source
spacing `η = L^{-K}` the bound `η′` of `RetainedConstraintC` is at least `L^K`; witness of the row
hypotheses: `mem_retainedBonds_last_of_trivial`. -/
theorem inv_le_norm_of_fderiv_scaledStructureNewCoordC_one [FiniteDimensional ℂ A] [Nontrivial A]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N] (hn : 1 < towerSize L N K)
    {η : ℝ} (hη : 0 < η)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
    (h₁ : (⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈ R (Fin.last K))
    (h₂ : (⟨p.site + Pi.single p.dir1 1, p.dir2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
      R (Fin.last K))
    (h₃ : (⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
      R (Fin.last K))
    (h₄ : (⟨p.site, p.dir2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈ R (Fin.last K))
    (h : ((j : Fin (K + 1)) → R j → A) →L[ℂ]
      ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
    (hh : ∀ w, fderiv ℂ (fun Z : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) ↦
        scaledStructureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          R η (ScaledSup.toFun Z)) 0 (h w) = w) :
    η⁻¹ ≤ ‖h‖ := by
  have : Fact (1 < towerSize L N K) := ⟨hn⟩
  let c₁ : R (Fin.last K) := ⟨⟨p.site, p.dir1⟩, h₁⟩
  let w : (j : Fin (K + 1)) → R j → A := Pi.single (Fin.last K) (Pi.single c₁ (1 : A))
  have hval (c : R (Fin.last K)) :
      ScaledSup.toFun (h w) c.1 =
        ((η : ℝ) : ℂ) • (Pi.single c₁ (1 : A) : R (Fin.last K) → A) c := by
    have e := congrFun (congrFun (hh w) (Fin.last K)) c
    rw [fderiv_scaledStructureNewCoordC_one_last F N K hη R (h w) c] at e
    have e' : w (Fin.last K) c = (Pi.single c₁ (1 : A) : R (Fin.last K) → A) c := by
      simp only [w, Pi.single_eq_same]
    rw [e'] at e
    rw [← e, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hη.ne', Complex.ofReal_one,
      one_smul]
  have hne : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
  have v₁ := hval c₁
  have v₂ := hval ⟨_, h₂⟩
  have v₃ := hval ⟨_, h₃⟩
  have v₄ := hval ⟨_, h₄⟩
  rw [Pi.single_eq_same] at v₁
  rw [Pi.single_eq_of_ne (fun hc ↦ hne (congrArg LatticeLink.dir (congrArg Subtype.val hc)).symm),
    smul_zero] at v₂
  rw [Pi.single_eq_of_ne (fun hc ↦ by
    have hs := congrArg (fun c : R (Fin.last K) ↦ c.1.site p.dir2) hc
    simp [c₁] at hs), smul_zero] at v₃
  rw [Pi.single_eq_of_ne (fun hc ↦ hne (congrArg LatticeLink.dir (congrArg Subtype.val hc)).symm),
    smul_zero] at v₄
  have hcurl : curlC (Pi.single · 1) (ScaledSup.toFun (h w)) p = ((η : ℝ) : ℂ) • (1 : A) := by
    change curl (Pi.single · 1) (ScaledSup.toFun (h w)) p = _
    rw [curl_apply]
    simp only at v₁ v₂ v₃ v₄
    rw [v₁, v₂, v₃, v₄, add_zero, sub_zero, sub_zero]
  have hZ := ((CurlNorm.norm_le_iff (Z := h w) (r := ‖h w‖) (norm_nonneg _)).1 le_rfl).2 p
  rw [hcurl, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hη.le] at hZ
  have hw : ‖w‖ ≤ 1 := by
    simp only [w, Pi.norm_single, norm_one, le_refl]
  have hhw : ‖h w‖ ≤ ‖h‖ := (h.le_opNorm w).trans (by
    simpa using mul_le_mul_of_nonneg_left hw (norm_nonneg h))
  have hη2 : 0 < η ^ 2 := by positivity
  have key : η⁻¹ ≤ ‖h w‖ := by
    rw [inv_le_iff_one_le_mul₀ hη]
    have : η * 1 ≤ η * (‖h w‖ * η) := by nlinarith
    nlinarith
  exact key.trans hhw

/-- **Witness of the row hypotheses of `inv_le_norm_of_fderiv_scaledStructureNewCoordC_one`**: for
the domain sequence with `Ω₀` the torus and every later domain empty, every link of the finest torus
is a retained bond (`retainedBonds`) of the finest level. -/
theorem mem_retainedBonds_last_of_trivial (N K : ℕ) [NeZero N]
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    l ∈ retainedBonds L N K (fun i ↦ if i = 0 then (Finset.univ :
      Finset (ι → ZMod (towerSize L N K))) else ∅) (Fin.last K) := by
  have hlay (x : ι → ZMod (towerSize L N K)) : Multiscale.layer K (fun i ↦ if i = 0 then
      (Finset.univ : Finset (ι → ZMod (towerSize L N K))) else ∅) x = 0 := by
    unfold Multiscale.layer
    rw [Nat.findGreatest_eq_zero_iff]
    intro j hj _
    simp [hj.ne'] at *
  rw [mem_retainedBonds]
  refine ⟨Or.inl ?_, ?_, ?_⟩
  · change l.site ∈ levelSites L N K _ K
    exact Finset.mem_image.2 ⟨l.site, by simp [hlay], towerIndex_self _⟩
  · change l.site ∉ levelInnerSites L N K _ K
    simp [levelInnerSites, hlay]
  · change _ ∉ levelInnerSites L N K _ K
    simp [levelInnerSites, hlay]

/-! ### The layered chart of the retained rows at the trivial background -/

section Layered

variable (A L K) in
/-- **The layered curl-aware scaling** of nested domains `Ω` on the finest torus of the tower:
`curlScaling` at the site-dependent scale `sc(x) = L^{-j(x)}`, `j` the layer
(`(layerScale L K Ω x)⁻¹`; link weights `L^{j(x)}`, `curlScaling_layerScale_inv_weight`), so that
`‖Z‖ ≤ r` iff `‖Z(l)‖ ≤ r L^{-j(l₋)}` on the links and `‖curl Z(p)‖ ≤ r L^{-2 j(p)}` on the
plaquettes (`CurlNorm.norm_le_iff`). With `Z = η A`, `η = L^{-K}`, `ℓ_j = L^j η`, this is
`ℓ_j |A| ≤ r`, `ℓ_j² |curl A| ≤ r` on `Λ_j`: the norm of CMP 102b (43), (152) (rs103 (1.1)), with
the curl in place of the full gradient (`curl` is bounded by two first differences). -/
noncomputable abbrev layerCurlScaling (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A :=
  curlScaling (Pi.single · 1) (fun x ↦ (Multiscale.layerScale L K Ω x)⁻¹)
    fun x ↦ inv_pos.2 (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) x)

/-- **The cut of a layered field to the cone of a retained row** (CMP 99 (1985), 75, (1.3)–(1.6),
(1.12)–(1.13); CMP 102b (152)): for a domain sequence with separation `(d (d + 3) + 2) L ≤ ϱ`,
a link `b` of level `i ≤ K` with an end point in `Λ_{K-i}` (`levelSites`) and any background
`U`, there is a `ℂ`-linear map `E` of the fine fields with `Q_{K-i}(U, Z)_b = Q_{K-i}(U, E Z)_b`
for every `Z` (`towerNewCoordC`; the locality `towerNewCoordC_apply_congr_of_towerIndex`) which
maps the layered ball of radius `s` (links `≤ s L^{-j}`, curls `≤ s L^{-2j}`) into the
curl-aware ball at the constant spacing `η = L^{-(K-i)}` of radius `(L² + 2 L) s`. For `i < K`,
`E` cuts `Z` to `Ω_{K-i-1}` (where `L^{-j} ≤ L η`, `levelSpacing_layer_le`) and multiplies it by
the cut-off `torusCutoff` of width `L^{K-i}` about the block of `b₋`, which is `1` on the read
region (`torusDist_le_of_towerIndex_eq_or`) and vanishes off a ball inside `Ω_{K-i-1}`
(`mem_domain_of_torusDist_levelEmbedN_le`); the cut-off costs `2 L η²` on the curls
(`norm_curlC_smul_site_le`). At `i = K`, `E = id`. -/
theorem exists_cut_towerNewCoordC_domain (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (hF : IsContourChoice F) {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ) {i : ℕ} (hi : i ≤ K)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b.site ∈ levelSites L N K Ω i ∨ b.target (Pi.single · 1) ∈ levelSites L N K Ω i) :
    ∃ E : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →ₗ[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      (∀ Z, towerNewCoordC F U i Z b = towerNewCoordC F U i (E Z) b) ∧
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (s : ℝ), 0 ≤ s →
        (∀ l, ‖Z l‖ ≤ s * (Multiscale.layerScale L K Ω l.site)⁻¹) →
        (∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ s * (Multiscale.layerScale L K Ω p.site)⁻¹ ^ 2) →
        (∀ l, ‖E Z l‖ ≤ s * (L * levelSpacing L (K - i))) ∧
        ∀ p, ‖curlC (Pi.single · 1) (E Z) p‖ ≤
          s * ((L ^ 2 + 2 * L) * levelSpacing L (K - i) ^ 2) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hsc1 (x : ι → ZMod (towerSize L N K)) : (Multiscale.layerScale L K Ω x)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  set η : ℝ := levelSpacing L (K - i) with hη
  have hη0 : 0 < η := levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
  rcases hi.lt_or_eq with hi' | rfl
  swap
  · -- the finest level: `E = id`
    have hη1 : η = 1 := by rw [hη, Nat.sub_self, levelSpacing, pow_zero, inv_one]
    refine ⟨LinearMap.id, fun Z ↦ rfl, fun Z s hs hZl hZc ↦ ⟨fun l ↦ ?_, fun p ↦ ?_⟩⟩
    · rw [LinearMap.id_apply, hη1, mul_one]
      exact (hZl l).trans ((mul_le_mul_of_nonneg_left (hsc1 _) hs).trans
        (by nlinarith))
    · rw [LinearMap.id_apply, hη1, one_pow, mul_one]
      have h2 : (Multiscale.layerScale L i Ω p.site)⁻¹ ^ 2 ≤ 1 :=
        pow_le_one₀ (inv_nonneg.2
          (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le) (hsc1 _)
      exact (hZc p).trans ((mul_le_mul_of_nonneg_left h2 hs).trans (by nlinarith))
  -- the end point of `b` in `Λ_{K-i}` and the block of `b₋`
  obtain ⟨z, hz, hbz⟩ : ∃ z ∈ levelSites L N K Ω i, torusDist b.site z ≤ 1 := by
    rcases hb with h | h
    · exact ⟨b.site, h, by rw [torusDist_self]; norm_num⟩
    · exact ⟨_, h, torusDist_add_single_le b.site b.dir⟩
  set y₀ := levelEmbedN L N K i b.site with hy₀def
  have hy₀ : towerIndex L N K i y₀ = b.site := towerIndex_levelEmbedN hi b.site
  set ℓ : ℕ := L ^ (K - i) with hℓ
  have hℓ0 : 0 < ℓ := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
  have hℓR : (ℓ : ℝ) = (L : ℝ) ^ (K - i) := by rw [hℓ]; push_cast; rfl
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ0
  have hηℓ : η = (ℓ : ℝ)⁻¹ := by rw [hη, levelSpacing, hℓR]
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hyz : torusDist y₀ (levelEmbedN L N K i z) ≤ ℓ := by
    have h := torusDist_levelEmbedN_le (L := L) (N := N) hi b.site z
    rw [hℓR]
    exact h.trans (mul_le_of_le_one_right (by positivity) hbz)
  -- the sites near `y₀` lie in `Ω_{K-i-1}`
  have hS (x : ι → ZMod (towerSize L N K)) (hx : torusDist y₀ x ≤ (d * (d + 3) + 1) * ℓ) :
      x ∈ Ω (K - i - 1) := by
    refine mem_domain_of_torusDist_levelEmbedN_le hΩ hi' hz hϱ ?_
    have t := torusDist_triangle x y₀ (levelEmbedN L N K i z)
    rw [torusDist_comm x y₀] at t
    rw [← hℓR]
    linarith
  have hscS (x : ι → ZMod (towerSize L N K)) (hx : x ∈ Ω (K - i - 1)) :
      (Multiscale.layerScale L K Ω x)⁻¹ ≤ L * η := by
    have h := levelSpacing_layer_le hΩ (by omega : K - i - 1 ≤ K) hx
    have e : levelSpacing L (K - i - 1) = L * η := by
      rw [hη, levelSpacing_eq_mul_succ (K - i - 1), show K - i - 1 + 1 = K - i by omega]
    exact h.trans e.le
  -- the cut-off of width `ℓ` about `y₀`
  set χ : (ι → ZMod (towerSize L N K)) → ℝ := fun x ↦ torusCutoff ℓ ((Fintype.card ι + 2) * ℓ) y₀ x
    with hχ
  have hχ0 (x : ι → ZMod (towerSize L N K)) : 0 ≤ χ x := torusCutoff_nonneg _ _ _ _
  have hχ1 (x : ι → ZMod (towerSize L N K)) : χ x ≤ 1 := torusCutoff_le_one hℓ0 _ _ _
  have hχone (x : ι → ZMod (towerSize L N K)) (hx : torusDist y₀ x ≤ (d + 1) * ℓ) : χ x = 1 := by
    refine torusCutoff_eq_one hℓ0 ?_
    have h1 : ((ℓ - 1 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast Nat.sub_le ℓ 1
    have h2 : (((Fintype.card ι + 2) * ℓ : ℕ) : ℝ) = (d + 2) * ℓ := by rw [hd]; push_cast; ring
    rw [h2]
    have h3 : ((ℓ - 1 : ℕ) : ℝ) = ℓ - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h3]
    linarith
  have hχsupp (x : ι → ZMod (towerSize L N K)) (hx : χ x ≠ 0) :
      torusDist y₀ x ≤ d * (d + 3) * ℓ := by
    refine (torusDist_le_of_torusCutoff_ne_zero hx).trans ?_
    have h3 : (((Fintype.card ι + 2) * ℓ + (ℓ - 1) : ℕ) : ℝ) ≤ (d + 3) * ℓ := by
      have : ((Fintype.card ι + 2) * ℓ + (ℓ - 1) : ℕ) ≤ (Fintype.card ι + 3) * ℓ := by
        have := Nat.sub_le ℓ 1
        nlinarith
      calc (((Fintype.card ι + 2) * ℓ + (ℓ - 1) : ℕ) : ℝ)
          ≤ (((Fintype.card ι + 3) * ℓ : ℕ) : ℝ) := by exact_mod_cast this
        _ = (d + 3) * ℓ := by rw [hd]; push_cast; ring
    calc (Fintype.card ι : ℝ) * (((Fintype.card ι + 2) * ℓ + (ℓ - 1) : ℕ) : ℝ)
        ≤ d * ((d + 3) * ℓ) := mul_le_mul_of_nonneg_left h3 hd0
      _ = d * (d + 3) * ℓ := by ring
  -- the cut map
  let E : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →ₗ[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
    { toFun := fun Z l ↦ ((χ l.site : ℝ) : ℂ) • (if l.site ∈ Ω (K - i - 1) then Z l else 0)
      map_add' := fun Z Z' ↦ by
        funext l
        by_cases h : l.site ∈ Ω (K - i - 1)
        · simp only [Pi.add_apply, ite_eq_left h, smul_add]
        · simp only [Pi.add_apply, ite_eq_right h, smul_zero, add_zero]
      map_smul' := fun c Z ↦ by
        funext l
        by_cases h : l.site ∈ Ω (K - i - 1)
        · simp only [Pi.smul_apply, ite_eq_left h, RingHom.id_apply]
          exact smul_comm _ _ _
        · simp only [Pi.smul_apply, ite_eq_right h, smul_zero, RingHom.id_apply] }
  have hE (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      E Z l = ((χ l.site : ℝ) : ℂ) • (if l.site ∈ Ω (K - i - 1) then Z l else 0) := rfl
  refine ⟨E, fun Z ↦ ?_, fun Z s hs hZl hZc ↦ ?_⟩
  · -- locality: `E Z = Z` on the read region of `b`
    refine towerNewCoordC_apply_congr_of_towerIndex F hF hi b fun l hl₁ _ ↦ ⟨rfl, ?_⟩
    have hdl : torusDist y₀ l.site ≤ (d + 1) * ℓ := by
      rw [torusDist_comm]
      refine (torusDist_le_of_towerIndex_eq_or hi b hy₀ hl₁).trans ?_
      rw [← hℓR, ← hd]
      linarith
    have hdd : (d + 1) * ℓ ≤ (d * (d + 3) + 1) * ℓ :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hSl : l.site ∈ Ω (K - i - 1) := hS _ (hdl.trans hdd)
    rw [hE, ite_eq_left hSl, hχone _ hdl, Complex.ofReal_one, one_smul]
  -- the bounds
  have hFl (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ‖(if l.site ∈ Ω (K - i - 1) then Z l else 0)‖ ≤ s * (L * η) := by
    split_ifs with h
    · exact (hZl l).trans (mul_le_mul_of_nonneg_left (hscS _ h) hs)
    · rw [norm_zero]; positivity
  refine ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · rw [hE, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ0 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 _)).trans (hFl l)
  · have e : curlC (Pi.single · 1) (E Z) = curlC (Pi.single · 1)
        (fun l ↦ χ l.site • (if l.site ∈ Ω (K - i - 1) then Z l else 0)) := by
      congr 1
    rw [e]
    have hc : χ p.site ≠ 0 → ‖curlC (Pi.single · 1)
        (fun l ↦ if l.site ∈ Ω (K - i - 1) then Z l else 0) p‖ ≤ s * (L * η) ^ 2 := by
      intro hχp
      have hdp := hχsupp _ hχp
      have hdd : d * (d + 3) * ℓ + 1 ≤ (d * (d + 3) + 1) * ℓ := by nlinarith
      have h1 : p.site ∈ Ω (K - i - 1) := hS _ (by nlinarith)
      have hnb (μ : ι) : p.site + Pi.single μ 1 ∈ Ω (K - i - 1) := hS _ (by
        linarith [torusDist_triangle y₀ p.site (p.site + Pi.single μ 1),
          torusDist_add_single_le p.site μ])
      have hcur : curlC (Pi.single · 1)
          (fun l ↦ if l.site ∈ Ω (K - i - 1) then Z l else 0) p = curlC (Pi.single · 1) Z p := by
        rw [curlC_eq_sub, curlC_eq_sub]
        simp only [ite_eq_left h1, ite_eq_left (hnb p.dir1), ite_eq_left (hnb p.dir2)]
      rw [hcur]
      refine (hZc p).trans (mul_le_mul_of_nonneg_left ?_ hs)
      exact pow_le_pow_left₀ (inv_nonneg.2
        (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le) (hscS _ h1) 2
    have h := norm_curlC_smul_site_le (Pi.single · 1) χ hχ0 hχ1 (w := (ℓ : ℝ)⁻¹)
      (fun x μ ↦ abs_torusCutoff_add_single_sub_le hℓ0 _ y₀ x μ)
      (fun l ↦ if l.site ∈ Ω (K - i - 1) then Z l else 0) hFl (by positivity) p hc
    refine h.trans (le_of_eq ?_)
    rw [← hηℓ]
    ring

variable (A L) in
/-- **The chart of a retained row on the layered ball, at the trivial background** (CMP 102b
(156)–(157) at `U₀ = 1`, F.md:85–91, F.md:101 "all the operators in this section are taken …
with the configuration equal to 1"; the norm of (152), CMP 102b (43), rs103 (1.1); CMP 99a
(1.12)–(1.13)): there are `r > 0` and `M`, depending on `d`, `L ≥ 2` and `A` only, such that for
every choice of contours, every volume with `2 (R + 1) ≤ L N`, every depth `K`, every domain
sequence with separation `(d (d + 3) + 2) L ≤ ϱ`, every level `i ≤ K` and every link `b` of level
`i` with an end point in `Λ_{K-i}`, the continuation `Q_{K-i}(1, ·)_b` (`towerNewCoordC`) vanishes
at `0`, is holomorphic at every field of the layered ball of radius `r` (`layerCurlScaling`) and is
bounded there by `M`. Reduction: `exists_cut_towerNewCoordC_domain` and the chart at the level
`exists_towerNewCoordC_curlBall_level` at `η = L^{-(K-i)}`. The radius does not depend on the
depth: the constant-spacing chart has no such right inverse (`inv_le_norm_of_fderiv_scaled
StructureNewCoordC_one`), the layered one weighs a link of layer `j` by `L^j` only.

NOT the source statement in two respects: the curl replaces the full gradient in the norm (a
larger ball, so the conclusion is stronger), and the volume bound `2 (R + 1) ≤ L N` and the
separation `(d (d + 3) + 2) L ≤ ϱ` (CMP 99 (1.4), `ϱ = R M₁`, `R` "sufficiently large") are
explicit. Witness of the geometry: `isDomainSequence_univ_empty` (every separation). -/
theorem exists_towerNewCoordC_domain [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
      ∀ i ≤ K, ∀ b : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        (b.site ∈ levelSites L N K Ω i ∨ b.target (Pi.single · 1) ∈ levelSites L N K Ω i) →
        towerNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i 0 b = 0 ∧
        ∀ Z : ScaledSup (layerCurlScaling A L K N Ω), ‖Z‖ ≤ r →
          AnalyticAt ℂ (fun Z' ↦ towerNewCoordC F
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Z' b)
            (ScaledSup.toFun Z) ∧
          ‖towerNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
            (ScaledSup.toFun Z) b‖ ≤ M := by
  obtain ⟨r₀, hr₀, M, hM, H⟩ := exists_towerNewCoordC_curlBall_level (ι := ι) A L hL
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hc : (0 : ℝ) < L ^ 2 + 2 * L := by positivity
  refine ⟨r₀ / (L ^ 2 + 2 * L), div_pos hr₀ hc, M, hM,
    fun F hF N K Mc _ ϱ Ω hΩ hN hϱ i hi b hb ↦ ?_⟩
  obtain ⟨E, hloc, hEb⟩ := exists_cut_towerNewCoordC_domain F hF hΩ hϱ hi
    (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) hb
  set η : ℝ := levelSpacing L (K - i) with hηdef
  have hη : 0 < η := levelSpacing_pos (by omega) _
  have hσeq : (L : ℝ) ^ (K - i) * η = 1 := by
    rw [hηdef, levelSpacing, mul_inv_cancel₀ (by positivity)]
  have hσ : (L : ℝ) ^ (K - i) * η ≤ 1 := hσeq.le
  have hZ₀ : fieldStar (ScaledSup.toFun
      (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))) =
      ScaledSup.toFun (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)) := by
    rw [ScaledSup.toFun_zero, map_zero]
  have hU1 : unitaryField (ScaledSup.toFun
      (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))) hZ₀ = 1 := by
    funext l
    ext
    simp
  have H' := H F hF N K η hη hN i hi hσ 0 hZ₀ (by rw [norm_zero]; exact hr₀.le)
  rw [hU1] at H'
  refine ⟨congrFun (H' 0 (by rw [norm_zero]; exact hr₀.le)).1 b, fun Z hZ ↦ ?_⟩
  have hr : 0 ≤ r₀ / (L ^ 2 + 2 * L) := (div_pos hr₀ hc).le
  obtain ⟨hZl, hZc⟩ := (CurlNorm.norm_le_iff hr).1 hZ
  obtain ⟨hEl, hEc⟩ := hEb (ScaledSup.toFun Z) _ hr hZl hZc
  have hEZ : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)
      (E (ScaledSup.toFun Z))‖ ≤ r₀ := by
    refine (CurlNorm.norm_le_iff hr₀.le).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
    · have hLc : (L : ℝ) ≤ L ^ 2 + 2 * L := by nlinarith
      have h : r₀ / (L ^ 2 + 2 * L) * (L * η) ≤ r₀ * η := by
        calc r₀ / (L ^ 2 + 2 * L) * (L * η) ≤ r₀ / (L ^ 2 + 2 * L) * ((L ^ 2 + 2 * L) * η) := by
              gcongr
          _ = r₀ * η := by field_simp
      exact (hEl l).trans h
    · refine (hEc p).trans (le_of_eq ?_)
      field_simp
  obtain ⟨-, han, hbd⟩ := H' _ hEZ
  have heq : (fun Z' ↦ towerNewCoordC F
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Z' b) =
      (fun W ↦ towerNewCoordC F
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i W b) ∘ E :=
    funext hloc
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (analyticAt_pi_iff.1 han b).comp_of_eq
      ((LinearMap.toContinuousLinearMap E).analyticAt (ScaledSup.toFun Z)) rfl
  · rw [hloc]
    refine (hbd b).trans (le_of_eq ?_)
    rw [hσeq, one_mul]

variable (A L) in
/-- **The retained rows on the layered ball, at the trivial background** (CMP 102b (156)–(157) at
`U₀ = 1`; CMP 99a (1.12)–(1.13), (1.32)): with `r`, `M` of `exists_towerNewCoordC_domain`, for
every choice of contours, volume with `2 (R + 1) ≤ L N`, depth and domain sequence with
separation `(d (d + 3) + 2) L ≤ ϱ`, the family `structureNewCoordC` of the retained rows of every
level (`retainedBonds`, not normalised: the layered norm carries the scale of each layer) is
holomorphic on the layered ball of radius `r` (`layerCurlScaling`), vanishes at `0` and is bounded
by `M` there. The radius and the bound do not depend on the volume, the depth, the domains or the
contours. -/
theorem exists_structureNewCoordC_domain [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
        AnalyticOnNhd ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (retainedBonds L N K Ω) (ScaledSup.toFun Z)) (ball 0 r) ∧
        structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) 0 = 0 ∧
        ∀ Z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) r,
          ‖structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (retainedBonds L N K Ω) (ScaledSup.toFun Z)‖ ≤ M := by
  obtain ⟨r, hr, M, hM, H⟩ := exists_towerNewCoordC_domain (ι := ι) A L hL
  refine ⟨r, hr, M, hM, fun F hF N K Mc _ ϱ Ω hΩ hN hϱ ↦ ⟨fun Z hZ ↦ ?_, ?_, ?_⟩⟩
  · have hZ' : ‖Z‖ ≤ r := le_of_lt (by simpa using hZ)
    have e : (⇑(ScaledSup.equiv (layerCurlScaling A L K N Ω)) :
        ScaledSup (layerCurlScaling A L K N Ω) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → A) = fun Z' ↦ ScaledSup.toFun Z' :=
      funext fun _ ↦ rfl
    have h₂ := (ScaledSup.equiv (layerCurlScaling A L K N Ω)).analyticAt Z
    rw [e] at h₂
    unfold structureNewCoordC
    refine AnalyticAt.pi fun j ↦ AnalyticAt.pi fun b ↦ ?_
    have hb := (mem_retainedBonds.1 b.2).1
    exact ((H F hF N K Mc ϱ Ω hΩ hN hϱ j j.is_le b.1 hb).2 Z hZ').1.comp h₂
  · funext j b
    have hb := (mem_retainedBonds.1 b.2).1
    exact (H F hF N K Mc ϱ Ω hΩ hN hϱ j j.is_le b.1 hb).1
  · intro Z hZ
    have hZ' : ‖Z‖ ≤ r := le_of_lt (by simpa using hZ)
    refine (pi_norm_le_iff_of_nonneg hM).2 fun j ↦ (pi_norm_le_iff_of_nonneg hM).2 fun b ↦ ?_
    have hb := (mem_retainedBonds.1 b.2).1
    exact ((H F hF N K Mc ϱ Ω hΩ hN hϱ j j.is_le b.1 hb).2 Z hZ').2

variable (A L) in
/-- **CMP 102b (157) on the layered ball, reduced to the right inverse** (F.md:87–91 at `U₀ = 1`;
rs103 (2.3)–(2.5); CMP 99 (1985), 75, (1.113)–(1.117)): with `r`, `M` of
`exists_structureNewCoordC_domain` (depending on `d`, `L ≥ 2` and `A` only), for every choice of
contours, volume, depth and domain sequence as there, and every right inverse `h` of the derivative
at `0` of the retained rows `Φ = structureNewCoordC F 1 (retainedBonds L N K Ω)` on the layered
space with `‖h‖ ≤ η′`, there is `D`, holomorphic on the ball of radius
`s = min (r / 8) (1 / (4 (24 M / r²) η′ + 1))`, with
* `Φ(B - h D(B)) = Φ′(0) B` and `‖D(B)‖ ≤ 2 (24 M / r²) ‖B‖²` on that ball (the change of
  variables `A = A′ - H D(A′)` of (157));
* for every row datum `b` with `η′ ‖b‖ < s`: `Φ(h b - h D(h b)) = b` and
  `‖h b - h D(h b)‖ ≤ 2 η′ ‖b‖`;
* every linear map `𝓛` with `𝓛 ∘ h = 0` satisfies `𝓛 (B - h D(B)) = 𝓛 B` (the Landau rows
  `R ∂^{η*}` of (157) when `h` is the source `H`, `R D* H = 0`).
The radius depends on the depth only through `η′`; in the layered norm the source `H` has `η′`
independent of the depth (`exists_rightInverse_towerFlatVariationalH`, from (161), (162) and the
identification of `Φ′(0)` with `L^j η Q_j`, `towerBlockSumAverage_one_realPart_add_imaginaryPart`),
whereas on the constant-spacing space every right inverse has `η′ ≥ η⁻¹`
(`inv_le_norm_of_fderiv_scaledStructureNewCoordC_one`).

NOT the source statement: `h`, `η′` are inputs (for the source `H`:
`exists_rightInverse_towerFlatVariationalH`, `exists_linearizingChange_towerFlatVariationalH`); the
constants `8`, `24`, `4`, `2` are those of `exists_linearizingChange_of_fderiv` (ours); the norm
and the explicit volume and separation bounds are those of `exists_towerNewCoordC_domain`. -/
theorem exists_linearizingChange_structureNewCoordC_domain [FiniteDimensional ℂ A]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
      ∀ (h : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
          ScaledSup (layerCurlScaling A L K N Ω)) (η' : ℝ),
        (∀ w, fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 (h w) = w) → ‖h‖ ≤ η' →
        ∃ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
            retainedBonds L N K Ω j → A,
          AnalyticOnNhd ℂ D (ball 0 (min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)))) ∧
          (∀ B ∈ ball 0 (min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1))),
            structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                (retainedBonds L N K Ω) (ScaledSup.toFun (B - h (D B))) =
              fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 B ∧
            ‖D B‖ ≤ 2 * (24 * M / r ^ 2) * ‖B‖ ^ 2) ∧
          (∀ b, η' * ‖b‖ < min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)) →
            structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω) (ScaledSup.toFun (h b - h (D (h b)))) = b ∧
            ‖h b - h (D (h b))‖ ≤ 2 * η' * ‖b‖) ∧
          ∀ 𝓛 : ScaledSup (layerCurlScaling A L K N Ω) →ₗ[ℂ] W,
            (∀ w, 𝓛 (h w) = 0) → ∀ B, 𝓛 (B - h (D B)) = 𝓛 B := by
  obtain ⟨r, hr, M, hM, H⟩ := exists_structureNewCoordC_domain (ι := ι) A L hL
  refine ⟨r, hr, M, hM, fun F hF N K Mc _ ϱ Ω hΩ hN hϱ h η' hh hη' ↦ ?_⟩
  obtain ⟨han, h0, hbd⟩ := H F hF N K Mc ϱ Ω hΩ hN hϱ
  obtain ⟨D, hDan, hD⟩ := exists_linearizingChange_of_fderiv h hr han hbd
    (by simpa only [ScaledSup.toFun_zero] using h0) hh hη'
  refine ⟨D, hDan, hD, fun b hbs ↦ ?_, fun 𝓛 h𝓛 B ↦ by rw [map_sub, h𝓛, sub_zero]⟩
  have hhb : ‖h b‖ ≤ η' * ‖b‖ :=
    (h.le_opNorm b).trans (mul_le_mul_of_nonneg_right hη' (norm_nonneg b))
  have hx : h b ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1))) :=
    mem_ball_zero_iff.2 (hhb.trans_lt hbs)
  refine ⟨(hD (h b) hx).1.trans (hh b), ?_⟩
  have h2 := norm_sub_linearizingChange_le h D (div_nonneg (by linarith) (by positivity)) hη'
    (min_le_right _ _) (fun B hB ↦ (hD B hB).2) hx
  calc ‖h b - h (D (h b))‖ ≤ 2 * ‖h b‖ := h2
    _ ≤ 2 * (η' * ‖b‖) := by gcongr
    _ = 2 * η' * ‖b‖ := by ring

/-- **At the trivial background the linear part of the chart of every level is the block-sum
average** (CMP 98 (124); CMP 99 (1985), 389, (3.15), at `U = 1`): for every level `i ≤ K` and
complex field `Z`, `Q_{K-i}(1, ·)′(0) Z = Q^B_i(1) (ℜ Z) + i Q^B_i(1) (ℑ Z)`
(`towerBlockSumAverage` on the real and imaginary parts, `exists_fderiv_towerNewCoordC`). At the
finest level this is `fderiv_towerNewCoordC_one_self`; for the contour family `contourFamily`, in
the coordinates of a basis of the Lie algebra, `Q^B_i(1)` is `L^{-d (K-i)}` times the line sums
`levelLineSumMatrix` of the geometry (`toMatrix_towerBlockSumAverage_one_mulVec_levelBond`). -/
theorem fderiv_towerNewCoordC_one (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ)
    [NeZero N] {i : ℕ} (hi : i ≤ K) (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    fderiv ℂ (towerNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i)
      0 Z = fun c ↦
        (towerBlockSumAverage F 1 i (fun l ↦ realPart (Z l)) c : A) +
          I • (towerBlockSumAverage F 1 i (fun l ↦ imaginaryPart (Z l)) c : A) := by
  obtain ⟨r, hr, H⟩ := exists_fderiv_towerNewCoordC (ι := ι) (A := A) (L := L)
  have hU := towerLoopsNear_one (ι := ι) (A := A) (L := L) (N := N) (K := K) hr
  have hdec : Z = (fun l ↦ ((realPart (Z l) : selfAdjoint A) : A)) +
      I • fun l ↦ ((imaginaryPart (Z l) : selfAdjoint A) : A) := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, realPart_add_I_smul_imaginaryPart]
  conv_lhs => rw [hdec, map_add, map_smul]
  rw [H N K 1 hU F hi, H N K 1 hU F hi]
  rfl

variable (A) in
/-- **The derivative of the retained rows on the layered space at the trivial background**: for
rows `R j` on every level, the derivative at `0` of `Z ↦ structureNewCoordC F 1 R Z` on the
layered space (`layerCurlScaling`) is, row by row, the block-sum average of its level
(`fderiv_towerNewCoordC_one`): `Φ′(0) B (j, b) = Q^B_j(1) (ℜ B) b + i Q^B_j(1) (ℑ B) b`. This is
the linear map of which the right inverse of `exists_linearizingChange_structureNewCoordC_domain`
is a right inverse; the source's is `L^j η Q_j` on `Λ_j` (CMP 102b (157)). -/
theorem fderiv_structureNewCoordC_one_layer [FiniteDimensional ℂ A]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (N K : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (B : ScaledSup (layerCurlScaling A L K N Ω)) :
    fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) R
        (ScaledSup.toFun Z)) 0 B = fun (j : Fin (K + 1)) (b : R j) ↦
        (towerBlockSumAverage F 1 j (fun l ↦ realPart (ScaledSup.toFun B l)) b.1 : A) +
          I • (towerBlockSumAverage F 1 j
            (fun l ↦ imaginaryPart (ScaledSup.toFun B l)) b.1 : A) := by
  obtain ⟨r, hr, H⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  have hU := towerLoopsNear_one (ι := ι) (A := A) (L := L) (N := N) (K := K) hr
  set T := (ScaledSup.equiv (layerCurlScaling A L K N Ω) :
    ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    with hTdef
  have hTB (Z : ScaledSup (layerCurlScaling A L K N Ω)) : T Z = ScaledSup.toFun Z := rfl
  have hj (j : Fin (K + 1)) (b : R j) : HasFDerivAt
      (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦ towerNewCoordC F
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j (ScaledSup.toFun Z) b)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
        (ι → ZMod (towerSize L N j)) ι ↦ A) b.1).comp ((fderiv ℂ (towerNewCoordC F
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j) 0).comp T)) 0 := by
    have h1 : HasFDerivAt (towerNewCoordC F
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j)
        (fderiv ℂ (towerNewCoordC F
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j) 0) (T 0) := by
      rw [map_zero]
      exact (H N K 1 hU F j.is_le).2.1.differentiableAt.hasFDerivAt
    refine ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
      (ι → ZMod (towerSize L N j)) ι ↦ A) b.1).hasFDerivAt.comp 0
        (h1.comp 0 T.hasFDerivAt)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ ?_)
    simp only [Function.comp_apply, hTB, ContinuousLinearMap.proj_apply]
  have hΦ := hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_pi.2 fun b ↦ hj j b
  unfold structureNewCoordC
  rw [hΦ.fderiv]
  funext j b
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [hTB, fderiv_towerNewCoordC_one F N K j.is_le]

variable (A) in
/-- **Witness of the right-inverse hypothesis of
`exists_linearizingChange_structureNewCoordC_domain`** at depth `K = 0`: the rows of the only
level read the field itself (`fderiv_structureNewCoordC_one_layer`, `towerBlockSumAverage_self`),
so the extension by zero `h w` (`w` on the rows, `0` elsewhere) is a right inverse of `Φ′(0)` with
`‖h‖ ≤ 4`: at depth `0` every layer is `0`, the link and plaquette weights are `1`, and
`‖curl Z(p)‖ ≤ 4 sup ‖Z‖`. -/
theorem exists_rightInverse_structureNewCoordC_one_layer_zero [FiniteDimensional ℂ A]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (N : ℕ) [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N 0)))
    (R : (j : Fin (0 + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    ∃ h : ((j : Fin (0 + 1)) → R j → A) →L[ℂ] ScaledSup (layerCurlScaling A L 0 N Ω),
      (∀ w, fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L 0 N Ω) ↦
        structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary A) R
          (ScaledSup.toFun Z)) 0 (h w) = w) ∧ ‖h‖ ≤ 4 := by
  classical
  -- the extension by zero
  let ext : ((j : Fin (0 + 1)) → R j → A) →ₗ[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N 0)) ι → A) :=
    LinearMap.pi fun l ↦ if hl : l ∈ R 0 then
      (LinearMap.proj (R := ℂ) (φ := fun _ : R 0 ↦ A) ⟨l, hl⟩) ∘ₗ
        (LinearMap.proj (R := ℂ) (φ := fun j : Fin (0 + 1) ↦ R j → A) 0) else 0
  have hext (w : (j : Fin (0 + 1)) → R j → A) (l : LatticeLink (ι → ZMod (towerSize L N 0)) ι) :
      ext w l = if hl : l ∈ R 0 then w 0 ⟨l, hl⟩ else 0 := by
    by_cases hl : l ∈ R 0
    · simp only [ext, LinearMap.pi_apply, dite_eq_left_of_eq_true (eq_true hl), LinearMap.coe_comp,
        Function.comp_apply, LinearMap.coe_proj, Function.eval]
    · simp only [ext, LinearMap.pi_apply, dite_eq_right_of_eq_false (eq_false hl),
        LinearMap.zero_apply]
  let h : ((j : Fin (0 + 1)) → R j → A) →L[ℂ] ScaledSup (layerCurlScaling A L 0 N Ω) :=
    (ScaledSup.equiv (layerCurlScaling A L 0 N Ω)).symm.toContinuousLinearMap.comp
      (LinearMap.toContinuousLinearMap ext)
  have hh (w : (j : Fin (0 + 1)) → R j → A) : ScaledSup.toFun (h w) = ext w := rfl
  have hsc (x : ι → ZMod (towerSize L N 0)) : (Multiscale.layerScale L 0 Ω x)⁻¹ = 1 := by
    rw [Multiscale.layerScale, Nat.le_zero.1 (Multiscale.layer_le 0 Ω x), pow_zero, inv_one]
  have hl (w : (j : Fin (0 + 1)) → R j → A) (l : LatticeLink (ι → ZMod (towerSize L N 0)) ι) :
      ‖ext w l‖ ≤ ‖w‖ := by
    rw [hext]
    split_ifs with hl
    · exact (norm_le_pi_norm (w 0) ⟨l, hl⟩).trans (norm_le_pi_norm w 0)
    · rw [norm_zero]; exact norm_nonneg _
  refine ⟨h, fun w ↦ ?_, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_⟩
  · rw [fderiv_structureNewCoordC_one_layer A F N 0 Ω R]
    funext j b
    obtain rfl : j = 0 := Fin.ext (by rw [Fin.val_zero]; exact Nat.lt_one_iff.1 j.isLt)
    have e : towerBlockSumAverage F (1 : LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary A)
        ((0 : Fin (0 + 1)) : ℕ) = LinearMap.id := towerBlockSumAverage_self F 1
    rw [e, LinearMap.id_apply, LinearMap.id_apply, realPart_add_I_smul_imaginaryPart, hh, hext,
      dite_eq_left_of_eq_true (eq_true b.2)]
  · refine (CurlNorm.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
    · rw [hsc, mul_one, hh]
      exact (hl w l).trans (by linarith [norm_nonneg w])
    · rw [hsc, one_pow, mul_one, hh, curlC_eq_sub]
      have t1 := norm_sub_le (ext w ⟨p.site, p.dir1⟩ + ext w ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        ext w ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (ext w ⟨p.site, p.dir2⟩)
      have t2 := norm_sub_le (ext w ⟨p.site, p.dir1⟩ + ext w ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
        (ext w ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)
      have t3 := norm_add_le (ext w ⟨p.site, p.dir1⟩) (ext w ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
      linarith [hl w ⟨p.site, p.dir1⟩, hl w ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
        hl w ⟨p.site + Pi.single p.dir2 1, p.dir1⟩, hl w ⟨p.site, p.dir2⟩]

/-! ### The flat `H` on the retained rows (M4) -/

/-- **(L4) in the algebra** (CMP 95 (1.11) iterated, CMP 99 (3.15) at `U = 1`): for the contour
family `contourFamily`, the block-sum average of level `i ≤ K` at the trivial field is
`L^{-d (K-i)}` times the line sums of the block of the link,
`Q^B_i(1) Y (c) = L^{-d (K-i)} ∑_{x ∈ B_{K-i}(c)} ∑_{t < L^{K-i}} Y(x + t e_μ, μ)`
(`map_towerBlockSumAverage_one` in every real coordinate). -/
theorem towerBlockSumAverage_one_coe {N K : ℕ} [NeZero N] {i : ℕ} (hi : i ≤ K)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A) =
      ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ •
        ∑ x ∈ Finset.univ.filter (fun x ↦ Multiscale.blockCorner L (K - i) x =
            towerCorner L N K i c.site),
          ∑ t ∈ Finset.range (L ^ (K - i)), (Y ⟨x + t • Pi.single c.dir 1, c.dir⟩ : A) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  rw [map_sub, map_towerBlockSumAverage_one φ hi, map_smul, smul_eq_mul, sub_eq_zero]
  simp only [Multiscale.blockLineSum, map_sum]

/-- **`Φ′(0)` of a level at the trivial field as line sums** (Bałaban's `L^j η Q_j`, `j = K - i`,
at `η = 1`: CMP 102b C.md:7–11 and (156)): for the contour family, the complexified block-sum
average of level `i` (the derivative at `0` of the chart of the level,
`fderiv_towerNewCoordC_one`) is `L^{-d (K-i)}` times the line sums of the block of the link. -/
theorem towerBlockSumAverage_one_realPart_add_imaginaryPart {N K : ℕ} [NeZero N] {i : ℕ}
    (hi : i ≤ K) (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
        (fun l ↦ realPart (Z l)) c : A) +
      I • (towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
        (fun l ↦ imaginaryPart (Z l)) c : A) =
      ((((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ Finset.univ.filter (fun x ↦ Multiscale.blockCorner L (K - i) x =
            towerCorner L N K i c.site),
          ∑ t ∈ Finset.range (L ^ (K - i)), Z ⟨x + t • Pi.single c.dir 1, c.dir⟩ := by
  rw [towerBlockSumAverage_one_coe hi, towerBlockSumAverage_one_coe hi, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_comm I, ← smul_add]
  congr 1
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ realPart_add_I_smul_imaginaryPart _

/-- **A retained row is a bond of the levels at its corner** (CMP 99 (1985), 75, (1.12)–(1.13);
CMP 99 (3.16)): for a domain sequence, a retained bond `b` of level `i` (`retainedBonds`) read at
its corner (`towerCorner`) is a bond of level `K - i` of the multiscale geometry
(`Multiscale.IsLevelBond`): the blocks of side `L^{K-i}` of its end points have layers `≤ K - i`
(no end point in `Ω_{K-i+1}`, `mem_levelInnerSites_towerIndex_iff`) and one of its corners has
layer `K - i` (an end point in `Λ_{K-i}`, `levelSites`). -/
theorem isLevelBond_towerCorner_of_mem_retainedBonds {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    {i : Fin (K + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K Ω i) :
    Multiscale.IsLevelBond Finset.univ L K Ω (K - i) (towerCorner L N K i b.site) b.dir := by
  have hi : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  have hL : 0 < L := NeZero.pos L
  obtain ⟨hend, hin₁, hin₂⟩ := mem_retainedBonds.1 hb
  have htgt : towerCorner L N K i (b.target (Pi.single · 1)) =
      towerCorner L N K i b.site + (L ^ (K - i)) • Pi.single b.dir 1 := by
    have h := towerCorner_add_nsmul_single hi b.site b.dir 1
    rw [one_smul, one_mul] at h
    exact h
  have hidx (s : ι → ZMod (towerSize L N i)) (x : ι → ZMod (towerSize L N K))
      (hx : Multiscale.blockCorner L (K - i) x = towerCorner L N K i s) :
      towerIndex L N K i x = s :=
    towerCorner_injective hi ((blockCorner_eq_towerCorner_towerIndex hi x).symm.trans hx)
  have hlay (s : ι → ZMod (towerSize L N i)) (hs : s ∉ levelInnerSites L N K Ω i)
      (x : ι → ZMod (towerSize L N K))
      (hx : Multiscale.blockCorner L (K - i) x = towerCorner L N K i s) :
      Multiscale.layer K Ω x ≤ K - i := by
    by_contra hlt
    have hlt' : K - i < Multiscale.layer K Ω x := not_le.1 hlt
    have hx0 : x ∈ Ω 0 := hΩ.antitone_le (Nat.zero_le _) (Multiscale.layer_le K Ω x)
      (Multiscale.mem_of_le_layer (fun j _ hj ↦ hΩ.antitone j hj) (by omega) le_rfl)
    exact hs (hidx s x hx ▸ (mem_levelInnerSites_towerIndex_iff hΩ hi x).2 ⟨hx0, hlt'⟩)
  have hcorner (s : ι → ZMod (towerSize L N i)) (hs : s ∈ levelSites L N K Ω i) :
      Multiscale.layer K Ω (towerCorner L N K i s) = K - i := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨-, hxl⟩ := Finset.mem_filter.1 hx
    refine (hΩ.layer_eq_of_blockCorner_eq hL ?_).trans hxl
    rw [hxl, blockCorner_towerCorner hi, blockCorner_eq_towerCorner_towerIndex hi]
  refine ⟨blockCorner_towerCorner hi b.site, fun x hx ↦ hlay b.site hin₁ x hx,
    fun x hx ↦ hlay _ hin₂ x (hx.trans htgt.symm), ?_, Or.inl (Finset.mem_univ _)⟩
  rcases hend with h | h
  · exact Or.inl (hcorner _ h)
  · exact Or.inr (htgt ▸ hcorner _ h)

/-- **The bond of the levels of a retained row**: the row `b` of level `j` read at its corner,
`(K - j, towerCorner b, μ)` (`isLevelBond_towerCorner_of_mem_retainedBonds`). -/
def retainedLevelBond {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) :
    Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω :=
  ⟨((⟨K - j, by omega⟩, towerCorner L N K j b.1.site), b.1.dir),
    isLevelBond_towerCorner_of_mem_retainedBonds hΩ b.2⟩

/-- **Distinct retained rows have distinct bonds of the levels**: the level is read from the
layer `K - j`, the link from its corner (`towerCorner_injective`). -/
theorem retainedLevelBond_injective {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω) :
    Function.Injective fun s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦
      retainedLevelBond hΩ s.1 s.2 := by
  rintro ⟨j, ⟨⟨s, μ⟩, hb⟩⟩ ⟨j', ⟨⟨s', μ'⟩, hb'⟩⟩ h
  simp only [retainedLevelBond, Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨⟨hj, hs⟩, hμ⟩ := h
  have hjj : j = j' := Fin.ext (by have := j.2; have := j'.2; omega)
  subst hjj hμ
  have hss := towerCorner_injective (Nat.le_of_lt_succ j.2) hs
  subst hss
  rfl

/-- **A sum over the retained rows is at most the sum over the bonds of the levels**, for a
nonnegative function of the bond (`retainedLevelBond_injective`). -/
theorem sum_retainedLevelBond_le {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (g : Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → ℝ)
    (hg : ∀ c, 0 ≤ g c) :
    ∑ j, ∑ b : retainedBonds L N K Ω j, g (retainedLevelBond hΩ j b) ≤ ∑ c, g c := by
  rw [← Fintype.sum_sigma' (fun j (b : retainedBonds L N K Ω j) ↦ g (retainedLevelBond hΩ j b))]
  exact Finset.sum_le_sum_of_injOn _ (retainedLevelBond_injective hΩ).injOn
    (Finset.subset_univ _) (fun _ _ ↦ le_rfl) fun c _ _ ↦ hg c

variable (A L K) in
/-- **The flat variational `H` on the retained rows and the layered space** (CMP 102b §C,
C.md:7–11 at `U = 1`, F.md:101): the datum `w` of the retained rows (`retainedBonds`, Bałaban's
`B` on `Λ_j`) is read as the datum `B(c) = m_c^d w(c)` of the bonds of the levels (the row `b` of
level `j` at its corner bond `c = (K - j, towerCorner b, μ)`, `retainedLevelBond`; `m_c = L^{K-j}`:
the carrier's line sums are `m_c^d` times Bałaban's `L^{j(c)} η Q_{j(c)}` at `η = 1`), and `H w`
is the colour-diagonal flat `H` (`Multiscale.flatVariationalH` at one colour acting on `A`-valued
data) on the links of the finest torus, as an element of the layered space
(`layerCurlScaling`). The minimisation is the one of `FlatMinimizer` on the whole torus
(`S = univ`, the Landau projection of the geometry on the torus): every bond of layer `0` is
constrained (`Q₀ = 1`), those outside `Ω₀` to `0`. For `Ω₀` the torus this is the source's `H`;
for `Ω₀` a proper subset the identification with the source's operators on `Ω₀` (C.md:7–9 for
the sequence `{Ω′_j}`) is owed (Divergences E2-ROUTE). -/
noncomputable def towerFlatVariationalH [FiniteDimensional ℂ A] (N : ℕ) [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι) :
    ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω) :=
  (ScaledSup.equiv (layerCurlScaling A L K N Ω)).symm.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun w l ↦ ∑ j, ∑ b : retainedBonds L N K Ω j,
            (if hc : Multiscale.IsLevelBond Finset.univ L K Ω (K - j)
                (towerCorner L N K j b.1.site) b.1.dir then
              ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι *
                Multiscale.flatVariationalH Unit o L K Ω
                  ⟨((l.site, l.dir), ()), Or.inl (Finset.mem_univ _)⟩
                  (⟨((⟨K - j, by omega⟩, towerCorner L N K j b.1.site), b.1.dir), hc⟩, ())
            else 0) • w j b
         map_add' := fun w w' ↦ by
            funext l
            simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
         map_smul' := fun a w ↦ by
            funext l
            simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦
              smul_comm _ _ _ } :
        ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →ₗ[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)))

/-- **The flat `H` on a domain sequence**: `H w (l) = ∑_{rows} m_c^d H(l, c) w(c)`, `c` the bond
of the levels of the row (`retainedLevelBond`). -/
theorem towerFlatVariationalH_apply [FiniteDimensional ℂ A] {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (o : List ι) (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l =
      ∑ j, ∑ b : retainedBonds L N K Ω j, (((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι *
        Multiscale.flatVariationalH Unit o L K Ω ⟨((l.site, l.dir), ()), Or.inl (Finset.mem_univ _)⟩
          (retainedLevelBond hΩ j b, ())) • w j b := by
  change ∑ j, ∑ b : retainedBonds L N K Ω j, _ = _
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [dite_eq_left (isLevelBond_towerCorner_of_mem_retainedBonds hΩ b.2)]
  rfl

/-- **The flat `H` is a right inverse of `Φ′(0)` on the retained rows** (CMP 102b C.md:9,
"`L^j η Q_j H B = B` on `Λ_j`"), for the contour family `contourFamily`: on a domain sequence, if
the line sums of the columns of the flat `H` are `δ` (`Q H = 1`, the first clause of
`Multiscale.exists_norm_flatVariationalH_le`), then `Φ′(0) (H w) = w` for the derivative at `0`
of the retained rows on the layered space (`fderiv_structureNewCoordC_one_layer`,
`towerBlockSumAverage_one_realPart_add_imaginaryPart`): the line sums of the row `b₀` read the
column of the row `b` as `δ_{b b₀}` (`retainedLevelBond_injective`), and `m^{-d} m^d = 1`. -/
theorem fderiv_structureNewCoordC_one_towerFlatVariationalH [FiniteDimensional ℂ A]
    {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι)
    (hQH : ∀ c c' : Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K)))
        L K Ω,
      ∑ x ∈ Finset.univ.filter (fun x ↦ Multiscale.blockCorner L c'.1.1.1 x = c'.1.1.2),
        ∑ t ∈ Finset.range (L ^ (c'.1.1.1 : ℕ)), Multiscale.flatVariationalH Unit o L K Ω
          ⟨((x + t • Pi.single c'.1.2 1, c'.1.2), ()), Or.inl (Finset.mem_univ _)⟩ (c, ()) =
        if c' = c then 1 else 0)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 (towerFlatVariationalH A L K N Ω o w) =
      w := by
  rw [fderiv_structureNewCoordC_one_layer A contourFamily N K Ω (retainedBonds L N K Ω)]
  funext j₀ b₀
  have hj₀ : (j₀ : ℕ) ≤ K := Nat.le_of_lt_succ j₀.2
  rw [towerBlockSumAverage_one_realPart_add_imaginaryPart hj₀]
  simp only [towerFlatVariationalH_apply hΩ]
  -- exchange the line sums of the row `b₀` with the sum over the rows
  have hswap (S : Finset (ι → ZMod (towerSize L N K))) (T : Finset ℕ)
      (F : (ι → ZMod (towerSize L N K)) → ℕ → (j : Fin (K + 1)) →
        retainedBonds L N K Ω j → A) :
      ∑ x ∈ S, ∑ t ∈ T, ∑ j, ∑ b, F x t j b = ∑ j, ∑ b, ∑ x ∈ S, ∑ t ∈ T, F x t j b := by
    calc _ = ∑ x ∈ S, ∑ j, ∑ t ∈ T, ∑ b, F x t j b :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ x ∈ S, ∑ t ∈ T, ∑ b, F x t j b := Finset.sum_comm
      _ = ∑ j, ∑ x ∈ S, ∑ b, ∑ t ∈ T, F x t j b :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hswap]
  simp only [← Finset.sum_smul, ← Finset.mul_sum]
  have hcol (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) :
      ∑ x ∈ Finset.univ.filter (fun x ↦ Multiscale.blockCorner L (K - j₀) x =
          towerCorner L N K j₀ b₀.1.site),
        ∑ t ∈ Finset.range (L ^ (K - (j₀ : ℕ))), Multiscale.flatVariationalH Unit o L K Ω
          ⟨((x + t • Pi.single b₀.1.dir 1, b₀.1.dir), ()), Or.inl (Finset.mem_univ _)⟩
          (retainedLevelBond hΩ j b, ()) =
        if retainedLevelBond hΩ j₀ b₀ = retainedLevelBond hΩ j b then 1 else 0 :=
    hQH (retainedLevelBond hΩ j b) (retainedLevelBond hΩ j₀ b₀)
  simp only [hcol]
  rw [Finset.sum_eq_single j₀, Finset.sum_eq_single b₀]
  · rw [ite_eq_left rfl, mul_one, smul_smul]
    have hm : ((((L : ℝ) ^ (Fintype.card ι * (K - (j₀ : ℕ))))⁻¹ : ℝ) : ℂ) *
        ((L : ℂ) ^ (K - (j₀ : ℕ))) ^ Fintype.card ι = 1 := by
      rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, ← pow_mul,
        mul_comm (K - (j₀ : ℕ)), inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))]
    rw [hm, one_smul]
  · intro b _ hb
    rw [ite_eq_right, mul_zero, zero_smul]
    intro h
    exact hb (eq_of_heq (Sigma.mk.inj_iff.1 (retainedLevelBond_injective hΩ h)).2).symm
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [ite_eq_right, mul_zero, zero_smul]
    intro h
    exact hj (Sigma.mk.inj_iff.1 (retainedLevelBond_injective hΩ h)).1.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The operator bound of the flat `H` in the layered norm, from its kernel bounds** (CMP 102b
C.md:13 at `U = 1`: "`|H B| ≤ B₀ (L^j η)^{-1} |B|`, `|∇ H B| ≤ B₀ (L^j η)^{-2} |B|` on `Ω_j`"):
on a domain sequence, if the kernel of the flat `H` has the bounds of (161) with a weight `Ψ ≥ 0`
whose count with `m_c⁻¹` gains the scale of the site, `∑_c m_c⁻¹ Ψ(x, c) ≤ ℓ(x)⁻¹ C`, then
`‖H‖ ≤ 2 B₀ C` on the layered space: `ℓ(x) |H w (x, ν)| ≤ B₀ C ‖w‖`, and the curl through two
first differences, `ℓ(x)² |curl H w (p)| ≤ 2 B₀ C ‖w‖`. The data are rows of the layered space,
`B(c) = m_c^d w(c)` (`towerFlatVariationalH`), so `m_c^{-d}` of (161) is absorbed. -/
theorem norm_towerFlatVariationalH_le [FiniteDimensional ℂ A] {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (o : List ι) {B₀ C : ℝ} (hB₀ : 0 ≤ B₀) (hC : 0 ≤ C)
    (Ψ : (ι → ZMod (towerSize L N K)) →
      Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → ℝ)
    (hΨ : ∀ x c, 0 ≤ Ψ x c)
    (hval : ∀ x ν c, ‖Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ())‖ ≤
      B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Ψ x c *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (hgrad : ∀ x ν μ c, ‖Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x + Pi.single μ 1, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ()) -
      Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ())‖ ≤
      B₀ * (Multiscale.layerScale L K Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Ψ x c * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (hcount : ∀ x, ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Ψ x c ≤
      (Multiscale.layerScale L K Ω x)⁻¹ * C) :
    ‖towerFlatVariationalH A L K N Ω o‖ ≤ 2 * B₀ * C := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hℓ (x : ι → ZMod (towerSize L N K)) : 0 ≤ (Multiscale.layerScale L K Ω x)⁻¹ :=
    inv_nonneg.2 (Multiscale.layerScale_pos (NeZero.pos L) x).le
  -- an entry of the kernel times `m_c^d`
  have hent (V B : ℝ) (x : ι → ZMod (towerSize L N K))
      (c : Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω)
      (hV : V ≤ B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Ψ x c *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) :
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * V ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Ψ x c) := by
    have hp : (0 : ℝ) < ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι := by positivity
    calc _ ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
          (B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Ψ x c *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) := mul_le_mul_of_nonneg_left hV hp.le
      _ = B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
            (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Ψ x c) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp.ne', mul_one]
  -- a row of the kernel against the data
  have hrow (a : (j : Fin (K + 1)) → retainedBonds L N K Ω j → ℂ) (B : ℝ) (hB : 0 ≤ B)
      (x : ι → ZMod (towerSize L N K))
      (ha : ∀ j b, ‖a j b‖ ≤ B * (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ *
        Ψ x (retainedLevelBond hΩ j b)))
      (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
      ‖∑ j, ∑ b, a j b • w j b‖ ≤ B * ((Multiscale.layerScale L K Ω x)⁻¹ * C) * ‖w‖ := by
    have hg (c : Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω) :
        0 ≤ B * (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Ψ x c) :=
      mul_nonneg hB (mul_nonneg (by positivity) (hΨ x c))
    calc ‖∑ j, ∑ b, a j b • w j b‖
        ≤ ∑ j, ∑ b : retainedBonds L N K Ω j,
          B * (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ *
            Ψ x (retainedLevelBond hΩ j b)) * ‖w‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
          rw [norm_smul]
          exact mul_le_mul (ha j b) ((norm_le_pi_norm (w j) b).trans (norm_le_pi_norm w j))
            (norm_nonneg _) (hg _)
      _ = (∑ j, ∑ b : retainedBonds L N K Ω j,
          B * (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ *
            Ψ x (retainedLevelBond hΩ j b))) * ‖w‖ := by
          simp only [Finset.sum_mul]
      _ ≤ (∑ c, B * (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Ψ x c)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (sum_retainedLevelBond_le hΩ _ hg) (norm_nonneg _)
      _ ≤ B * ((Multiscale.layerScale L K Ω x)⁻¹ * C) * ‖w‖ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcount x) hB)
            (norm_nonneg _)
  have h2BC : 0 ≤ 2 * B₀ * C := mul_nonneg (mul_nonneg zero_le_two hB₀) hC
  refine ContinuousLinearMap.opNorm_le_bound _ h2BC fun w ↦ ?_
  refine (CurlNorm.norm_le_iff (mul_nonneg h2BC (norm_nonneg w))).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · rw [towerFlatVariationalH_apply hΩ]
    refine (hrow _ B₀ hB₀ l.site (fun j b ↦ ?_) w).trans ?_
    · rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      exact hent _ B₀ l.site (retainedLevelBond hΩ j b) (hval l.site l.dir _)
    · have h0 := mul_nonneg (mul_nonneg (mul_nonneg hB₀ hC) (norm_nonneg w)) (hℓ l.site)
      nlinarith
  · set Z := ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) with hZ
    have hdiff (x : ι → ZMod (towerSize L N K)) (μ ν : ι) :
        ‖Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩‖ ≤
          B₀ * (Multiscale.layerScale L K Ω x)⁻¹ *
            ((Multiscale.layerScale L K Ω x)⁻¹ * C) * ‖w‖ := by
      rw [hZ, towerFlatVariationalH_apply hΩ, towerFlatVariationalH_apply hΩ,
        ← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib, ← sub_smul, ← mul_sub]
      refine hrow _ _ (mul_nonneg hB₀ (hℓ x)) x (fun j b ↦ ?_) w
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      exact hent _ _ x (retainedLevelBond hΩ j b) (hgrad x ν μ _)
    rw [curlC_eq_sub]
    have e : Z ⟨p.site, p.dir1⟩ + Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - Z ⟨p.site, p.dir2⟩ =
        (Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ - Z ⟨p.site, p.dir2⟩) -
          (Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - Z ⟨p.site, p.dir1⟩) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (hdiff p.site p.dir1 p.dir2)
      (hdiff p.site p.dir2 p.dir1)).trans (le_of_eq ?_))
    ring

variable (A L K) in
/-- **The flat Landau rows `R ∂*` on the layered space** (CMP 102b (153), (157):
`R ∂^{η*} A = 0`, `R` defined for the domain sequence; C.md:7–11 at `U = 1`): the matrix
`Multiscale.flatLandauCodiff` at one colour (the Landau projection of the axial cell sum along `o`
after the adjoint flat differences) acting on the `A`-valued `1`-forms of the finest torus. -/
noncomputable def towerFlatLandau [FiniteDimensional ℂ A] (N : ℕ) [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι) :
    ScaledSup (layerCurlScaling A L K N Ω) →ₗ[ℂ]
      ({x : (ι → ZMod (towerSize L N K)) × Unit //
        x.1 ∈ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))} → A) :=
  ({ toFun := fun Z x ↦ ∑ b, Multiscale.flatLandauCodiff Unit o L K Ω x b •
          Z ⟨b.1.1.1, b.1.1.2⟩
     map_add' := fun Z Z' ↦ by
        funext x
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
     map_smul' := fun a Z ↦ by
        funext x
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ smul_comm _ _ _ } :
    (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →ₗ[ℂ]
      ({x : (ι → ZMod (towerSize L N K)) × Unit //
        x.1 ∈ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))} → A)).comp
    (ScaledSup.equiv (layerCurlScaling A L K N Ω)).toLinearEquiv.toLinearMap

/-- **The Landau rows vanish on the range of the flat `H`** (CMP 102b C.md:9, "`R D* H B = 0`";
rs17 (7.7)): on a domain sequence, if `R D*` kills every column of the flat `H` (the second clause
of `Multiscale.exists_norm_flatVariationalH_le`), then `R ∂* (H w) = 0` for every row datum. -/
theorem towerFlatLandau_towerFlatVariationalH [FiniteDimensional ℂ A] {N K Mc : ℕ} [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (o : List ι)
    (hRD : ∀ c : Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω,
      Matrix.mulVec (Multiscale.flatLandauCodiff Unit o L K Ω)
        (fun b ↦ Multiscale.flatVariationalH Unit o L K Ω b (c, ())) = 0)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    towerFlatLandau A L K N Ω o (towerFlatVariationalH A L K N Ω o w) = 0 := by
  funext x
  change ∑ b, Multiscale.flatLandauCodiff Unit o L K Ω x b •
    ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨b.1.1.1, b.1.1.2⟩ = 0
  simp only [towerFlatVariationalH_apply hΩ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b' _ ↦ ?_
  rw [← Finset.sum_smul]
  have h := congrFun (hRD (retainedLevelBond hΩ j b')) x
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
  have hs : ∑ b, Multiscale.flatLandauCodiff Unit o L K Ω x b *
      (((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * Multiscale.flatVariationalH Unit o L K Ω
        ⟨((b.1.1.1, b.1.1.2), ()), Or.inl (Finset.mem_univ _)⟩ (retainedLevelBond hΩ j b', ())) =
      0 := by
    simp only [mul_left_comm _ (((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ h
  rw [hs, zero_smul]

variable (A L) in
/-- **CMP 102b C.md:7–13 at `U = 1` in the layered norm** (the flat `H` of §C: "`L^j η Q_j H B = B`
on `Λ_j`, `R D* H B = 0`", "`|H B| ≤ B₀ (L^j η)^{-1} |B|`, `|∇ H B| ≤ B₀ (L^j η)^{-2} |B|` on
`Ω_j`", Theorem 3.12 of CMP 99b; M4 of the design note): there are `η′ ≥ 0` and `ϱ₀`, depending on
`d` and `L` only, such that for every volume, depth, domain sequence separated by `ϱ ≥ ϱ₀`
(CMP 99 (1.4), `ϱ = R M₁`, `R` "sufficiently large") and axial order `o`, the flat `H` on the
retained rows (`towerFlatVariationalH`) is a right inverse of `Φ′(0)` (the derivative at `0` of
the retained rows on the layered space, for the contour family `contourFamily`), is killed by
the Landau rows (`towerFlatLandau`, `R ∂* H = 0`) and has `‖H‖ ≤ η′`, uniformly in the volume,
the depth, the domains and the order. Proof: the kernel form
of (161) (`Multiscale.exists_norm_flatVariationalH_le`), the count (162) with the gain `ℓ(x)⁻¹`
(`Multiscale.sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale`),
`fderiv_structureNewCoordC_one_towerFlatVariationalH` and `norm_towerFlatVariationalH_le`. This
is the right-inverse hypothesis of `exists_linearizingChange_structureNewCoordC_domain` at the
source `H`, with `η′` independent of the depth (contrast:
`inv_le_norm_of_fderiv_scaledStructureNewCoordC_one` at constant spacing). -/
theorem exists_rightInverse_towerFlatVariationalH [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ η' ϱ₀ : ℝ, 0 ≤ η' ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      (∀ w, fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
          (towerFlatVariationalH A L K N Ω o w) = w) ∧
      (∀ w, towerFlatLandau A L K N Ω o (towerFlatVariationalH A L K N Ω o w) = 0) ∧
      ‖towerFlatVariationalH A L K N Ω o‖ ≤ η' := by
  obtain ⟨B₀, δ₀, ϱ₁, hB₀, hδ₀, H⟩ := Multiscale.exists_norm_flatVariationalH_le ι hL
  obtain ⟨ϱ₂, hϱ₂⟩ := Filter.eventually_atTop.1 (Multiscale.eventually_le_mul_sub_one
    (2 * Fintype.card ι * Real.log L) (by positivity : (0 : ℝ) < δ₀ / 4 / 2))
  have hS := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₀ / 4) (by positivity)
  have h12 : 0 ≤ 1 + 2 / δ₀ := by have := div_pos two_pos hδ₀; linarith
  have hC : 0 ≤ 2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 4)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h12) hS.le)
  refine ⟨2 * B₀ * (2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 4))), max ϱ₁ (max ϱ₂ 2),
    mul_nonneg (mul_nonneg zero_le_two hB₀) hC, fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' ↦ ?_⟩
  have hϱ1 : ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ3 : (1 : ℝ) < ϱ := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
    linarith
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  obtain ⟨hQH, hRD, hker⟩ := H ϱ hϱ1 (towerSize L N K) K Ω o hgeom ho ho' hsep
  refine ⟨fderiv_structureNewCoordC_one_towerFlatVariationalH hΩ o hQH,
    towerFlatLandau_towerFlatVariationalH hΩ o hRD, ?_⟩
  refine norm_towerFlatVariationalH_le hΩ o hB₀ hC _ ?_ (fun x ν c ↦ (hker x ν c).1)
    (fun x ν μ c ↦ (hker x ν c).2 μ) fun x ↦ ?_
  · exact fun _ _ ↦ (Real.exp_pos _).le
  · refine le_trans (Finset.sum_le_sum fun c _ ↦ ?_)
      (Multiscale.sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale hgeom hϱ3 hsep hδ₀
        (hϱ₂ ϱ hϱ2) x)
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
      (by positivity)
    exact le_add_of_nonneg_left (Multiscale.layerDist_nonneg (Nat.cast_nonneg L) _ _)

variable (A L) in
/-- **CMP 102b (157) at `U₀ = 1` with the source `H`** (F.md:87–93: "we make the change of
variables `A = A′ − H D(A′)`. The configuration `A′` satisfies (152) with 36 instead of 9 on the
right-hand side. We have to assume that `36 d L² B₁ M ε₀ ≤ a₃` …", with `R ∂^{η*} A′ = 0`,
`L^j η Q_j A′ = B` on `Λ′_j`; the construction of §C, C.md:21–75, (47)–(62)): there are
`a₃ > 0`, `K₂ ≥ 0` and `ϱ₀`, depending on `d`, `L` and `A` only, such that for every volume with
`2 (R + 1) ≤ L N`, depth, domain sequence separated by `ϱ ≥ ϱ₀` and axial order `o`, with `H` the
flat variational operator on the retained rows (`towerFlatVariationalH`) and the contour family
`contourFamily`, there is `D`, holomorphic on the layered ball of radius `a₃`, with
* `Φ(A′ − H D(A′)) = Φ′(0) A′` and `‖D(A′)‖ ≤ K₂ ‖A′‖²` there ((49), (55): the change turns the
  constraints `Q_j(η A) = B` on `Λ_j` into the linear ones `L^j η Q_j A′ = B`);
* `R ∂* (A′ − H D(A′)) = R ∂* A′` (the Landau rows `towerFlatLandau`, since `R D* H = 0`,
  C.md:9), so `R ∂* A = 0` iff `R ∂* A′ = 0`;
* **the printed constants**: for every `c` with `36 c ≤ a₃`, every `A` with `‖A‖ < 9 c` ((152)
  with `9`) is `A′ − H D(A′)` for exactly one `A′` with `‖A′‖ ≤ 36 c`, and `‖A′‖ < 36 c` ("`A′`
  satisfies (152) with 36 instead of 9"; the proof gives `‖A′‖ ≤ 27 c`).
The radius and the constants do not depend on the volume, the depth, the domains or the order:
`exists_linearizingChange_structureNewCoordC_domain` at the source `H`
(`exists_rightInverse_towerFlatVariationalH`), and the coverage by the contraction
`exists_unique_sub_eq_of_lipschitz` (`H D` is `1/2`-Lipschitz on the half ball, Cauchy).
NOT the source statement in the norm (the curl replaces the full gradient: a larger ball, so the
conclusions are stronger), in the explicit volume bound, and, for `Ω₀` a proper subset of the
torus, in the operators `H` and `R` (those of the torus geometry, `towerFlatVariationalH`); the
background is `U₀ = 1` (CMP 102b §F, F.md:101). -/
theorem exists_linearizingChange_towerFlatVariationalH [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ a₃ > 0, ∃ K₂ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∃ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A,
        AnalyticOnNhd ℂ D (ball 0 a₃) ∧
        (∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) a₃,
          structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω)
              (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o (D A'))) =
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 A' ∧
          ‖D A'‖ ≤ K₂ * ‖A'‖ ^ 2) ∧
        (∀ A', towerFlatLandau A L K N Ω o (A' - towerFlatVariationalH A L K N Ω o (D A')) =
          towerFlatLandau A L K N Ω o A') ∧
        ∀ c : ℝ, 36 * c ≤ a₃ → ∀ A₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖A₀‖ < 9 * c →
          ∃ A', ‖A'‖ < 36 * c ∧ A' - towerFlatVariationalH A L K N Ω o (D A') = A₀ ∧
            ∀ A'' : ScaledSup (layerCurlScaling A L K N Ω), ‖A''‖ ≤ 36 * c →
              A'' - towerFlatVariationalH A L K N Ω o (D A'') = A₀ → A'' = A' := by
  obtain ⟨r, hr, M, hM, Hch⟩ := exists_linearizingChange_structureNewCoordC_domain (ι := ι)
    (W := ℂ) A L hL
  obtain ⟨η', ϱ₁, hη', Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) A L hL
  have hK₂ : 0 ≤ 2 * (24 * M / r ^ 2) := by have := hM; positivity
  have hq : 0 ≤ 4 * (24 * M / r ^ 2) * η' := mul_nonneg (by have := hM; positivity) hη'
  have hp : 0 ≤ 4 * η' * (2 * (24 * M / r ^ 2)) := mul_nonneg (mul_nonneg (by norm_num) hη') hK₂
  set s : ℝ := min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)) with hs
  set β : ℝ := min s (1 / (4 * η' * (2 * (24 * M / r ^ 2)) + 1)) with hβ
  have hs0 : 0 < s := lt_min (by positivity) (one_div_pos.2 (by linarith))
  have hβ0 : 0 < β := lt_min hs0 (one_div_pos.2 (by linarith))
  have hβs : β ≤ s := min_le_left _ _
  have hβη : 4 * η' * (2 * (24 * M / r ^ 2)) * β ≤ 1 := by
    have h1 : β ≤ 1 / (4 * η' * (2 * (24 * M / r ^ 2)) + 1) := min_le_right _ _
    have h2 : 4 * η' * (2 * (24 * M / r ^ 2)) * β ≤
        4 * η' * (2 * (24 * M / r ^ 2)) * (1 / (4 * η' * (2 * (24 * M / r ^ 2)) + 1)) :=
      mul_le_mul_of_nonneg_left h1 hp
    refine h2.trans ?_
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  refine ⟨β / 2, by positivity, 2 * (24 * M / r ^ 2), hK₂,
    max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' ↦ ?_⟩
  obtain ⟨hri, hRH, hHn⟩ := Hri ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ o ho ho'
  obtain ⟨D, hDan, hD, -, -⟩ := Hch contourFamily isContourChoice_contourFamily N K Mc ϱ Ω
    hΩ hN ((le_max_right _ _).trans hϱ) (towerFlatVariationalH A L K N Ω o) η' hri hHn
  have hDβ : AnalyticOnNhd ℂ D (ball 0 β) := hDan.mono (ball_subset_ball hβs)
  have hDn (z : ScaledSup (layerCurlScaling A L K N Ω)) (hz : z ∈ ball 0 β) :
      ‖D z‖ ≤ 2 * (24 * M / r ^ 2) * ‖z‖ ^ 2 :=
    (hD z (ball_subset_ball hβs hz)).2
  have hDb (z : ScaledSup (layerCurlScaling A L K N Ω)) (hz : z ∈ ball 0 β) :
      ‖D z‖ ≤ 2 * (24 * M / r ^ 2) * β ^ 2 := by
    refine (hDn z hz).trans (mul_le_mul_of_nonneg_left ?_ hK₂)
    exact pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le 2
  refine ⟨D, hDβ.mono (ball_subset_ball (by linarith)),
    fun A' hA' ↦ hD A' (ball_subset_ball (by linarith) hA'),
    fun A' ↦ by rw [map_sub, hRH, sub_zero], fun c hc A₀ hA₀ ↦ ?_⟩
  have hc0 : 0 < c := by have := norm_nonneg A₀; linarith
  have hcl (x : ScaledSup (layerCurlScaling A L K N Ω))
      (hx : x ∈ closedBall (0 : ScaledSup (layerCurlScaling A L K N Ω)) (36 * c)) :
      ‖x‖ ≤ β / 2 := (mem_closedBall_zero_iff.1 hx).trans (by linarith)
  have hcb (x : ScaledSup (layerCurlScaling A L K N Ω))
      (hx : x ∈ closedBall (0 : ScaledSup (layerCurlScaling A L K N Ω)) (36 * c)) :
      x ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) β :=
    mem_ball_zero_iff.2 ((hcl x hx).trans_lt (by linarith))
  -- `H D` maps the closed ball of radius `36 c` into the one of radius `9 c`
  have hP : ∀ x ∈ closedBall (0 : ScaledSup (layerCurlScaling A L K N Ω)) (36 * c),
      ‖towerFlatVariationalH A L K N Ω o (D x)‖ ≤ 36 * c / 4 := fun x hx ↦ by
    have hxn := mem_closedBall_zero_iff.1 hx
    have h1 := (towerFlatVariationalH A L K N Ω o).le_of_opNorm_le hHn (D x)
    have h2 : η' * ‖D x‖ ≤ η' * (2 * (24 * M / r ^ 2) * ((36 * c) * (36 * c))) := by
      refine mul_le_mul_of_nonneg_left ((hDn x (hcb x hx)).trans ?_) hη'
      refine mul_le_mul_of_nonneg_left ?_ hK₂
      rw [sq]
      exact mul_le_mul hxn hxn (norm_nonneg _) (by linarith)
    have h3 : η' * (2 * (24 * M / r ^ 2) * ((36 * c) * (36 * c))) ≤
        (36 * c) * (η' * (2 * (24 * M / r ^ 2)) * (β / 2)) := by
      have e : η' * (2 * (24 * M / r ^ 2) * ((36 * c) * (36 * c))) =
          (36 * c) * (η' * (2 * (24 * M / r ^ 2)) * (36 * c)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg hη' hK₂)) (by linarith)
    have h4 : (36 * c) * (η' * (2 * (24 * M / r ^ 2)) * (β / 2)) ≤ 36 * c / 4 := by
      have : η' * (2 * (24 * M / r ^ 2)) * (β / 2) ≤ 1 / 4 := by nlinarith
      nlinarith
    linarith
  -- `H D` is `1/2`-Lipschitz there (Cauchy on the ball of radius `β`)
  have hlip : ∀ x ∈ closedBall (0 : ScaledSup (layerCurlScaling A L K N Ω)) (36 * c),
      ∀ y ∈ closedBall (0 : ScaledSup (layerCurlScaling A L K N Ω)) (36 * c),
      ‖towerFlatVariationalH A L K N Ω o (D x) - towerFlatVariationalH A L K N Ω o (D y)‖ ≤
        1 / 2 * ‖x - y‖ := fun x hx y hy ↦ by
    have h1 := norm_sub_le_of_ball_zero hβ0 hDβ hDb (hcl x hx) (hcl y hy)
    rw [← map_sub]
    refine ((towerFlatVariationalH A L K N Ω o).le_of_opNorm_le hHn _).trans ?_
    have e : 2 * (2 * (24 * M / r ^ 2) * β ^ 2) / β = 2 * (2 * (24 * M / r ^ 2)) * β := by
      field_simp
    rw [e] at h1
    calc η' * ‖D x - D y‖ ≤ η' * (2 * (2 * (24 * M / r ^ 2)) * β * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left h1 hη'
      _ = (4 * η' * (2 * (24 * M / r ^ 2)) * β) / 2 * ‖x - y‖ := by ring
      _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨A', hA'n, hA'eq, hA'u⟩ := exists_unique_sub_eq_of_lipschitz
    (fun B ↦ towerFlatVariationalH A L K N Ω o (D B)) (by linarith) hP hlip A₀ (by linarith)
  exact ⟨A', by linarith, hA'eq, fun A'' hA'' h ↦ hA'u A'' (mem_closedBall_zero_iff.2 hA'') h⟩

end Layered

end LatticeGauge
