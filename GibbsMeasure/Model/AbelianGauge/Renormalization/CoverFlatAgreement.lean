/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairSideTrajectory
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ExtractionSign
public import GibbsMeasure.Mathlib.Data.Fintype.Defs

/-!
# Agreement on flat polymers under the common lift

QED3.tex 31a47c5, "A common local algebra" (l.13058–13112): for a nonempty covering union `X̃` of
partition cubes, `diam X̃` is the largest side of its smallest rectangular cube union; `X̃` is
admissible if `diam X̃ ≤ ℓ₁ - 14 d M` (`d = 2L + 1`, `ℓ₁` the smaller side), and a polymer is
flat if it is the image of a connected admissible lift (l.13060–13068). prop:rgcov-common-lifts
(l.13070–13093) identifies the local Grassmann algebras of the two tori with the covering one, and
"for a local family, agreement means equality under this identification whenever the two
admissible connection pairs agree on `N(X̃)`" (l.13095–13097). thm:rgcov-step-comparison
(l.13179–13193) takes this agreement of the incoming activities as its hypothesis.

* `Extraction.AgreeOnFlat sc r E₁ E₂` (definition): the element form of the agreement. For every
  wall-connected covering polymer `X` with `|x_μ - y_μ| + r < K_i` on both tori, every finite set
  `B` of covering sites containing the sites over the cubes at distance at most one from `X` on
  which both reductions are injective, and every two connection pairs of the domains whose lifts
  agree on the links meeting `B`, the values of the two families at the reductions of `X` are the
  images `ι_{X̃}` (`coverGenMap`) of ONE covering element. The cubes at distance one carry the
  type-3 Hölder legs of `X` (`HolderPair.IsAdmissible`).
* `Extraction.agreeOnFlat_zero`: the zero families agree.
* `Extraction.vacuumCoeff_eq_of_eq_map_coverGenMap`,
  `Extraction.massCoeff_eq_of_eq_map_coverGenMap`: on a torus of side `N = s_c K` (stated for any
  `N` with that equation, so that no cast of the site types is needed), the local vacuum and mass
  coefficients at the reduction of `X` of a family whose value there is `ι_{X̃} x` are those of `x`
  on the cover (l.13217–13218: "the common constant and quadratic coefficients, volume and measure
  identify (rg-local-extractions)").
* `Extraction.exists_coverSiteBox`: a box of covering sites for a covering polymer through `0` of
  free-net size at most `L`, injective on both tori when they have at least `4L + 10` cubes per
  side.
* `chamberFlowPairAgree` (definition): the relation at the pair levels of the flow on two sides:
  `True` at level `0` (both activities are `𝓔_0 = 0`, l.13524), `AgreeOnFlat` with the margin
  `14 (2L + 1)` at the levels `j + 1`; `chamberFlowPairAgree_zero_level`.
* `chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq`: on two sides with
  `L + 1 + 14 (2L + 1) < L K'_{j+1}`, the relation gives the equality of the local mass and vacuum
  coefficients at the reductions of every small covering polymer through the base cube (small
  polymers are flat, l.13103–13105): the premise of
  `chamberFlowPairMassExtraction_eq_of_massCoeff_eq` and
  `chamberFlowPairVacuumExtraction_eq_of_vacuumCoeff_eq`.
* `chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_agree` (a REDUCTION): the scalar
  sequences of the flow on two sides agree up to a level `k` when the produced activities agree on
  flat polymers below it.

The outgoing clause of thm:rgcov-step-comparison, the agreement of the produced activities, is not
proved in this file.

## References

* QED3.tex (31a47c5): "A common local algebra" (l.13058–13112), prop:rgcov-common-lifts
  (l.13070–13093), thm:rgcov-step-comparison (l.13179–13319), the recursion (l.13521–13541).
* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), Proposition 5.1,
  eq:rgcov-local-agreement.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace SimpleGraph

namespace AbelianGauge

open Extraction Polymer OddCover

namespace Extraction

/-! ### The relation -/

/-- **Agreement on flat polymers under the common lift** (QED3.tex 31a47c5 l.13095–13097 with
prop:rgcov-common-lifts l.13070–13093; [CV1, eq:rgcov-local-agreement]): two activity families on
the tori `(ℤ/N₁)³` and `(ℤ/N₂)³` (cubes of side `s_c`, `K₁` and `K₂` cubes per side) agree on flat
polymers at the margin `r` when, for every wall-connected covering polymer `X` with
`|x_μ - y_μ| + r < K_i` on both tori, every finite set `B` of covering sites containing the sites
over the cubes at distance at most one from `X` on which both reductions are injective, and every
two connection pairs of the domains whose lifts agree on the links meeting `B`, there is one
covering element `x` whose images `ι_{X̃}` (`coverGenMap`) are the values of the two families at
the reductions of `X`. The print's margin is `r = 14 d`, `d = 2L + 1` (l.13066–13068). -/
def AgreeOnFlat (sc r : ℕ) {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂] {s : Type*}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))}
    (E₁ : Finset (Fin 3 → ZMod K₁) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ))
    (E₂ : Finset (Fin 3 → ZMod K₂) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)) : Prop :=
  ∀ X : Finset (Fin 3 → ℤ), ((cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
    (∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + (r : ℤ) < (K₁ : ℤ) ∧
      |x μ - y μ| + (r : ℤ) < (K₂ : ℤ)) →
    ∀ (B : Finset (Fin 3 → ℤ)) (hB₁ : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
      (hB₂ : Set.InjOn (latticeProj N₂) (B : Set (Fin 3 → ℤ))),
      (∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) →
      ∀ (ζ₁ : dom₁) (ζ₂ : dom₂),
        (∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
          l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
            ζ₁.1.1 (linkLatticeProj N₁ l) = ζ₂.1.1 (linkLatticeProj N₂ l) ∧
              ζ₁.1.2 (linkLatticeProj N₁ l) = ζ₂.1.2 (linkLatticeProj N₂ l)) →
        ∃ x : ExteriorAlgebra ℂ (CoverLeg B sc s ×ₗ Fin 2 → ℂ),
          E₁ (X.image (latticeProj K₁)) ζ₁ = ExteriorAlgebra.map (coverGenMap hB₁) x ∧
            E₂ (X.image (latticeProj K₂)) ζ₂ = ExteriorAlgebra.map (coverGenMap hB₂) x

/-- **The zero families agree on flat polymers** (QED3.tex 31a47c5 thm:rgcov-step-comparison
l.13187, "with `𝓔_i = 0` at `k = 0`"): `0 = ι_{X̃} 0` on both tori. -/
theorem agreeOnFlat_zero (sc r : ℕ) {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂] {s : Type*}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))} :
    AgreeOnFlat sc r (s := s)
      (fun (_ : Finset (Fin 3 → ZMod K₁)) (_ : dom₁) ↦ 0)
      (fun (_ : Finset (Fin 3 → ZMod K₂)) (_ : dom₂) ↦ 0) :=
  fun _ _ _ _ hB₁ hB₂ _ _ _ _ ↦ ⟨0, (map_zero (ExteriorAlgebra.map (coverGenMap hB₁))).symm,
    (map_zero (ExteriorAlgebra.map (coverGenMap hB₂))).symm⟩

/-! ### The local coefficients along the common lift -/

section Coefficients

variable {sc K N : ℕ} [NeZero sc] [NeZero K] [NeZero N] {s : Type*} [Finite s]
  {B : Finset (Fin 3 → ℤ)}

/-- **The vacuum coefficient of an image of a covering element** (QED3.tex 31a47c5 l.13217–13218;
[CV1, §5.4]): on the torus `(ℤ/N)³`, `N = s_c K`, if the value at the reduction of the covering
polymer `X` (all of whose sites lie in `B`) is `ι_{X̃} x`, the local vacuum coefficient there is
that of `x` on the cover. -/
theorem vacuumCoeff_eq_of_eq_map_coverGenMap (hN : N = sc * K)
    [LinearOrder (ActivityLeg N sc s)] [LinearOrder (CoverLeg B sc s)]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) {X : Finset (Fin 3 → ℤ)}
    (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B) (ν : ℝ)
    {E : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)}
    {x : ExteriorAlgebra ℂ (CoverLeg B sc s ×ₗ Fin 2 → ℂ)}
    (hE : E (X.image (latticeProj K)) = ExteriorAlgebra.map (coverGenMap hB) x) :
    vacuumCoeff (fun v : ChamberSite N ↦ cubeIndex sc K v.1) ν E (X.image (latticeProj K)) =
      vacuumCoeff (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ)) ν (fun _ ↦ x) X := by
  subst hN
  exact vacuumCoeff_eq_of_map (bijOn_coverSiteProj_sitesOver hB hBX) ν (coverGenMap hB) hE

/-- **The mass coefficient of an image of a covering element** (QED3.tex 31a47c5 l.13217–13218;
[CV1, §5.4]): on the torus `(ℤ/N)³`, `N = s_c K`, with the chamber extraction signs
`polymerLiftSign` and the ordinary generators of the first localization, if the value at the
reduction of the covering polymer `X` (its sites in `B`, differing by less than half the period) is
the image under `𝓔 ↦ 𝓔` on the activity legs of `ι_{X̃} x`, the local mass matrix there is that of
`x` on the cover without signs. -/
theorem massCoeff_eq_of_eq_map_coverGenMap (hN : N = sc * K) {B₁ : Type*} [Finite B₁]
    [LinearOrder (ActivityLeg N sc s)] [LinearOrder (FirstLeg N sc s B₁)]
    [LinearOrder (CoverLeg B sc s)]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) {X : Finset (Fin 3 → ℤ)}
    (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B)
    (hsmall : ∀ z z', latticeCoarse sc z ∈ X → latticeCoarse sc z' ∈ X → ∀ μ,
      2 * |z μ - z' μ| < sc * K) (ν : ℝ)
    {E : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ)}
    {x : ExteriorAlgebra ℂ (CoverLeg B sc s ×ₗ Fin 2 → ℂ)}
    (hE : E (X.image (latticeProj K)) = ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
      (ExteriorAlgebra.lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁)))
      (ExteriorAlgebra.map (coverGenMap hB) x)) :
    massCoeff (fun v : ChamberSite N ↦ cubeIndex sc K v.1) (ordinaryGen N sc s B₁ 0)
        (ordinaryGen N sc s B₁ 1) ν (polymerLiftSign sc K) E (X.image (latticeProj K)) =
      massCoeff (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
        (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν (fun _ _ ↦ (1 : ℂ)) (fun _ ↦ x) X := by
  subst hN
  obtain ⟨ε, hε, hσ⟩ := exists_polymerLiftSign_coverSiteProj (B := B) sc K hsmall
  have hf : ∀ i, ((Function.ExtendByZero.linearMap ℂ ℂ (ExteriorAlgebra.lexMap (Sum.inr :
      ActivityLeg (sc * K) sc s → FirstLeg (sc * K) sc s B₁))) ∘ₗ coverGenMap hB)
      (Pi.single i 1) = coverGenSign (sc * K) i • Pi.single (ExteriorAlgebra.lexMap (Sum.inr :
        ActivityLeg (sc * K) sc s → FirstLeg (sc * K) sc s B₁) (coverGenProj hB i)) 1 := by
    intro i
    rw [LinearMap.comp_apply, coverGenMap_single, map_smul,
      ExteriorAlgebra.extendByZero_single (ExteriorAlgebra.lexMap_injective Sum.inr_injective)]
  have hcomp : ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (ExteriorAlgebra.lexMap
      (Sum.inr : ActivityLeg (sc * K) sc s → FirstLeg (sc * K) sc s B₁)))
      (ExteriorAlgebra.map (coverGenMap hB) x) =
      ExteriorAlgebra.map ((Function.ExtendByZero.linearMap ℂ ℂ (ExteriorAlgebra.lexMap
        (Sum.inr : ActivityLeg (sc * K) sc s → FirstLeg (sc * K) sc s B₁))) ∘ₗ
          coverGenMap hB) x := by
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  refine massCoeff_eq_of_single (g := fun i ↦ ExteriorAlgebra.lexMap (Sum.inr :
      ActivityLeg (sc * K) sc s → FirstLeg (sc * K) sc s B₁) (coverGenProj hB i))
    ((ExteriorAlgebra.lexMap_injective Sum.inr_injective).comp (coverGenProj_injective hB)) hf
    (bijOn_coverSiteProj_sitesOver hB hBX) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun a b h ↦ by
      have := congrArg (fun g ↦ (ofLex g).2) h
      simp at this) ν (fun v hv v' hv' β β' ↦ ?_) (hE.trans hcomp)
  have h1 := hσ v (mem_filter.1 hv).2
  have h2 := hσ v' (mem_filter.1 hv').2
  have ha := latticeFermionSign_mul_self (sc * K) (v.1 : Fin 3 → ℤ)
  have hb := latticeFermionSign_mul_self (sc * K) (v'.1 : Fin 3 → ℤ)
  change polymerLiftSign sc K (X.image (latticeProj K)) (coverSiteProj (sc * K) v) *
      polymerLiftSign sc K (X.image (latticeProj K)) (coverSiteProj (sc * K) v') *
      (latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
        latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ)) = 1 * 1
  rw [h1, h2]
  linear_combination (latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
      latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
      (latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ) *
        latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ))) * hε +
    latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ) *
      latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ) * ha + hb

end Coefficients

/-! ### A box of covering sites for a small polymer -/

/-- **A box of covering sites for a small covering polymer** ([CV1, Proposition 5.1]: projection
is injective on a neighbourhood of a small lift; QED3.tex 31a47c5 l.13103–13104, "its connected
nonwrapping lift has diameter at most `(L + 3) M`"): for a covering polymer `Z ∋ 0` of free-net size
at most `L` and two tori of sides `N_i = s_c K_i` with `K_i ≥ 4L + 10`, the sites of the cubes with
`|c_μ| ≤ L + 2` form a finite set `B` containing the sites over the cubes at distance at most one
from `Z` (in particular the sites over `Z`), on which both reductions are injective, and the sites
over `Z` differ by less than half of each period. -/
theorem exists_coverSiteBox {sc K₁ K₂ N₁ N₂ L : ℕ} [NeZero sc] (hN₁ : N₁ = sc * K₁)
    (hN₂ : N₂ = sc * K₂) (h₁ : 4 * L + 10 ≤ K₁) (h₂ : 4 * L + 10 ≤ K₂)
    {Z : Finset (Fin 3 → ℤ)} (hZ0 : (0 : Fin 3 → ℤ) ∈ Z)
    (hZL : treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)) :
    ∃ B : Finset (Fin 3 → ℤ), Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)) ∧
      Set.InjOn (latticeProj N₂) (B : Set (Fin 3 → ℤ)) ∧
      (∀ z, ∀ y ∈ Z, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) ∧
      (∀ z, latticeCoarse sc z ∈ Z → z ∈ B) ∧
      (∀ z z', latticeCoarse sc z ∈ Z → latticeCoarse sc z' ∈ Z → ∀ μ,
        2 * |z μ - z' μ| < sc * K₁) ∧
      (∀ z z', latticeCoarse sc z ∈ Z → latticeCoarse sc z' ∈ Z → ∀ μ,
        2 * |z μ - z' μ| < sc * K₂) := by
  have hsc : (0 : ℤ) < sc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne sc)
  have hLsc : (0 : ℤ) ≤ (L : ℤ) * sc := by positivity
  have hK (K' : ℕ) (h : 4 * L + 10 ≤ K') : 4 * ((L : ℤ) * sc) + 10 * sc ≤ (sc : ℤ) * K' := by
    have hm := Nat.mul_le_mul_left sc h
    have e : ((sc * (4 * L + 10) : ℕ) : ℤ) = 4 * ((L : ℤ) * sc) + 10 * sc := by push_cast; ring
    have e' : ((sc * K' : ℕ) : ℤ) = (sc : ℤ) * K' := by push_cast; ring
    rw [← e, ← e']
    exact_mod_cast hm
  have hK₁ := hK K₁ h₁
  have hK₂ := hK K₂ h₂
  -- the box `-(L + 2) s_c ≤ z_μ ≤ (L + 3) s_c - 1`
  have hmem : ∀ z : Fin 3 → ℤ, z ∈ Fintype.piFinset (fun _ : Fin 3 ↦
      Finset.Icc (-((L : ℤ) * sc + 2 * sc)) ((L : ℤ) * sc + 3 * sc - 1)) ↔
      ∀ μ, -((L : ℤ) * sc + 2 * sc) ≤ z μ ∧ z μ ≤ (L : ℤ) * sc + 3 * sc - 1 := fun z ↦ by
    simp only [Fintype.mem_piFinset, Finset.mem_Icc]
  have hspread : ∀ z ∈ Fintype.piFinset (fun _ : Fin 3 ↦
      Finset.Icc (-((L : ℤ) * sc + 2 * sc)) ((L : ℤ) * sc + 3 * sc - 1)),
      ∀ z' ∈ Fintype.piFinset (fun _ : Fin 3 ↦
        Finset.Icc (-((L : ℤ) * sc + 2 * sc)) ((L : ℤ) * sc + 3 * sc - 1)), ∀ μ,
      |z μ - z' μ| ≤ 2 * ((L : ℤ) * sc) + 5 * sc - 1 := by
    intro z hz z' hz' μ
    obtain ⟨a1, a2⟩ := (hmem z).1 hz μ
    obtain ⟨b1, b2⟩ := (hmem z').1 hz' μ
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcube : ∀ z, ∀ y ∈ Z, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) →
      z ∈ Fintype.piFinset (fun _ : Fin 3 ↦
        Finset.Icc (-((L : ℤ) * sc + 2 * sc)) ((L : ℤ) * sc + 3 * sc - 1)) := by
    intro z y hy hzy
    refine (hmem z).2 fun μ ↦ ?_
    have htl : treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) + 1 +
        ((0 : ℕ) : ENNReal) < ((L + 2 : ℕ) : ENNReal) :=
      (add_le_add_three hZL le_rfl le_rfl).trans_lt (by exact_mod_cast (by omega : L + 1 < L + 2))
    have hyb := abs_sub_add_lt_of_treeLength_add_lt hy hZ0 μ htl
    simp only [Pi.zero_apply, sub_zero, Nat.cast_zero, add_zero] at hyb
    push_cast at hyb
    have hq := hzy μ
    obtain ⟨q, hq'⟩ : ∃ q, z μ / (sc : ℤ) = q := ⟨_, rfl⟩
    have hqz : latticeCoarse sc z μ = q := hq'
    rw [hqz, abs_le] at hq
    rw [abs_lt] at hyb
    have hlo : -((L : ℤ) + 2) ≤ q := by omega
    have hhi : q ≤ (L : ℤ) + 2 := by omega
    rw [← hq'] at hlo hhi
    have hlo' := (Int.le_ediv_iff_mul_le hsc).1 hlo
    have hhi' := (Int.ediv_le_iff_le_mul hsc).1 hhi
    have e1 : -((L : ℤ) + 2) * sc = -((L : ℤ) * sc + 2 * sc) := by ring
    have e2 : ((L : ℤ) + 2) * sc + sc = (L : ℤ) * sc + 3 * sc := by ring
    rw [e1] at hlo'
    rw [e2] at hhi'
    exact ⟨hlo', Int.le_sub_one_of_lt hhi'⟩
  have hover : ∀ z, latticeCoarse sc z ∈ Z → z ∈ Fintype.piFinset (fun _ : Fin 3 ↦
      Finset.Icc (-((L : ℤ) * sc + 2 * sc)) ((L : ℤ) * sc + 3 * sc - 1)) :=
    fun z hz ↦ hcube z _ hz fun μ ↦ by rw [sub_self, abs_zero]; exact zero_le_one
  have hinj (N K' : ℕ) (hN : N = sc * K') (hk : 4 * ((L : ℤ) * sc) + 10 * sc ≤ (sc : ℤ) * K') :
      Set.InjOn (latticeProj N) (Fintype.piFinset (fun _ : Fin 3 ↦
        Finset.Icc (-((L : ℤ) * sc + 2 * sc)) ((L : ℤ) * sc + 3 * sc - 1)) :
          Set (Fin 3 → ℤ)) := by
    have hN' : (N : ℤ) = (sc : ℤ) * K' := by rw [hN]; push_cast; ring
    exact EuclideanSpace.injOn_intCast_of_abs_sub_lt (N := N) fun y hy z hz μ ↦ by
      have := hspread y (Finset.mem_coe.1 hy) z (Finset.mem_coe.1 hz) μ
      rw [hN']
      linarith
  refine ⟨_, hinj N₁ K₁ hN₁ hK₁, hinj N₂ K₂ hN₂ hK₂, hcube, hover, fun z z' hz hz' μ ↦ ?_,
    fun z z' hz hz' μ ↦ ?_⟩
  · have := hspread z (hover z hz) z' (hover z' hz') μ
    linarith
  · have := hspread z (hover z hz) z' (hover z' hz') μ
    linarith

end Extraction

/-! ### The relation at the pair levels of the flow -/

/-- **Agreement of the activities of the flow on two sides on flat polymers** (QED3.tex 31a47c5,
proof of thm:rgfl-common-pair l.13779–13781: "Both trajectories start with that scalar pair and
zero activities. Inductively suppose … their activity … families on flat polymers" agree; the
relation of l.13095–13097 at the margin `14 d`, `d = 2L + 1`, l.13066–13068): at level `0` the pair
space is the one-point space (`𝓔_0 = 0`, l.13524) and the relation is `True`; at a level `j + 1`
it is `AgreeOnFlat` for the cubes of side `L^{j+1} L^m` of the two level tori. -/
def chamberFlowPairAgree (L : ℕ) [NeZero L] (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] :
    ∀ j, chamberFlowPairSpace L m T₁ K vK ε α κ j →
      chamberFlowPairSpace L m T₂ K vK ε α κ j → Prop
  | 0, _, _ => True
  | j + 1, E₁, E₂ =>
    Extraction.AgreeOnFlat (L ^ (j + 1) * L ^ m) (14 * (2 * L + 1)) E₁.1.1 E₂.1.1

/-- **The relation holds at level `0`** (QED3.tex 31a47c5 l.13779: "Both trajectories start with
… zero activities"). -/
theorem chamberFlowPairAgree_zero_level (L : ℕ) [NeZero L] (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    (E₁ : chamberFlowPairSpace L m T₁ K vK ε α κ 0)
    (E₂ : chamberFlowPairSpace L m T₂ K vK ε α κ 0) :
    chamberFlowPairAgree L m T₁ T₂ K vK ε α κ 0 E₁ E₂ :=
  trivial

open Extraction in
/-- **Agreement on flat polymers gives the coefficient agreement of the extractions** (QED3.tex
31a47c5 l.13103–13105, "Every small polymer is flat", with l.13217–13218): at a level `j + 1` of
the pair levels on the sides `T₁`, `T₂` with `L + 1 + 14 (2L + 1) < L K'_{j+1}` on both, two
activities that agree on flat polymers have equal local mass and vacuum coefficients at the
reductions of every small covering polymer through the base cube (the premise of
`chamberFlowPairMassExtraction_eq_of_massCoeff_eq` and
`chamberFlowPairVacuumExtraction_eq_of_vacuumCoeff_eq`). Both are read at the zero connection
pair, which lies in both domains, through the box of `exists_coverSiteBox`. -/
theorem chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq (L : ℕ) [NeZero L]
    (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))] (j : ℕ)
    (E₁ : chamberFlowPairSpace L m T₁ K vK ε α κ (j + 1))
    (E₂ : chamberFlowPairSpace L m T₂ K vK ε α κ (j + 1))
    (h₁ : L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m T₁ K (j + 1))
    (h₂ : L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m T₂ K (j + 1))
    (hagree : chamberFlowPairAgree L m T₁ T₂ K vK ε α κ (j + 1) E₁ E₂) :
    (∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
          ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
          treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
        massCoeff (fun x : ChamberSite (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T₂ K (j + 1)))) ↦
            cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (j + 1)) x.1)
          (ordinaryGen (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))))
            (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1)))) 0)
          (ordinaryGen (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))))
            (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1)))) 1)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (j + 1)))
          (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (ExteriorAlgebra.lexMap
            (Sum.inr : ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))))
                (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))))
                (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1)))))))
            (extendFamily _
              E₂.1.1 X 0))
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₂ K (j + 1)))) =
        massCoeff (fun x : ChamberSite (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T₁ K (j + 1)))) ↦
            cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (j + 1)) x.1)
          (ordinaryGen (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
            (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1)))) 0)
          (ordinaryGen (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
            (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1)))) 1)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (j + 1)))
          (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (ExteriorAlgebra.lexMap
            (Sum.inr : ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
                (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
                (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1)))))))
            (extendFamily _
              E₁.1.1 X 0))
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₁ K (j + 1))))) ∧
    (∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
          ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
          treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
        vacuumCoeff (fun x : ChamberSite (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T₂ K (j + 1)))) ↦
            cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (j + 1)) x.1)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (fun X ↦ extendFamily _
            E₂.1.1 X 0)
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₂ K (j + 1)))) =
        vacuumCoeff (fun x : ChamberSite (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T₁ K (j + 1)))) ↦
            cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (j + 1)) x.1)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (fun X ↦ extendFamily _
            E₁.1.1 X 0)
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₁ K (j + 1))))) := by
  have hrel : AgreeOnFlat (L ^ (j + 1) * L ^ m) (14 * (2 * L + 1)) E₁.1.1 E₂.1.1 := hagree
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have h0₁ := zero_mem_connectionDomain (ι := Fin 3) (L ^ (j + 1))
    (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))) (M := L ^ m)
    (R := (L : ℝ) * ((L ^ m : ℕ) : ℝ)) (θ := α) (connectionThreshold_pos (ε := ε) he 1)
    (connectionThreshold_pos (ε := ε) he 2) (connectionThreshold_pos (ε := ε) he 3)
    (Real.rpow_pos_of_pos he (-1 + 2 * ε)) (Real.rpow_pos_of_pos he (-1 + 3 * ε))
  have h0₂ := zero_mem_connectionDomain (ι := Fin 3) (L ^ (j + 1))
    (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))) (M := L ^ m)
    (R := (L : ℝ) * ((L ^ m : ℕ) : ℝ)) (θ := α) (connectionThreshold_pos (ε := ε) he 1)
    (connectionThreshold_pos (ε := ε) he 2) (connectionThreshold_pos (ε := ε) he 3)
    (Real.rpow_pos_of_pos he (-1 + 2 * ε)) (Real.rpow_pos_of_pos he (-1 + 3 * ε))
  have h4₁ : 4 * L + 10 ≤ L * chamberFlowSide L m T₁ K (j + 1) :=
    le_of_lt (lt_of_le_of_lt (by omega) h₁)
  have h4₂ : 4 * L + 10 ≤ L * chamberFlowSide L m T₂ K (j + 1) :=
    le_of_lt (lt_of_le_of_lt (by omega) h₂)
  have hflat : ∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
      ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
      treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
      ∀ x ∈ Z.1, ∀ y ∈ Z.1, ∀ μ,
        |x μ - y μ| + ((14 * (2 * L + 1) : ℕ) : ℤ) <
            ((L * chamberFlowSide L m T₁ K (j + 1) : ℕ) : ℤ) ∧
          |x μ - y μ| + ((14 * (2 * L + 1) : ℕ) : ℤ) <
            ((L * chamberFlowSide L m T₂ K (j + 1) : ℕ) : ℤ) := by
    intro Z x hx y hy μ
    have htl₁ : treeLength Set.univ (unitCube '' (Z.1 : Set (Fin 3 → ℤ))) + 1 +
        ((14 * (2 * L + 1) : ℕ) : ENNReal) <
          ((L * chamberFlowSide L m T₁ K (j + 1) : ℕ) : ENNReal) :=
      (add_le_add_three Z.2.2.2 le_rfl le_rfl).trans_lt (by exact_mod_cast h₁)
    have htl₂ : treeLength Set.univ (unitCube '' (Z.1 : Set (Fin 3 → ℤ))) + 1 +
        ((14 * (2 * L + 1) : ℕ) : ENNReal) <
          ((L * chamberFlowSide L m T₂ K (j + 1) : ℕ) : ENNReal) :=
      (add_le_add_three Z.2.2.2 le_rfl le_rfl).trans_lt (by exact_mod_cast h₂)
    exact ⟨abs_sub_add_lt_of_treeLength_add_lt hx hy μ htl₁,
      abs_sub_add_lt_of_treeLength_add_lt hx hy μ htl₂⟩
  refine ⟨fun Z ↦ ?_, fun Z ↦ ?_⟩
  · obtain ⟨B, hB₁, hB₂, hBX1, hBX, hs₁, hs₂⟩ := exists_coverSiteBox
      (sc := L ^ (j + 1) * L ^ m) (K₁ := L * chamberFlowSide L m T₁ K (j + 1))
      (K₂ := L * chamberFlowSide L m T₂ K (j + 1))
      (N₁ := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
      (N₂ := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1)))) (by ring) (by ring)
      h4₁ h4₂ Z.2.1 Z.2.2.2
    obtain ⟨x, hx₁, hx₂⟩ := hrel Z.1 Z.2.2.1 (hflat Z) B hB₁ hB₂ hBX1 ⟨0, h0₁⟩ ⟨0, h0₂⟩
      (fun _ _ ↦ ⟨rfl, rfl⟩)
    let _ : LinearOrder (CoverLeg B (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    exact (massCoeff_eq_of_eq_map_coverGenMap
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1)))) (by ring) hB₂ hBX
        hs₂ _ (x := x) (by simp only [extendFamily_apply_of_mem _ h0₂, hx₂])).trans
      (massCoeff_eq_of_eq_map_coverGenMap
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1)))) (by ring) hB₁ hBX
        hs₁ _ (x := x) (by simp only [extendFamily_apply_of_mem _ h0₁, hx₁])).symm
  · obtain ⟨B, hB₁, hB₂, hBX1, hBX, -, -⟩ := exists_coverSiteBox
      (sc := L ^ (j + 1) * L ^ m) (K₁ := L * chamberFlowSide L m T₁ K (j + 1))
      (K₂ := L * chamberFlowSide L m T₂ K (j + 1))
      (N₁ := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
      (N₂ := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1)))) (by ring) (by ring)
      h4₁ h4₂ Z.2.1 Z.2.2.2
    obtain ⟨x, hx₁, hx₂⟩ := hrel Z.1 Z.2.2.1 (hflat Z) B hB₁ hB₂ hBX1 ⟨0, h0₁⟩ ⟨0, h0₂⟩
      (fun _ _ ↦ ⟨rfl, rfl⟩)
    let _ : LinearOrder (CoverLeg B (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    exact (vacuumCoeff_eq_of_eq_map_coverGenMap
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1)))) (by ring) hB₂ hBX _
        (x := x) (by simp only [extendFamily_apply_of_mem _ h0₂, hx₂])).trans
      (vacuumCoeff_eq_of_eq_map_coverGenMap
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1)))) (by ring) hB₁ hBX _
        (x := x) (by simp only [extendFamily_apply_of_mem _ h0₁, hx₁])).symm

/-- NATIVE FLOWS, said first (RV215, ruling 218): the premise `hagree` is an agreement between the
NATIVE flows of the two tori; by the review RV215 it is expected to have no instance once it is
asked at a level above one (`k ≥ 2`; it is vacuous at `k ≤ 1`), not proved empty. The print's
premise is the agreement of the top flow with the flow run at the PROJECTED photon family
(QED3.tex 31a47c5 l.13497–13500): as it stands this statement is not a step of the print's proof.
REDUCTION, NOT the source statement. PREMISES, named first: `hagree`, at every level
`1 ≤ i < k` the produced activities of the two trajectories agree on flat polymers
(`chamberFlowPairAgree`; along the trajectories this is the outgoing clause of
thm:rgcov-step-comparison, QED3.tex 31a47c5 l.13187–13189, not proved on the carrier); `h₁`, `h₂`,
the closed side conditions `L + 1 + 14 (2L + 1) < L K'_{i+1}` at those levels (the print's
`ℓ_{j+1} > (31L + 16) M`, l.13508–13511, implies them).
**The scalar sequences of the flow on two sides agree** (QED3.tex 31a47c5, proof of
thm:rgfl-common-pair l.13779–13789): for odd `L`, two sides `T₁`, `T₂`, one initial pair
`(m_in, ε^v_in)` and a level `k`, the produced masses `m_j` and vacua `ε^v_j` of the two
trajectories are equal at every level `j ≤ k`
(`chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_coeff_eq` with
`chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq`). -/
theorem chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_agree (ρ : ℝ) (L : ℕ)
    [NeZero L] (hL : Odd L) (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (min εin : ℝ) (k : ℕ)
    (hagree : ∀ i, i + 1 < k → chamberFlowPairAgree L m T₁ T₂ K vK ε α κ (i + 1)
      (chamberFlowPairProduced ρ L m T₁ K vK ε α κ bE mbar p0 min (i + 1)).2
      (chamberFlowPairProduced ρ L m T₂ K vK ε α κ bE mbar p0 min (i + 1)).2)
    (h₁ : ∀ i, i + 1 < k → L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m T₁ K (i + 1))
    (h₂ : ∀ i, i + 1 < k → L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m T₂ K (i + 1)) :
    ∀ j ≤ k, (chamberFlowPairProduced ρ L m T₁ K vK ε α κ bE mbar p0 min j).1 =
        (chamberFlowPairProduced ρ L m T₂ K vK ε α κ bE mbar p0 min j).1 ∧
      chamberFlowPairVacuum ρ L m T₁ K vK ε α κ bE mbar p0 min εin j =
        chamberFlowPairVacuum ρ L m T₂ K vK ε α κ bE mbar p0 min εin j :=
  chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_coeff_eq ρ L hL m T₁ T₂ K vK ε
    α κ bE mbar p0 min εin k
    (fun i hi ↦ chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq L m T₁ T₂ K vK ε α κ i _ _
      (h₁ i hi) (h₂ i hi) (hagree i hi))
    (fun i hi ↦ lt_of_le_of_lt (by omega) (h₁ i hi))
    (fun i hi ↦ lt_of_le_of_lt (by omega) (h₂ i hi))

end AbelianGauge
