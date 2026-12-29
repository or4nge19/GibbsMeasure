/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatAgreement
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict

/-!
# Agreement on flat polymers: a pair that agrees, a pair outside, and locality on one torus

QED3.tex 31a47c5, "A common local algebra" (l.13058–13112): "for a local family, agreement means
equality under this identification whenever the two admissible connection pairs agree on
`N(X̃)`" (l.13090–13093), with prop:rgcov-common-lifts (l.13070–13088). The carrier's form of
this agreement is `Extraction.AgreeOnFlat`; the statements below show that it holds for a family
that is not zero, that it is strictly stronger than the equality of the local coefficients, and
what it says for one family on one torus.

* `Extraction.agreeOnFlat_smul_diagBilin` (a non-zero pair that agrees): on two tori of sides
  `s_c K_i`, the families `(c + ∑_{v over Y} ζ₁(⟨v, d⟩)) ∫_Y ψ̄ᵀ A ψ` agree on flat polymers. The
  second factor is the mass term that the extraction subtracts (`diagBilin`); the first reads the
  first connection on the links `⟨v, d⟩` at the sites over `Y`. The covering element at `X̃`, `B`
  is the same formula on the covering sites over `X̃`.
* `Extraction.pairCoeff_smul_diagBilin`: the `ψ̄ψ` coefficient of that family at a site over `Y`
  is `(c + ∑_{v over Y} ζ₁(⟨v, d⟩)) ν A_{ββ'}`; the family is not zero.
* `Extraction.not_agreeOnFlat_zero_sum_smul_one` (a pair outside the relation with the same local
  coefficients): the zero family and `(∑_{v over Y} ζ₁(⟨v, d⟩)) · 1` have equal local vacuum and
  mass coefficients at the reductions of every covering polymer (both families vanish at the zero
  connection pair, where the coefficients are read, l.13216–13219), and they do not agree on flat
  polymers.
* `Extraction.agreeOnFlat_self_iff` (the relation on one torus is locality): a family agrees with
  itself iff, at every flat covering polymer `X̃` and every admissible `B`, its values at `pr X̃`
  are images of covering elements over `B` and depend only on the connection pair on the
  reductions of the links meeting `B`.
* `Extraction.smul_diagBilin_local`: the family of the first item is local in this sense.

## References

* QED3.tex (31a47c5): "A common local algebra" (l.13058–13112), prop:rgcov-common-lifts
  (l.13070–13088), thm:rgcov-step-comparison (l.13179–13317).
* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), Proposition 5.1,
  eq:rgcov-local-agreement.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace SimpleGraph

namespace AbelianGauge

open Extraction Polymer OddCover

namespace Extraction

/-! ### A non-zero pair that agrees -/

/-- **A mass term with a connection-dependent factor agrees on flat polymers** (QED3.tex 31a47c5
l.13090–13093 with prop:rgcov-common-lifts l.13070–13088): on the tori `(ℤ/s_c K_i)³` with the
ordinary legs `ψ(x, β) = (x, β, 0)`, `ψ̄(x, β) = (x, β, 1)`, the families
`E_i(Y; ζ) = (c + ∑_{v over Y} ζ₁(⟨v, d⟩)) ∫_Y ψ̄ᵀ A ψ` agree on flat polymers at every margin
`r`. The covering element at `X̃` and `B` is the same formula on the covering sites over `X̃`,
its scalar read on the first torus; the links `⟨v, d⟩` at the sites over `X̃` meet `B`, so the
two scalars are equal. -/
theorem agreeOnFlat_smul_diagBilin (sc r : ℕ) {N₁ N₂ K₁ K₂ : ℕ} [NeZero sc] [NeZero K₁]
    [NeZero K₂] [NeZero N₁] [NeZero N₂] (hN₁ : N₁ = sc * K₁) (hN₂ : N₂ = sc * K₂) {s : Type*}
    [Fintype s] [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)]
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))} (c : ℂ) (d : Fin 3) (ν : ℝ)
    (A : Matrix s s ℂ) :
    AgreeOnFlat sc r
      (fun (Y : Finset (Fin 3 → ZMod K₁)) (ζ : dom₁) ↦
        (c + ∑ v ∈ sitesOver (fun v : ChamberSite N₁ ↦ cubeIndex sc K₁ v.1) Y, ζ.1.1 ⟨v.1, d⟩) •
          diagBilin (fun v : ChamberSite N₁ ↦ cubeIndex sc K₁ v.1)
            (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₁ sc s ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) ν A Y)
      (fun (Y : Finset (Fin 3 → ZMod K₂)) (ζ : dom₂) ↦
        (c + ∑ v ∈ sitesOver (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1) Y, ζ.1.1 ⟨v.1, d⟩) •
          diagBilin (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1)
            (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₂ sc s ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) ν A Y) := by
  subst hN₁ hN₂
  intro X _ _ B hB₁ hB₂ hBX1 ζ₁ ζ₂ hζ
  have hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B := fun z hz ↦
    hBX1 z _ hz fun μ ↦ by rw [sub_self, abs_zero]; exact zero_le_one
  let _ : LinearOrder (CoverLeg B sc s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum (K : ℕ) [NeZero K] (hB : Set.InjOn (latticeProj (sc * K)) (B : Set (Fin 3 → ℤ)))
      (f : LatticeLink (Fin 3 → ZMod (sc * K)) (Fin 3) → ℂ) :
      ∑ v ∈ sitesOver (fun v : ChamberSite (sc * K) ↦ cubeIndex sc K v.1)
          (X.image (latticeProj K)), f ⟨v.1, d⟩ =
        ∑ v ∈ sitesOver (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ)) X,
          f (linkLatticeProj (sc * K) ⟨(v.1 : Fin 3 → ℤ), d⟩) := by
    have he := bijOn_coverSiteProj_sitesOver hB hBX
    exact (sum_nbij (coverSiteProj (sc * K)) (fun x hx ↦ he.mapsTo hx) he.injOn he.surjOn
      fun _ _ ↦ rfl).symm
  have hD (K : ℕ) [NeZero K] (hB : Set.InjOn (latticeProj (sc * K)) (B : Set (Fin 3 → ℤ)))
      [LinearOrder (ActivityLeg (sc * K) sc s)] :
      ExteriorAlgebra.map (coverGenMap hB)
          (diagBilin (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
            (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) ν A X) =
        diagBilin (fun v : ChamberSite (sc * K) ↦ cubeIndex sc K v.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (sc * K) sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν A (X.image (latticeProj K)) :=
    map_diagBilin_of_single (ψ := fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
      (ψb := fun a ↦ toLex (Sum.inl a, 1)) (coverGenMap_single hB)
      (bijOn_coverSiteProj_sitesOver hB hBX) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun v _ _ _ ↦ by exact latticeFermionSign_mul_self (sc * K) (v.1 : Fin 3 → ℤ)) ν A
  refine ⟨(c + ∑ v ∈ sitesOver (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ)) X,
      ζ₁.1.1 (linkLatticeProj (sc * K₁) ⟨(v.1 : Fin 3 → ℤ), d⟩)) •
    diagBilin (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
      (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) ν A X, ?_, ?_⟩
  · beta_reduce
    rw [map_smul, hD K₁ hB₁, hsum K₁ hB₁ ζ₁.1.1]
  · beta_reduce
    rw [map_smul, hD K₂ hB₂, hsum K₂ hB₂ ζ₂.1.1]
    congr 1
    congr 1
    exact sum_congr rfl fun v _ ↦ (hζ ⟨(v.1 : Fin 3 → ℤ), d⟩ (Or.inl v.1.2)).1.symm

/-- **The family of `agreeOnFlat_smul_diagBilin` is not zero**: its `ψ̄ψ` coefficient at a site
`y` over `Y` is `(c + ∑_{v over Y} ζ₁(⟨v, d⟩)) ν A_{ββ'}` (`pairCoeff_diagBilin`). -/
theorem pairCoeff_smul_diagBilin {N K : ℕ} [NeZero N] (sc : ℕ) {s : Type*} [Fintype s]
    [LinearOrder (ActivityLeg N sc s)]
    {dom : Set ((LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))} (c : ℂ) (d : Fin 3) (ν : ℝ)
    (A : Matrix s s ℂ) (Y : Finset (Fin 3 → ZMod K)) (ζ : dom) {y : ChamberSite N}
    (hy : y ∈ sitesOver (fun v : ChamberSite N ↦ cubeIndex sc K v.1) Y) (β β' : s) :
    pairCoeff (toLex (Sum.inl (y, β), 1) : ActivityLeg N sc s ×ₗ Fin 2)
        (toLex (Sum.inl (y, β'), 0))
        ((c + ∑ v ∈ sitesOver (fun v : ChamberSite N ↦ cubeIndex sc K v.1) Y, ζ.1.1 ⟨v.1, d⟩) •
          diagBilin (fun v : ChamberSite N ↦ cubeIndex sc K v.1)
            (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) ν A Y) =
      (c + ∑ v ∈ sitesOver (fun v : ChamberSite N ↦ cubeIndex sc K v.1) Y, ζ.1.1 ⟨v.1, d⟩) *
        ((ν : ℂ) * A β β') := by
  rw [map_smul, smul_eq_mul]
  congr 1
  refine (pairCoeff_diagBilin (cube := fun v : ChamberSite N ↦ cubeIndex sc K v.1)
    (ψ := fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
    (ψb := fun a ↦ toLex (Sum.inl a, 1)) (fun a b h ↦ ?_) (fun a b h ↦ ?_) (fun a b h ↦ ?_)
    ν A Y y y β β').trans (by simp [hy])
  · simpa using h
  · simpa using h
  · have := congrArg (fun g ↦ (ofLex g).2) h
    simp at this

/-! ### A pair with the same local coefficients outside the relation -/

/-- **Equal local coefficients do not give agreement on flat polymers** (QED3.tex 31a47c5
l.13090–13093 against l.13216–13219): on the tori `(ℤ/s_c K_i)³` with `K_i ≥ 10` and `r < K_i`,
with all connection pairs as domains, let `E₁ = 0` and `E₂(Y; ζ) = (∑_{v over Y} ζ₁(⟨v, d⟩)) · 1`.
Both vanish at the zero connection pair, so their local vacuum and mass coefficients at the
reductions of every covering polymer are equal. They do not agree on flat polymers: at the cube
`X̃ = {0}` and the constant connection `1`, the scalar part of `E₂` is the number of sites of a
cube, while an image `ι_{X̃} x` has the scalar part of `x`, which is `0` on the first torus. -/
theorem not_agreeOnFlat_zero_sum_smul_one (sc r : ℕ) {N₁ N₂ K₁ K₂ : ℕ} [NeZero sc] [NeZero K₁]
    [NeZero K₂] [NeZero N₁] [NeZero N₂] (hN₁ : N₁ = sc * K₁) (hN₂ : N₂ = sc * K₂)
    (h₁ : 10 ≤ K₁) (h₂ : 10 ≤ K₂) (hr₁ : r < K₁) (hr₂ : r < K₂) {s : Type*} [Finite s]
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)] (d : Fin 3) :
    (∀ (ν : ℝ) (σ₁ : Finset (Fin 3 → ZMod K₁) → ChamberSite N₁ → ℂ)
        (σ₂ : Finset (Fin 3 → ZMod K₂) → ChamberSite N₂ → ℂ) (X : Finset (Fin 3 → ℤ)),
      vacuumCoeff (fun v : ChamberSite N₁ ↦ cubeIndex sc K₁ v.1) ν
          (fun _ ↦ (0 : ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)))
          (X.image (latticeProj K₁)) =
        vacuumCoeff (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1) ν
          (fun Y ↦ (∑ v ∈ sitesOver (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1) Y,
            (0 : (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ)).1 ⟨v.1, d⟩) •
            (1 : ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)))
          (X.image (latticeProj K₂)) ∧
      massCoeff (fun v : ChamberSite N₁ ↦ cubeIndex sc K₁ v.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₁ sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν σ₁ (fun _ ↦ 0) (X.image (latticeProj K₁)) =
        massCoeff (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₂ sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν σ₂
          (fun Y ↦ (∑ v ∈ sitesOver (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1) Y,
            (0 : (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ)).1 ⟨v.1, d⟩) • 1)
          (X.image (latticeProj K₂))) ∧
    ¬ AgreeOnFlat sc r (s := s)
      (dom₁ := (Set.univ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))))
      (dom₂ := (Set.univ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))))
      (fun (_ : Finset (Fin 3 → ZMod K₁)) _ ↦
        (0 : ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)))
      (fun (Y : Finset (Fin 3 → ZMod K₂)) ζ ↦
        (∑ v ∈ sitesOver (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1) Y, ζ.1.1 ⟨v.1, d⟩) •
          (1 : ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ))) := by
  refine ⟨fun ν σ₁ σ₂ X ↦ ⟨?_, ?_⟩, fun hrel ↦ ?_⟩
  · simp [vacuumCoeff]
  · ext β β'
    simp [massCoeff]
  have hZL : treeLength Set.univ (unitCube '' (({0} : Finset (Fin 3 → ℤ)) :
      Set (Fin 3 → ℤ))) ≤ ((0 : ℕ) : ENNReal) := by
    have h0 : treeLength Set.univ (unitCube '' (({0} : Finset (Fin 3 → ℤ)) :
        Set (Fin 3 → ℤ))) = 0 := by
      refine treeLength_eq_zero_of_mem
        (Set.mem_univ (WithLp.toLp 2 fun i ↦ ((0 : Fin 3 → ℤ) i : ℝ))) ?_
      rintro Q ⟨n, hn, rfl⟩
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hn
      subst hn
      exact toLp_mem_unitCube 0
    rw [h0]
    exact zero_le
  obtain ⟨B, hB₁, hB₂, hBX1, -, -, -⟩ := exists_coverSiteBox (L := 0) hN₁ hN₂ (by omega)
    (by omega) (Finset.mem_singleton_self (0 : Fin 3 → ℤ)) hZL
  have hconn : ((cubeWallGraph (Fin 3) ℤ).induce
      (({0} : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ))).Connected := by
    rw [Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]
    exact SimpleGraph.connected_top
  have hspan : ∀ x ∈ ({0} : Finset (Fin 3 → ℤ)), ∀ y ∈ ({0} : Finset (Fin 3 → ℤ)), ∀ i,
      |x i - y i| + (r : ℤ) < (K₁ : ℤ) ∧ |x i - y i| + (r : ℤ) < (K₂ : ℤ) := by
    intro x hx y hy i
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy, sub_self, abs_zero, zero_add]
    exact ⟨by exact_mod_cast hr₁, by exact_mod_cast hr₂⟩
  obtain ⟨x, hx₁, hx₂⟩ := hrel {0} hconn hspan B hB₁ hB₂ hBX1
    ⟨(fun _ ↦ 1, fun _ ↦ 1), Set.mem_univ _⟩ ⟨(fun _ ↦ 1, fun _ ↦ 1), Set.mem_univ _⟩
    fun _ _ ↦ ⟨rfl, rfl⟩
  have a₁ := congrArg ExteriorAlgebra.algebraMapInv hx₁
  have a₂ := congrArg ExteriorAlgebra.algebraMapInv hx₂
  simp only [map_zero, ExteriorAlgebra.algebraMapInv_map] at a₁
  simp only [map_smul, map_one, smul_eq_mul, mul_one, ExteriorAlgebra.algebraMapInv_map,
    Finset.sum_const, nsmul_eq_mul] at a₂
  have hmem : ((0 : Fin 3 → ZMod N₂), (1 : SignedPerm (Fin 3))) ∈
      sitesOver (fun v : ChamberSite N₂ ↦ cubeIndex sc K₂ v.1)
        (({0} : Finset (Fin 3 → ℤ)).image (latticeProj K₂)) := by
    simp only [sitesOver, Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_singleton,
      Finset.mem_singleton]
    ext i
    simp [cubeIndex, latticeProj]
  exact (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨_, hmem⟩).ne') (a₂.trans a₁.symm)

/-! ### The relation on one torus is locality -/

/-- **A family agrees with itself iff it is local** (QED3.tex 31a47c5 l.13090–13093 on one torus,
`N₁ = N₂`): `AgreeOnFlat s_c r E E` holds iff, for every wall-connected covering polymer `X` with
`|x_μ - y_μ| + r < K` and every finite `B` containing the sites over the cubes at distance at most
one from `X` on which the reduction is injective, (i) every value `E(pr X; ζ)` is an image
`ι_{X̃} x` of a covering element over `B` (its legs lie over `B`), and (ii)
`E(pr X; ζ₁) = E(pr X; ζ₂)` whenever the two connection pairs agree on the reductions of the
links meeting `B`. -/
theorem agreeOnFlat_self_iff (sc r : ℕ) {N K : ℕ} [NeZero N] {s : Type*}
    {dom : Set ((LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))}
    (E : Finset (Fin 3 → ZMod K) → dom → ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) :
    AgreeOnFlat sc r E E ↔
      ∀ X : Finset (Fin 3 → ℤ),
        ((cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
        (∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + (r : ℤ) < (K : ℤ)) →
        ∀ (B : Finset (Fin 3 → ℤ)) (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))),
          (∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) →
          (∀ ζ : dom, ∃ x : ExteriorAlgebra ℂ (CoverLeg B sc s ×ₗ Fin 2 → ℂ),
            E (X.image (latticeProj K)) ζ = ExteriorAlgebra.map (coverGenMap hB) x) ∧
          ∀ ζ₁ ζ₂ : dom, (∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
              l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
                ζ₁.1.1 (linkLatticeProj N l) = ζ₂.1.1 (linkLatticeProj N l) ∧
                  ζ₁.1.2 (linkLatticeProj N l) = ζ₂.1.2 (linkLatticeProj N l)) →
            E (X.image (latticeProj K)) ζ₁ = E (X.image (latticeProj K)) ζ₂ := by
  refine ⟨fun h X hX hspan B hB hBX ↦ ⟨fun ζ ↦ ?_, fun ζ₁ ζ₂ hζ ↦ ?_⟩,
    fun h X hX hspan B hB₁ hB₂ hBX ζ₁ ζ₂ hζ ↦ ?_⟩
  · obtain ⟨x, hx, -⟩ := h X hX (fun x hx y hy μ ↦ ⟨hspan x hx y hy μ, hspan x hx y hy μ⟩) B
      hB hB hBX ζ ζ fun _ _ ↦ ⟨rfl, rfl⟩
    exact ⟨x, hx⟩
  · obtain ⟨x, hx₁, hx₂⟩ := h X hX (fun x hx y hy μ ↦ ⟨hspan x hx y hy μ, hspan x hx y hy μ⟩)
      B hB hB hBX ζ₁ ζ₂ hζ
    exact hx₁.trans hx₂.symm
  · obtain ⟨hrange, hloc⟩ := h X hX (fun x hx y hy μ ↦ (hspan x hx y hy μ).1) B hB₁ hBX
    obtain ⟨x, hx⟩ := hrange ζ₁
    exact ⟨x, hx, (hloc ζ₁ ζ₂ hζ).symm.trans hx⟩

/-- **The mass term with a connection-dependent factor is local** (`agreeOnFlat_self_iff` with
`agreeOnFlat_smul_diagBilin` on one torus `(ℤ/s_c K)³`): at a flat covering polymer `X` and an
admissible `B`, the value of `(c + ∑_{v over Y} ζ₁(⟨v, d⟩)) ∫_Y ψ̄ᵀ A ψ` at `pr X` is an image of a
covering element over `B`, and it depends only on the connection pair on the reductions of the
links meeting `B`. -/
theorem smul_diagBilin_local (sc r : ℕ) {N K : ℕ} [NeZero sc] [NeZero K] [NeZero N]
    (hN : N = sc * K) {s : Type*} [Fintype s] [LinearOrder (ActivityLeg N sc s)]
    {dom : Set ((LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))} (c : ℂ) (d : Fin 3) (ν : ℝ)
    (A : Matrix s s ℂ) (X : Finset (Fin 3 → ℤ))
    (hX : ((cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected)
    (hspan : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + (r : ℤ) < (K : ℤ))
    (B : Finset (Fin 3 → ℤ)) (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (hBX : ∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) :
    (∀ ζ : dom, ∃ x : ExteriorAlgebra ℂ (CoverLeg B sc s ×ₗ Fin 2 → ℂ),
      (c + ∑ v ∈ sitesOver (fun v : ChamberSite N ↦ cubeIndex sc K v.1)
          (X.image (latticeProj K)), ζ.1.1 ⟨v.1, d⟩) •
        diagBilin (fun v : ChamberSite N ↦ cubeIndex sc K v.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν A (X.image (latticeProj K)) =
        ExteriorAlgebra.map (coverGenMap hB) x) ∧
    ∀ ζ₁ ζ₂ : dom, (∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
        l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
          ζ₁.1.1 (linkLatticeProj N l) = ζ₂.1.1 (linkLatticeProj N l) ∧
            ζ₁.1.2 (linkLatticeProj N l) = ζ₂.1.2 (linkLatticeProj N l)) →
      (c + ∑ v ∈ sitesOver (fun v : ChamberSite N ↦ cubeIndex sc K v.1)
          (X.image (latticeProj K)), ζ₁.1.1 ⟨v.1, d⟩) •
        diagBilin (fun v : ChamberSite N ↦ cubeIndex sc K v.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν A (X.image (latticeProj K)) =
      (c + ∑ v ∈ sitesOver (fun v : ChamberSite N ↦ cubeIndex sc K v.1)
          (X.image (latticeProj K)), ζ₂.1.1 ⟨v.1, d⟩) •
        diagBilin (fun v : ChamberSite N ↦ cubeIndex sc K v.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν A (X.image (latticeProj K)) :=
  (agreeOnFlat_self_iff (dom := dom) sc r _).1
    (agreeOnFlat_smul_diagBilin (dom₁ := dom) (dom₂ := dom) sc r hN hN c d ν A) X hX hspan B hB
    hBX

end Extraction

end AbelianGauge
