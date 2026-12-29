/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedPerturbationVolume
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusLift

/-!
# The covering pair of two tori over a covering polymer

[CV1, Proposition 5.2, eq:rgcov-local-polymer-kernel] compares the polymer propagators of two tori
on a polymer that both read through a common lift. This file builds that pair for a covering polymer
`X ⊆ ℤ^(n+1)` of cubes of side `sc` on two tori with `K₁`, `K₂` cubes per side. Each torus has
`N_i = sc K_i` sites per side. The spread of `X` is at most `K_i - 2`
(`∀ c c' ∈ X, |c_ν - c'_ν| + 2 ≤ K_i`). The pair consists of the corner bijection, the cube map, and
the covering spinors with their two projections. It discharges every geometric hypothesis of
`submatrix_perturbedPolymerKernel_eq_of_chart` (`Model/ChamberDirac/BlockedPerturbationVolume`).

* `polymerLift`: the lift of a cube of `pr_i X` to `X`. Two cubes of `X` with one reduction agree
  (`eq_of_torusCast_eq`), so `polymerLift_torusCast` holds.
* `mem_cubeNeighbours_torusCast_iff`: the neighbours of a reduced cube are the reductions of the
  unit steps. `cubeNeighbours_torusCast_subset_iff`: they lie in `pr X` iff the unit steps stay in
  `X`.
* `coverCornerEquiv` (`Φ`): corners `k` with `cubeNeighbours k ⊆ pr₁ X` correspond to those with
  `cubeNeighbours k ⊆ pr₂ X` through their lifts. `coverCubeMap` (`ψ`) is injective on `pr₁ X`
  (`injOn_coverCubeMap`) and maps it onto `pr₂ X` (`image_coverCubeMap`). It carries the
  neighbours of `k` onto those of `Φ k` (`cubeNeighbours_coverCornerEquiv`).
* `CoverSpinor X sc s`: a cube of `X`, a site of the cube, a chamber label and a spin.
  `coverSpinor sc K` projects it to the torus of side `sc K`. The projections are injective
  (`coverSpinor_injective`).
* `mem_range_coverSpinor_of_cosCubePartition_ne_zero`: the cutoff `h_k` of a corner of `pr X`
  lives over the covering spinors.
* `coverSpinor_eq_chartIndex_iff_coverCornerEquiv`: with blocks of side `a ∣ sc`, a covering
  spinor lies over a window spinor of the chart of `k` iff it lies over the same window spinor of
  the chart of `Φ k` (`chartSite_eq_torusCast_of_cast`, `chartOffset_eq_of_dvd`).
* `submatrix_blockedPropagatorC_eq_of_cover`: the instance of
  `submatrix_blockedPropagatorC_eq_of_chart` at this pair. The restrictions of `S_y(pr₁ X)` and
  `S_y(pr₂ X)` along the two projections agree when the data agree along the charts of matched
  corners.

The data hypotheses keep the form of `submatrix_blockedPropagatorC_eq_of_chart`: CV1's agreement
of the connections, i.e. of the complex link fields and of the fine means along the charts. With
the antiperiodic sign gauges (`blockedPropagatorC_gauge_apply_eq_of_chart`), this gives the input
`hK` of `AffineSignedPerm.localDeterminant_eq_of_submatrix` (`Renormalization/CoverDeterminant`).
The local operators `F_y(A)` of `S_y(Z, A)` are folds of the connection itself
(`chartBlockedChamberDiracC`), so FBM1's `S_□(A)` reads `A` alone: no reference data enter.

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), Proposition 5.2,
  eq:rgcov-local-polymer-kernel.
* FBM1: *Chamber fermion locality and local integration*, §3.3 (local inverses) and §4.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell
open scoped Kronecker

namespace AffineSignedPerm

section CoverPair

variable {n : ℕ}

/-- The chart site of a cube over a covering cube: `s kc + ⌊s/2⌋ + d(y)` reduced mod `N = s K`. -/
theorem chartSite_eq_torusCast_of_cast {K s a J : ℕ} [NeZero K] (kc : Fin (n + 1) → ℤ)
    (y : Fin (n + 1) → ZMod (chartSide a J)) :
    chartSite (ZMod.torusCast (s * K)) a J s (ZMod.torusCast K kc) y =
      ZMod.torusCast (s * K) fun ν ↦ (s : ℤ) * kc ν + ((s / 2 : ℕ) : ℤ) +
        chartOffset a J s (ZMod.torusCast K kc) y ν := by
  funext ν
  simp only [chartSite, ZMod.torusCast_apply]
  have h : (((s : ℤ) * ((kc ν : ZMod K).val : ℤ) : ℤ) : ZMod (s * K)) =
      (((s : ℤ) * kc ν : ℤ) : ZMod (s * K)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.val_intCast]
    refine ⟨kc ν / K, ?_⟩
    push_cast
    linear_combination (s : ℤ) * (Int.emod_add_mul_ediv (kc ν) K).symm
  push_cast at h ⊢
  rw [h]

/-- The chart offset does not depend on the cube when the block side divides the cube side. -/
theorem chartOffset_eq_of_dvd {K K' s a J : ℕ} (ha : a ∣ s) (k : Fin (n + 1) → ZMod K)
    (k' : Fin (n + 1) → ZMod K') (y : Fin (n + 1) → ZMod (chartSide a J)) :
    chartOffset a J s k y = chartOffset a J s k' y := by
  have h : ∀ t : ℕ, (s * t + s / 2) % a = s / 2 % a := fun t ↦ by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd ha, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod]
  funext ν
  simp only [chartOffset, h]

section Lift

variable {K : ℕ} (X : Finset (Fin (n + 1) → ℤ))

open scoped Classical in
/-- **The lift of a cube of the torus to a covering polymer** `X`: a covering cube of `X` over
it (`0` when there is none). -/
noncomputable def polymerLift (k : Fin (n + 1) → ZMod K) : Fin (n + 1) → ℤ :=
  if h : ∃ c ∈ X, ZMod.torusCast K c = k then h.choose else 0

theorem polymerLift_mem {k : Fin (n + 1) → ZMod K} (hk : k ∈ X.image (ZMod.torusCast K)) :
    polymerLift X k ∈ X ∧ ZMod.torusCast K (polymerLift X k) = k := by
  have h : ∃ c ∈ X, ZMod.torusCast K c = k := by simpa using hk
  unfold polymerLift
  split_ifs
  exact h.choose_spec

variable {X}

/-- Two covering cubes of `X` with one reduction agree, when the spread of `X` is below `K`. -/
theorem eq_of_torusCast_eq (hX : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K)
    {c c' : Fin (n + 1) → ℤ}
    (hc : c ∈ X) (hc' : c' ∈ X) (h : ZMod.torusCast K c = ZMod.torusCast K c') : c = c' :=
  EuclideanSpace.eq_of_intCast_eq_of_abs_sub_lt h fun ν ↦ by linarith [hX c hc c' hc' ν]

theorem polymerLift_torusCast (hX : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K)
    {c : Fin (n + 1) → ℤ} (hc : c ∈ X) : polymerLift X (ZMod.torusCast K c) = c := by
  obtain ⟨h₁, h₂⟩ := polymerLift_mem X (k := ZMod.torusCast K c) (mem_image_of_mem _ hc)
  exact eq_of_torusCast_eq hX h₁ hc h₂

/-- The neighbouring cubes of a reduced cube are the reductions of the unit steps. -/
theorem mem_cubeNeighbours_torusCast_iff (c : Fin (n + 1) → ℤ) (m : Fin (n + 1) → ZMod K) :
    m ∈ cubeNeighbours (ZMod.torusCast K c) ↔
      ∃ e : Fin (n + 1) → ℤ, (∀ ν, |e ν| ≤ 1) ∧ m = ZMod.torusCast K (c + e) := by
  simp only [cubeNeighbours, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
    ZMod.torusCast_apply]
  constructor
  · intro h
    refine ⟨fun ν ↦ if m ν = (c ν : ZMod K) - 1 then -1 else if m ν = c ν then 0 else 1,
      fun ν ↦ ?_, funext fun ν ↦ ?_⟩
    · dsimp only
      split_ifs <;> simp
    · simp only [ZMod.torusCast_apply, Pi.add_apply, Int.cast_add]
      by_cases h1 : m ν = (c ν : ZMod K) - 1
      · simp only [h1, ↓reduceIte]
        push_cast
        ring
      · by_cases h2 : m ν = c ν
        · simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte]
          simp
        · simp only [h1, h2, ↓reduceIte]
          rcases h ν with h3 | h3 | h3
          · exact absurd h3 h1
          · exact absurd h3 h2
          · rw [h3]
            push_cast
            ring
  · rintro ⟨e, he, rfl⟩ ν
    simp only [ZMod.torusCast_apply, Pi.add_apply, Int.cast_add]
    have h1 := abs_le.1 (he ν)
    have : e ν = -1 ∨ e ν = 0 ∨ e ν = 1 := by omega
    rcases this with h | h | h <;> simp [h, sub_eq_add_neg]

end Lift

section Corners

variable {K K₁ K₂ : ℕ} {X : Finset (Fin (n + 1) → ℤ)}

theorem abs_sub_add_lt_of_add_two_le {K : ℕ} {x y e : ℤ} (h : |x - y| + 2 ≤ K) (he : |e| ≤ 1) :
    |x - (y + e)| < K := by
  have := abs_sub (x - y) e
  rw [sub_sub] at this
  linarith

/-- **Witness of the spread hypothesis**: a one-cube covering polymer has spread `0`, so it
satisfies `|c_ν - c'_ν| + 2 ≤ K` on every torus with `2 ≤ K` cubes per side. -/
theorem abs_sub_add_two_le_of_mem_singleton {K : ℕ} (hK : 2 ≤ K) (c₀ : Fin (n + 1) → ℤ) :
    ∀ c ∈ ({c₀} : Finset (Fin (n + 1) → ℤ)), ∀ c' ∈ ({c₀} : Finset (Fin (n + 1) → ℤ)), ∀ ν,
      |c ν - c' ν| + 2 ≤ K := by
  intro c hc c' hc' ν
  rw [Finset.mem_singleton] at hc hc'
  subst hc hc'
  simp only [sub_self, abs_zero, zero_add]
  exact_mod_cast hK

/-- **The neighbours of a reduced cube lie in the reduced polymer** iff the unit steps of the
covering cube stay in the covering polymer (spread at most `K - 2`). -/
theorem cubeNeighbours_torusCast_subset_iff (hX : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K)
    {c : Fin (n + 1) → ℤ} (hc : c ∈ X) :
    cubeNeighbours (ZMod.torusCast K c) ⊆ X.image (ZMod.torusCast K) ↔
      ∀ e : Fin (n + 1) → ℤ, (∀ ν, |e ν| ≤ 1) → c + e ∈ X := by
  constructor
  · intro h e he
    obtain ⟨c', hc', hc'e⟩ := Finset.mem_image.1
      (h ((mem_cubeNeighbours_torusCast_iff c _).2 ⟨e, he, rfl⟩))
    have : c' = c + e := EuclideanSpace.eq_of_intCast_eq_of_abs_sub_lt hc'e fun ν ↦
      abs_sub_add_lt_of_add_two_le (hX c' hc' c hc ν) (he ν)
    exact this ▸ hc'
  · intro h m hm
    obtain ⟨e, he, rfl⟩ := (mem_cubeNeighbours_torusCast_iff c m).1 hm
    exact mem_image_of_mem _ (h e he)

theorem polymerLift_mem_of_subset {k : Fin (n + 1) → ZMod K}
    (h : cubeNeighbours k ⊆ X.image (ZMod.torusCast K)) :
    polymerLift X k ∈ X ∧ ZMod.torusCast K (polymerLift X k) = k :=
  polymerLift_mem X (h (self_mem_cubeNeighbours k))

/-- Neighbours of a corner of one torus lift to neighbours of the matched corner of the other. -/
theorem cubeNeighbours_torusCast_polymerLift_subset
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) {k : Fin (n + 1) → ZMod K₁}
    (h : cubeNeighbours k ⊆ X.image (ZMod.torusCast K₁)) :
    cubeNeighbours (ZMod.torusCast K₂ (polymerLift X k)) ⊆ X.image (ZMod.torusCast K₂) := by
  obtain ⟨hm, hk⟩ := polymerLift_mem_of_subset h
  rw [cubeNeighbours_torusCast_subset_iff hX₂ hm, ← cubeNeighbours_torusCast_subset_iff hX₁ hm,
    hk]
  exact h

/-- **The corner bijection of a covering polymer** `X ⊆ ℤ^(n+1)` of spread at most `K_i - 2` on
two tori with `K₁`, `K₂` cubes per side: the corners `k` whose neighbours lie in the reduction of
`X` correspond through their lifts to `X`. -/
noncomputable def coverCornerEquiv (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) :
    {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆ X.image (ZMod.torusCast K₁)} ≃
      {k : Fin (n + 1) → ZMod K₂ // cubeNeighbours k ⊆ X.image (ZMod.torusCast K₂)} where
  toFun k := ⟨_, cubeNeighbours_torusCast_polymerLift_subset hX₁ hX₂ k.2⟩
  invFun k := ⟨_, cubeNeighbours_torusCast_polymerLift_subset hX₂ hX₁ k.2⟩
  left_inv k := Subtype.ext <| by
    obtain ⟨hm, hk⟩ := polymerLift_mem_of_subset k.2
    simp only [polymerLift_torusCast hX₂ hm, hk]
  right_inv k := Subtype.ext <| by
    obtain ⟨hm, hk⟩ := polymerLift_mem_of_subset k.2
    simp only [polymerLift_torusCast hX₁ hm, hk]

theorem coe_coverCornerEquiv_apply (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) (k) :
    (coverCornerEquiv hX₁ hX₂ k : Fin (n + 1) → ZMod K₂) =
      ZMod.torusCast K₂ (polymerLift X k.1) := rfl

/-- **The cube map of a covering polymer**: a cube of the first torus goes to the reduction on the
second torus of its lift to `X`. -/
noncomputable def coverCubeMap (X : Finset (Fin (n + 1) → ℤ)) (K₂ : ℕ)
    (k : Fin (n + 1) → ZMod K₁) : Fin (n + 1) → ZMod K₂ :=
  ZMod.torusCast K₂ (polymerLift X k)

theorem coverCubeMap_torusCast (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    {c : Fin (n + 1) → ℤ} (hc : c ∈ X) :
    coverCubeMap X K₂ (ZMod.torusCast K₁ c) = ZMod.torusCast K₂ c := by
  rw [coverCubeMap, polymerLift_torusCast hX₁ hc]

theorem injOn_coverCubeMap (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) :
    Set.InjOn (coverCubeMap X K₂ (K₁ := K₁)) (X.image (ZMod.torusCast K₁) : Set _) := by
  intro k hk k' hk' h
  obtain ⟨hm, hl⟩ := polymerLift_mem X (Finset.mem_coe.1 hk)
  obtain ⟨hm', hl'⟩ := polymerLift_mem X (Finset.mem_coe.1 hk')
  rw [← hl, ← hl', eq_of_torusCast_eq hX₂ hm hm' h]

theorem image_coverCubeMap (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁) :
    (X.image (ZMod.torusCast K₁)).image (coverCubeMap X K₂) = X.image (ZMod.torusCast K₂) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun c hc ↦ coverCubeMap_torusCast hX₁ hc

/-- **The neighbours of matched corners correspond under the cube map.** -/
theorem cubeNeighbours_coverCornerEquiv (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) (k) :
    cubeNeighbours (coverCornerEquiv hX₁ hX₂ k : Fin (n + 1) → ZMod K₂) =
      (cubeNeighbours k.1).image (coverCubeMap X K₂) := by
  obtain ⟨hm, hk⟩ := polymerLift_mem_of_subset k.2
  rw [coe_coverCornerEquiv_apply]
  set kc := polymerLift X k.1 with hkc
  have h2 : cubeNeighbours (ZMod.torusCast K₁ kc) ⊆ X.image (ZMod.torusCast K₁) := by
    rw [hk]
    exact k.2
  have hsteps := (cubeNeighbours_torusCast_subset_iff hX₁ hm).1 h2
  ext m
  rw [mem_cubeNeighbours_torusCast_iff, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨ZMod.torusCast K₁ (kc + e), ?_, coverCubeMap_torusCast hX₁ (hsteps e he)⟩
    rw [← hk, mem_cubeNeighbours_torusCast_iff]
    exact ⟨e, he, rfl⟩
  · rintro ⟨m₁, hm₁, rfl⟩
    rw [← hk, mem_cubeNeighbours_torusCast_iff] at hm₁
    obtain ⟨e, he, rfl⟩ := hm₁
    exact ⟨e, he, coverCubeMap_torusCast hX₁ (hsteps e he)⟩

end Corners

section Spinors

variable {s : Type*} {X : Finset (Fin (n + 1) → ℤ)}

/-- **The covering spinors over a covering polymer** `X`: a cube `c ∈ X`, a site `r` of the cube of
side `sc`, a chamber label and a spin. -/
abbrev CoverSpinor (X : Finset (Fin (n + 1) → ℤ)) (sc : ℕ) (s : Type*) :=
  {c // c ∈ X} × (Fin (n + 1) → Fin sc) × SignedPerm (Fin (n + 1)) × s

/-- The covering site `sc c + r` of a covering spinor. -/
def coverSpinorSite (sc : ℕ) (t : CoverSpinor X sc s) : Fin (n + 1) → ℤ :=
  fun ν ↦ (sc : ℤ) * t.1.1 ν + (t.2.1 ν : ℕ)

/-- **The projection of the covering spinors** to the chamber spinors of the torus of side
`sc K`. -/
def coverSpinor (sc K : ℕ) (t : CoverSpinor X sc s) :
    ((Fin (n + 1) → ZMod (sc * K)) × SignedPerm (Fin (n + 1))) × s :=
  ((ZMod.torusCast (sc * K) (coverSpinorSite sc t), t.2.2.1), t.2.2.2)

theorem eq_and_eq_of_mul_add_eq {sc : ℕ} (hs : 0 < sc) {c c' : ℤ} {r r' : Fin sc}
    (h : (sc : ℤ) * c + (r : ℕ) = sc * c' + (r' : ℕ)) : c = c' ∧ r = r' := by
  have hsc : (0 : ℤ) < sc := by exact_mod_cast hs
  have h₁ := (Int.ediv_emod_unique (a := (sc : ℤ) * c + (r : ℕ)) (q := c) (r := (r : ℕ)) hsc).2
    ⟨by ring, by positivity, by exact_mod_cast r.2⟩
  have h₂ := (Int.ediv_emod_unique (a := (sc : ℤ) * c + (r : ℕ)) (q := c') (r := (r' : ℕ))
    hsc).2 ⟨by rw [h]; ring, by positivity, by exact_mod_cast r'.2⟩
  refine ⟨h₁.1.symm.trans h₂.1, Fin.ext ?_⟩
  exact_mod_cast h₁.2.symm.trans h₂.2

/-- **The projections of the covering spinors are injective** when the spread of `X` is at most
`K - 2`. -/
theorem coverSpinor_injective {sc K : ℕ} (hs : 0 < sc)
    (hX : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K) :
    Injective (coverSpinor (X := X) (s := s) sc K) := by
  rintro ⟨⟨c, hc⟩, r, σ, α⟩ ⟨⟨c', hc'⟩, r', σ', α'⟩ h
  simp only [coverSpinor, Prod.mk.injEq] at h
  obtain ⟨⟨hsite, rfl⟩, rfl⟩ := h
  have hsite' : coverSpinorSite sc ((⟨c, hc⟩, r, σ, α) : CoverSpinor X sc s) =
      coverSpinorSite sc ((⟨c', hc'⟩, r', σ, α) : CoverSpinor X sc s) := by
    refine EuclideanSpace.eq_of_intCast_eq_of_abs_sub_lt hsite fun ν ↦ ?_
    simp only [coverSpinorSite]
    have h1 := hX c hc c' hc' ν
    have hr := (r ν).2
    have hr' := (r' ν).2
    have hsc : (0 : ℤ) < sc := by exact_mod_cast hs
    have : |(sc : ℤ) * (c ν - c' ν)| = sc * |c ν - c' ν| := by
      rw [abs_mul, abs_of_pos hsc]
    rw [abs_lt] at ⊢
    constructor <;> push_cast <;> nlinarith [abs_nonneg (c ν - c' ν), le_abs_self (c ν - c' ν),
      neg_abs_le (c ν - c' ν)]
  have key : ∀ ν, c ν = c' ν ∧ r ν = r' ν := fun ν ↦
    eq_and_eq_of_mul_add_eq hs (congrFun hsite' ν)
  have hcc : c = c' := funext fun ν ↦ (key ν).1
  subst hcc
  have hrr : r = r' := funext fun ν ↦ (key ν).2
  subst hrr
  rfl

theorem cubeCorner_torusCast {K sc : ℕ} [NeZero K] (kc : Fin (n + 1) → ℤ) (μ : Fin (n + 1)) :
    cubeCorner sc (sc * K) (ZMod.torusCast K kc μ) = (((sc : ℤ) * kc μ : ℤ) : ZMod (sc * K)) := by
  have h : (((sc : ℤ) * ((kc μ : ZMod K).val : ℤ) : ℤ) : ZMod (sc * K)) =
      (((sc : ℤ) * kc μ : ℤ) : ZMod (sc * K)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.val_intCast]
    refine ⟨kc μ / K, ?_⟩
    push_cast
    linear_combination (sc : ℤ) * (Int.emod_add_mul_ediv (kc μ) K).symm
  rw [← h, cubeCorner, ZMod.torusCast_apply]
  push_cast
  rfl

/-- **The cutoffs of the cubes of a reduced polymer live over its covering spinors**: if the
neighbours of `k` lie in the reduction of `X`, every chamber spinor where `h_k ≠ 0` is the
projection of a covering spinor. -/
theorem mem_range_coverSpinor_of_cosCubePartition_ne_zero {sc K : ℕ} [NeZero K] (hs : 0 < sc)
    (hX : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K) {k : Fin (n + 1) → ZMod K}
    (hk : cubeNeighbours k ⊆ X.image (ZMod.torusCast K))
    {z : ((Fin (n + 1) → ZMod (sc * K)) × SignedPerm (Fin (n + 1))) × s}
    (hz : cosCubePartition sc k z.1.1 ≠ 0) : z ∈ Set.range (coverSpinor (X := X) sc K) := by
  obtain ⟨hm, hkc⟩ := polymerLift_mem_of_subset hk
  set kc := polymerLift X k with hkcdef
  have h2 : cubeNeighbours (ZMod.torusCast K kc) ⊆ X.image (ZMod.torusCast K) := by
    rw [hkc]
    exact hk
  have hsteps := (cubeNeighbours_torusCast_subset_iff hX hm).1 h2
  have hsc : (0 : ℤ) < sc := by exact_mod_cast hs
  set d : Fin (n + 1) → ℤ := fun μ ↦ (z.1.1 μ - (cubeCorner sc (sc * K) (k μ) +
    ((sc / 2 : ℕ) : ZMod (sc * K)))).valMinAbs + ((sc / 2 : ℕ) : ℤ) with hd
  have hdlt : ∀ μ, -(sc : ℤ) < d μ ∧ d μ < 2 * sc := fun μ ↦ by
    have h := lt_of_cosCubePartition_ne_zero sc hs k hz μ
    rw [circleDist] at h
    have h' : ((z.1.1 μ - (cubeCorner sc (sc * K) (k μ) +
        ((sc / 2 : ℕ) : ZMod (sc * K)))).valMinAbs.natAbs : ℝ) < sc := by
      have : (3 * sc / 4 : ℝ) ≤ sc := by
        have : (0 : ℝ) ≤ sc := by positivity
        linarith
      exact lt_of_lt_of_le (by exact_mod_cast h) this
    have h'' := abs_lt.1 (show |(z.1.1 μ - (cubeCorner sc (sc * K) (k μ) +
        ((sc / 2 : ℕ) : ZMod (sc * K)))).valMinAbs| < sc by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h')
    have hh : ((sc / 2 : ℕ) : ℤ) * 2 ≤ sc := by exact_mod_cast Nat.div_mul_le_self sc 2
    have hh0 : (0 : ℤ) ≤ ((sc / 2 : ℕ) : ℤ) := Nat.cast_nonneg _
    simp only [hd]
    constructor <;> linarith [h''.1, h''.2]
  set e : Fin (n + 1) → ℤ := fun μ ↦ d μ / sc with he
  have hr : ∀ μ, 0 ≤ d μ % sc ∧ d μ % sc < sc := fun μ ↦
    ⟨Int.emod_nonneg _ hsc.ne', Int.emod_lt_of_pos _ hsc⟩
  have hde : ∀ μ, (sc : ℤ) * e μ + d μ % sc = d μ := fun μ ↦ Int.mul_ediv_add_emod (d μ) sc
  have he1 : ∀ μ, |e μ| ≤ 1 := fun μ ↦ by
    have h1 := hdlt μ
    have h2 := hr μ
    have h3 := hde μ
    rw [abs_le]
    constructor
    · by_contra hlt
      have : e μ ≤ -2 := by omega
      nlinarith
    · by_contra hlt
      have : 2 ≤ e μ := by omega
      nlinarith
  refine ⟨(⟨kc + e, hsteps e he1⟩, fun μ ↦ ⟨(d μ % sc).toNat, by have := hr μ; omega⟩, z.1.2,
    z.2), ?_⟩
  simp only [coverSpinor]
  refine Prod.ext (Prod.ext (funext fun μ ↦ ?_) rfl) rfl
  simp only [ZMod.torusCast_apply, coverSpinorSite]
  have hzμ : z.1.1 μ = cubeCorner sc (sc * K) (k μ) + ((d μ : ℤ) : ZMod (sc * K)) := by
    simp only [hd, Int.cast_add, Int.cast_natCast, ZMod.coe_valMinAbs]
    ring
  have hcc : cubeCorner sc (sc * K) (k μ) = (((sc : ℤ) * kc μ : ℤ) : ZMod (sc * K)) := by
    rw [← hkc]
    exact cubeCorner_torusCast kc μ
  rw [hzμ, hcc, Int.toNat_of_nonneg (hr μ).1, Pi.add_apply,
    show (sc : ℤ) * (kc μ + e μ) + d μ % sc = sc * kc μ + d μ by linear_combination hde μ]
  push_cast
  ring

/-- A covering spinor lies over a chart spinor of a reduced corner iff its covering site is the
lifted chart site (spread at most `K - 2`, chart sites in the three cubes around the corner,
`-s ≤ ⌊s/2⌋ + d < 2 s`: `chartOffset_mem_Ico_of_dvd`). -/
theorem coverSpinor_eq_chartIndex_iff {J sc K a : ℕ} [NeZero K] (hs : 0 < sc)
    (hX : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K) {kc : Fin (n + 1) → ℤ} (hkc : kc ∈ X)
    (t : CoverSpinor X sc s)
    (x : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
    (hx : ∀ ν, -(sc : ℤ) ≤ ((sc / 2 : ℕ) : ℤ) + chartOffset a J sc (ZMod.torusCast K kc) x.1.1 ν ∧
      ((sc / 2 : ℕ) : ℤ) + chartOffset a J sc (ZMod.torusCast K kc) x.1.1 ν < 2 * sc) :
    coverSpinor sc K t =
        chartIndex (chartSite (ZMod.torusCast (sc * K)) a J sc (ZMod.torusCast K kc)) x ↔
      coverSpinorSite sc t = (fun ν ↦ (sc : ℤ) * kc ν + ((sc / 2 : ℕ) : ℤ) +
          chartOffset a J sc (ZMod.torusCast K kc) x.1.1 ν)
        ∧ t.2.2.1 = x.1.2 ∧ t.2.2.2 = x.2 := by
  have hcs := chartSite_eq_torusCast_of_cast (K := K) (s := sc) (a := a) kc x.1.1
  simp only [coverSpinor, chartIndex, Prod.mk.injEq]
  rw [hcs, and_assoc]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ EuclideanSpace.eq_of_intCast_eq_of_abs_sub_lt h
    fun ν ↦ ?_, fun h ↦ congrArg _ h⟩
  obtain ⟨⟨c, hc⟩, r, σ, α⟩ := t
  simp only [coverSpinorSite]
  have h1 := hX c hc kc hkc ν
  have hr := (r ν).2
  obtain ⟨hd1, hd2⟩ := hx ν
  have hsc : (0 : ℤ) < sc := by exact_mod_cast hs
  have hh : ((sc / 2 : ℕ) : ℤ) * 2 ≤ sc := by exact_mod_cast Nat.div_mul_le_self sc 2
  have hh0 : (0 : ℤ) ≤ ((sc / 2 : ℕ) : ℤ) := Nat.cast_nonneg _
  rw [abs_lt]
  push_cast at hh hh0 hd1 hd2 ⊢
  constructor <;> nlinarith [abs_nonneg (c ν - kc ν), le_abs_self (c ν - kc ν),
    neg_abs_le (c ν - kc ν)]

/-- **The chart compatibility of the covering pair** (the hypothesis `hf` of
`submatrix_perturbedPolymerKernel_eq_of_chart`): for a covering polymer of spread at most
`K_i - 2` and blocks of side `a ∣ sc`, a covering spinor lies over a window spinor of the chart of
`k` on the first torus iff it lies over that of the matched corner on the second. -/
theorem coverSpinor_eq_chartIndex_iff_coverCornerEquiv {J sc K₁ K₂ a : ℕ} [NeZero K₁] [NeZero K₂]
    [NeZero a] (hs : 0 < sc) (ha : a ∣ sc)
    (hJ₁ : a * J ≤ sc + a * (sc / 2 / a)) (hJ₂ : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆ X.image (ZMod.torusCast K₁)})
    (t : CoverSpinor X sc s)
    (x : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
    (hx : x.1.1 ∈ chartWindow (sc * K₁) a J) :
    coverSpinor sc K₁ t = chartIndex (chartSite (ZMod.torusCast (sc * K₁)) a J sc k.1) x ↔
      coverSpinor sc K₂ t =
        chartIndex (chartSite (ZMod.torusCast (sc * K₂)) a J sc
          (coverCornerEquiv hX₁ hX₂ k).1) x := by
  obtain ⟨hm, hk⟩ := polymerLift_mem_of_subset k.2
  have hy : ∀ ν, (x.1.1 ν).val < chartWidth a J := fun ν ↦ by
    have h := hx
    simp only [chartWindow, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact (h ν).1
  have hw := chartOffset_mem_Ico_of_dvd (k := k.1) ha hJ₁ hJ₂ hy
  have hoff : chartOffset a J sc (ZMod.torusCast K₂ (polymerLift X k.1)) x.1.1 =
      chartOffset a J sc k.1 x.1.1 := chartOffset_eq_of_dvd ha _ _ _
  rw [coe_coverCornerEquiv_apply]
  conv_lhs => rw [← hk]
  rw [coverSpinor_eq_chartIndex_iff hs hX₁ hm t x (by rw [hk]; exact hw),
    coverSpinor_eq_chartIndex_iff hs hX₂ hm t x (by rw [hoff]; exact hw), hoff, hk]

end Spinors

section Propagator

variable {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **[CV1, eq:rgcov-local-polymer-kernel] for `S_y(Z, A)` at a covering pair**: for a covering
polymer `X ⊆ ℤ^(n+1)` of cubes of side `sc` with spread at most `K_i - 2` on two tori with `K₁`,
`K₂` cubes per side, blocks with `L ℓ₁ ∣ sc`, and data agreeing along the charts of the corners
matched by `coverCornerEquiv` (FBM1's window `J = ⌊3 (s / (L ℓ₁)) / 2⌋` of `blockedPropagatorC`),
  the
polymer propagators of the reductions `Z_i = pr_i X` (walk supports `cubeNeighbours`) agree on the
covering spinors: the restrictions of `S_y(Z₁)` and `S_y(Z₂)` along `coverSpinor sc K₁`,
`coverSpinor sc K₂` are equal. The corner bijection, the cube map, the chart compatibility and the
cutoff support are `coverCornerEquiv`, `coverCubeMap`,
`coverSpinor_eq_chartIndex_iff_coverCornerEquiv` and
`mem_range_coverSpinor_of_cosCubePartition_ne_zero`. -/
theorem submatrix_blockedPropagatorC_eq_of_cover {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    (hJw : J = 3 * (sc / (L * ℓ₁)) / 2) (hsc : 4 * (L * ℓ₁) < sc) (ha : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hN3₁ : 3 * sc + L * ℓ₁ ≤ sc * K₁)
    (hN3₂ : 3 * sc + L * ℓ₁ ≤ sc * K₂)
    {X : Finset (Fin (n + 1) → ℤ)} (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) (M : ℝ)
    (Γ : Matrix s s ℂ) (a b bL : ℝ) {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {z₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    {Q₁ : Matrix (B₁ × s) (((Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q₁' : Matrix (((Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ}
    {P₁ : Matrix (B₁ × s) (B₁ × s) ℂ}
    {Q₂ : Matrix (B₂ × s) (((Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q₂' : Matrix (((Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1))) × s) (B₂ × s) ℂ}
    {P₂ : Matrix (B₂ × s) (B₂ × s) ℂ}
    (hR₁ : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) (Q₁' * Q₁) (Q₁' * P₁ * Q₁) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    (hR₂ : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) (Q₂' * Q₂) (Q₂' * P₂ * Q₂) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    (hz : ∀ k, ∀ y ∈ chartWindow (sc * K₁) (L * ℓ₁) J, ∀ μ,
      z₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc k.1 y, μ)) =
        z₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
          (coverCornerEquiv hX₁ hX₂ k).1 y, μ)))
    (hQ : ∀ k, ∀ x y, x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      y.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      (Q₁' * Q₁) (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc k.1) y) =
        (Q₂' * Q₂) (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (coverCornerEquiv hX₁ hX₂ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (coverCornerEquiv hX₁ hX₂ k).1) y))
    (hQP : ∀ k, ∀ x y, x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      y.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      (Q₁' * P₁ * Q₁) (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc k.1) y) =
        (Q₂' * P₂ * Q₂) (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (coverCornerEquiv hX₁ hX₂ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (coverCornerEquiv hX₁ hX₂ k).1) y))
    (y : ℝ) :
    (blockedPropagatorC γ w ρ (ZMod.torusCast (sc * K₁)) L ℓ₁ M sc Γ a b bL z₁ Q₁
        Q₁' P₁ cubeNeighbours (X.image (ZMod.torusCast K₁)) y).submatrix
        (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
      (blockedPropagatorC γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ M sc Γ a b bL z₂ Q₂
        Q₂' P₂ cubeNeighbours (X.image (ZMod.torusCast K₂)) y).submatrix
        (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  have hs : 0 < sc := Nat.pos_of_ne_zero (NeZero.ne sc)
  have hk : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆
      X.image (ZMod.torusCast K₁)}, ∀ ν, sc * (k.1 ν).val % (L * ℓ₁) =
        sc * ((coverCornerEquiv hX₁ hX₂ k).1 ν).val % (L * ℓ₁) := fun k ν ↦ by
    rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right ha _),
      Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right ha _)]
  exact submatrix_blockedPropagatorC_eq_of_chart γ w ρ hJw rfl rfl ha hodd hN3₁ hN3₂ hs hsc M Γ a b
    bL hR₁
    hR₂
    (coverCornerEquiv hX₁ hX₂) (injOn_coverCubeMap hX₂) (image_coverCubeMap hX₁)
    (cubeNeighbours_coverCornerEquiv hX₁ hX₂) hk (coverSpinor_injective hs hX₁)
    (coverSpinor_injective hs hX₂)
    (fun k t x hx ↦ coverSpinor_eq_chartIndex_iff_coverCornerEquiv hs ha
      (by rw [hJw]; exact (chartBounds_three_mul_div_two ha hodd).1)
      (by rw [hJw]; exact (chartBounds_three_mul_div_two ha hodd).2) hX₁ hX₂ k t x hx)
    (fun k z hz ↦ mem_range_coverSpinor_of_cosCubePartition_ne_zero hs hX₁ k.2 hz) hz hQ hQP y

end Propagator

end CoverPair

end AffineSignedPerm
