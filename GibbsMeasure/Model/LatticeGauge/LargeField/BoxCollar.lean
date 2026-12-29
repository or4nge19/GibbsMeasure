/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BoxGeometry
public import GibbsMeasure.Model.LatticeGauge.LargeField.BoxRegion
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparedDomains

/-!
# The box of the large-field operation: its read cone and its retained plaquettes

Two box leaves of RS11 `solution.md` §2.6 on the physical regions of CMP 122 (1989) 175,
(1.73)–(1.75).

* **The read cone lies in the healed domain** (`coreCone_subset_guard`,
  `levelReadLinks_subset_healedDomain`). The generic collar implication
  `levelReadLinks_subset_of_collar` asks every finest link within `ℓ¹` distance `(M - 2) L^k` of
  the iterated block centre of a coarse link of `T` to lie in the target set. For the cubes of
  side `M L^k` and the box `Λ = (Ωᶜ)^{∼4} ∩ Z` of a union `Z` of components of the large-field
  set (`IsComponentUnion`), an `ℓ¹` displacement is a sup displacement, `(M - 2) L^k ≤ M L^k`,
  and the cube collar premise `cubeIndex_mem_healedDomain_of_mem_cubeNbhd` applies: if the block
  centres of `T` lie in cubes of the box, the cone lies in the cubes of `Ω′ = Ω ∪ Z`.
* **The plaquettes of `Z` are retained** (`corePlaquetteLinks_mem_retainedBonds`,
  `mem_retainedBonds_union_of_mem`). With the region `Z` adjoined at every level (the domains
  `Ω_j ∪ Z` of the determining set `𝔅_k(Z)` of (1.19)–(1.20), `isDomainSequence_union`), a
  site of the coarsest level whose block meets `Z` is in `Λ_k`
  (`towerIndex_mem_levelSites_union`), so a plaquette of that level with two diagonal corners
  over `Z` has its four links retained.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-! ### The read cone lies in the healed domain -/

/-- **The read cone of the box lies in the healed domain** (RS11 `coreCone_subset_guard`): for
cubes of side `M L^k` tiling the finest torus, if the iterated block centre of every coarse link
of `T` lies in a cube of the box `(Ωᶜ)^{∼4} ∩ Z` of a union `Z` of components of the large-field
set and `2 (d + 1) L ≤ (M - 2) (L - 1)`, every finest link read by `M^k` on `T` lies in a cube of
the healed domain `Ω ∪ Z`. -/
theorem levelReadLinks_subset_healedDomain (m k M : ℕ) {Nc : ℕ}
    (hm : towerSize L N (m + k) = M * L ^ k * Nc) {Ωc Ω Z : Set (ι → ZMod Nc)}
    (hZ : IsComponentUnion Ω Z) {T : Set (LatticeLink (ι → ZMod (towerSize L N m)) ι)}
    (hT : ∀ c ∈ T, cubeIndex (M * L ^ k) Nc (levelCenter L N m k c.site) ∈ largeFieldBox Ωc Z)
    (hM : 2 * (Fintype.card ι + 1) * (L : ℝ) ≤ ((M : ℝ) - 2) * (L - 1)) :
    levelReadLinks L N m k T ⊆
      {l | cubeIndex (M * L ^ k) Nc l.site ∈ healedDomain Ω Z} := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hM2 : 2 ≤ M := by
    by_contra h
    push Not at h
    have hM1 : (M : ℝ) ≤ 1 := by exact_mod_cast (by omega : M ≤ 1)
    have : ((M : ℝ) - 2) * (L - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have : (0 : ℝ) < 2 * (Fintype.card ι + 1) * L := by positivity
    linarith
  have hℓ : 0 < M * L ^ k := Nat.mul_pos (by omega) (pow_pos (NeZero.pos L) k)
  refine levelReadLinks_subset_of_collar m k (M := (M : ℝ)) (fun c hc l hl ↦ ?_) hM
  refine cubeIndex_mem_healedDomain_of_mem_cubeNbhd hℓ hm (r := (M - 2) * L ^ k) (Ωc := Ωc)
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hZ
    ⟨fun μ ↦ -(l.site μ - levelCenter L N m k c.site μ).valMinAbs, fun μ ↦ ?_, ?_⟩
  · have h1 : ((l.site μ - levelCenter L N m k c.site μ).valMinAbs.natAbs : ℝ) ≤
        torusDist l.site (levelCenter L N m k c.site) :=
      single_le_sum
        (f := fun ν ↦ ((l.site ν - levelCenter L N m k c.site ν).valMinAbs.natAbs : ℝ))
        (fun ν _ ↦ by positivity) (mem_univ μ)
    have h2 : ((l.site μ - levelCenter L N m k c.site μ).valMinAbs.natAbs : ℝ) ≤
        (((M - 2) * L ^ k : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hM2]
      linarith
    have h3 : (l.site μ - levelCenter L N m k c.site μ).valMinAbs.natAbs ≤ (M - 2) * L ^ k := by
      exact_mod_cast h2
    change |-(l.site μ - levelCenter L N m k c.site μ).valMinAbs| ≤ (((M - 2) * L ^ k : ℕ) : ℤ)
    rw [abs_neg, Int.abs_eq_natAbs]
    exact_mod_cast h3
  · have : (l.site + fun μ ↦
        ((-(l.site μ - levelCenter L N m k c.site μ).valMinAbs : ℤ) : ZMod _)) =
        levelCenter L N m k c.site := by
      funext μ
      simp [ZMod.coe_valMinAbs]
    change (l.site + fun μ ↦
      ((-(l.site μ - levelCenter L N m k c.site μ).valMinAbs : ℤ) : ZMod _)) ∈
        cubeIndex (M * L ^ k) Nc ⁻¹' largeFieldBox Ωc Z
    rw [this]
    exact hT c hc

/-! ### The plaquettes over the region are retained -/

variable {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}
  {Z : Finset (ι → ZMod (towerSize L N k))}

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **A block over the region is a site of `Λ_k`** for the domains `Ω_j ∪ Z`: a fine site of `Z`
lies in every domain, so its layer is `k`. -/
theorem towerIndex_mem_levelSites_union {i : ℕ} (hi : i = 0) {x : ι → ZMod (towerSize L N k)}
    (hx : x ∈ Z) : towerIndex L N k i x ∈ levelSites L N k (fun j ↦ Ω j ∪ Z) i := by
  refine mem_image.2 ⟨x, mem_filter.2 ⟨mem_union_right _ hx, ?_⟩, rfl⟩
  rw [hi, Nat.sub_zero]
  exact Nat.findGreatest_eq (mem_union_right _ hx)

/-- **The links of a coarsest plaquette with two diagonal corners over `Z` are retained** for the
domains `Ω_j ∪ Z` (RS11 `corePlaquetteLinks_mem_retainedBonds`, for the plaquettes of the box
`Λ ⊆ Z`). -/
theorem mem_retainedBonds_union_of_mem {i : Fin (k + 1)} (hi : (i : ℕ) = 0)
    {p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι}
    (h₀ : ∃ x ∈ Z, towerIndex L N k i x = p.site)
    (h₁ : ∃ x ∈ Z, towerIndex L N k i x = p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : b ∈ p.links (Pi.single · 1)) :
    b ∈ retainedBonds L N k (fun j ↦ Ω j ∪ Z) i := by
  obtain ⟨x₀, hx₀, hx₀'⟩ := h₀
  obtain ⟨x₁, hx₁, hx₁'⟩ := h₁
  have h0 := towerIndex_mem_levelSites_union (Ω := Ω) hi hx₀
  have h1 := towerIndex_mem_levelSites_union (Ω := Ω) hi hx₁
  rw [hx₀'] at h0
  rw [hx₁'] at h1
  refine mem_retainedBonds_of_mem_links h0 h1 (fun q _ ↦ ?_) hb
  rw [levelInnerSites_of_eq_zero hi]
  exact Finset.notMem_empty q

end LatticeGauge.LargeField
