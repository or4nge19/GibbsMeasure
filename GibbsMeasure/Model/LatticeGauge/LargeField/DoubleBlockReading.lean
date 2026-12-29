/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassIsStepChart

/-!
# Reading the double block of a coarse link on one fixed torus

A one-step average reads the field on the double block of its coarse link only (T. Bałaban, CMP 98
(1985) 17, §D, first paragraph). The double block of `c` on `(ℤ/LM)^ι` is read on a fixed torus
`(ℤ/LN)^ι`, `N ≥ 3`, by a map of links, so it acts on fields with values in any type
(`exists_transport_doubleBlockLinks` is the linear form).

* `exists_doubleBlockLinks_read`: the map of links, one for all tori `M`;
* `exists_plaquette_of_read`: a plaquette on the fixed double block is one of the given torus with
  the same holonomy;
* `relativeLogAverageUnits_eq_of_box_pair`: the relative contour average (CMP 98 (105)) of a field
  at a background reads both on the box of the pair of blocks.
-/

@[expose] public section

open Finset

namespace LatticeGauge

local notation "𝐁[" L ", " μ "]" => integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
  (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : _ → ℤ) ν')

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- A link of the double block is read from the centre in the box of the pair of blocks. -/
theorem exists_box_of_mem_doubleBlockLinks {N : ℕ} [NeZero N] (h3 : 3 ≤ N)
    {c : LatticeLink (ι → ZMod N) ι} {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∈ LargeField.doubleBlockLinks L N c) :
    ∃ v : ι → ℤ, v ∈ 𝐁[L, c.dir] ∧ v + Pi.single l.dir 1 ∈ 𝐁[L, c.dir] ∧
      torusBlockCenter L N c.site + ZMod.torusCast (L * N) v = l.site := by
  obtain ⟨m, hm, hm', hml⟩ := LargeField.exists_lift_of_mem_doubleBlockLinks h3 hl
  have hv := sub_blockCentreLift_mem_integerBox c.site c.dir hm
  have hv' := sub_blockCentreLift_mem_integerBox c.site c.dir hm'
  rw [add_sub_right_comm] at hv'
  exact ⟨m - blockCentreLift L c.site, hv, hv', by
    rw [map_sub, torusCast_blockCentreLift, add_sub_cancel, hml]⟩

omit [Fintype ι] in
/-- On a torus of side at least `3` the box of the pair of blocks is read injectively. -/
theorem eq_of_torusBlockCenter_add_torusCast_eq {N : ℕ} [NeZero N] (h3 : 3 ≤ N) {μ : ι}
    {z : ι → ZMod N} {v w : ι → ℤ} (hv : v ∈ 𝐁[L, μ]) (hw : w ∈ 𝐁[L, μ])
    (h : torusBlockCenter L N z + ZMod.torusCast (L * N) v =
      torusBlockCenter L N z + ZMod.torusCast (L * N) w) : v = w := by
  have hb : ∀ u : ι → ℤ, u ∈ 𝐁[L, μ] → blockCentreLift L z + u ∈
      integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) := fun u hu ν ↦ by
    have := hu ν
    simp only [blockBoxLow, blockBoxHigh, Pi.add_apply]
    constructor <;> linarith [this.1, this.2]
  exact add_left_cancel (eq_of_torusCast_eq_of_mem_integerBox h3 z μ (hb v hv) (hb w hw) (by
    rw [map_add, map_add, add_left_cancel h]))

/-- **The double block of a coarse link is read on one torus** `N ≥ 3`: there is a map of links
from the double block of `(0, μ)` on `(ℤ/LN)^ι` to that of `(z, μ)` on `(ℤ/LM)^ι`, for every `M` and
`z`, which is the identity on the box of the pair of blocks read from the centres. -/
theorem exists_doubleBlockLinks_read {N : ℕ} [NeZero N] (h3 : 3 ≤ N) (μ : ι) :
    ∃ ρ : (M : ℕ) → (ι → ZMod M) → LatticeLink (ι → ZMod (L * N)) ι →
        LatticeLink (ι → ZMod (L * M)) ι,
      (∀ (M : ℕ) [NeZero M] (z : ι → ZMod M), ∀ l ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩,
        ρ M z l ∈ LargeField.doubleBlockLinks L M ⟨z, μ⟩) ∧
      ∀ (M : ℕ) (z : ι → ZMod M) (v : ι → ℤ) (ν : ι), v ∈ 𝐁[L, μ] →
        v + Pi.single ν 1 ∈ 𝐁[L, μ] →
          ρ M z ⟨torusBlockCenter L N 0 + ZMod.torusCast (L * N) v, ν⟩ =
            ⟨torusBlockCenter L M z + ZMod.torusCast (L * M) v, ν⟩ := by
  classical
  choose w hw hw' hwl using fun (l : LatticeLink (ι → ZMod (L * N)) ι)
    (hl : l ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩) ↦ exists_box_of_mem_doubleBlockLinks h3 hl
  refine ⟨fun M z l ↦ ⟨torusBlockCenter L M z + ZMod.torusCast (L * M)
    (if hl : l ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩ then w l hl else 0), l.dir⟩,
    fun M _ z l hl ↦ ?_, fun M z v ν hv hv' ↦ ?_⟩
  · dsimp only
    rw [dite_eq_left hl]
    exact mem_doubleBlockLinks_torusBlockCenter_add z μ (hw l hl) (hw' l hl)
  · have hl : (⟨torusBlockCenter L N 0 + ZMod.torusCast (L * N) v, ν⟩ :
        LatticeLink (ι → ZMod (L * N)) ι) ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩ :=
      mem_doubleBlockLinks_torusBlockCenter_add 0 μ hv hv'
    dsimp only
    rw [dite_eq_left hl, eq_of_torusBlockCenter_add_torusCast_eq h3 (hw _ hl) hv (hwl _ hl)]

/-- **A plaquette on the double block of the fixed torus** is a plaquette on the double block of
the given torus, with the same holonomy of the field read there. -/
theorem exists_plaquette_of_read {G : Type*} [Group G] {M N : ℕ} [NeZero M] [NeZero N]
    (h3 : 3 ≤ N) {c : LatticeLink (ι → ZMod M) ι}
    {ρ : LatticeLink (ι → ZMod (L * N)) ι → LatticeLink (ι → ZMod (L * M)) ι}
    (hρ : ∀ (v : ι → ℤ) (ν : ι), v ∈ 𝐁[L, c.dir] → v + Pi.single ν 1 ∈ 𝐁[L, c.dir] →
      ρ ⟨torusBlockCenter L N 0 + ZMod.torusCast (L * N) v, ν⟩ =
        ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩)
    {W : LatticeLink (ι → ZMod (L * N)) ι → G} {V : LatticeLink (ι → ZMod (L * M)) ι → G}
    (hW : ∀ l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩, W l = V (ρ l))
    (p : LatticePlaquette (ι → ZMod (L * N)) ι)
    (hp : ∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x = 0 ∨
      torusBlockIndex L N x = 0 + Pi.single c.dir 1) :
    ∃ q : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ q.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) ∧
      plaquetteHolonomy (Pi.single · 1) W p = plaquetteHolonomy (Pi.single · 1) V q := by
  obtain ⟨s, a, b, hab⟩ := p
  simp only [corners_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] at hp
  obtain ⟨h0, h1, h2, h12⟩ := hp
  set c₁ : LatticeLink (ι → ZMod N) ι := ⟨0, c.dir⟩ with hc₁
  have hl₁ : (⟨s, a⟩ : LatticeLink (ι → ZMod (L * N)) ι) ∈ LargeField.doubleBlockLinks L N c₁ :=
    LargeField.mem_doubleBlockLinks.2 ⟨h0, h1⟩
  have hl₂ : (⟨s + Pi.single a 1, b⟩ : LatticeLink (ι → ZMod (L * N)) ι) ∈
      LargeField.doubleBlockLinks L N c₁ := LargeField.mem_doubleBlockLinks.2 ⟨h1, h12⟩
  have hl₃ : (⟨s + Pi.single b 1, a⟩ : LatticeLink (ι → ZMod (L * N)) ι) ∈
      LargeField.doubleBlockLinks L N c₁ :=
    LargeField.mem_doubleBlockLinks.2 ⟨h2, by rw [add_right_comm]; exact h12⟩
  have hl₄ : (⟨s, b⟩ : LatticeLink (ι → ZMod (L * N)) ι) ∈ LargeField.doubleBlockLinks L N c₁ :=
    LargeField.mem_doubleBlockLinks.2 ⟨h0, h2⟩
  have hcast : ∀ (K : ℕ) (x : ι → ZMod (L * K)) (v : ι → ℤ) (ν : ι),
      x + ZMod.torusCast (L * K) (v + Pi.single ν 1) =
        x + ZMod.torusCast (L * K) v + Pi.single ν 1 := fun K x v ν ↦ by
    rw [map_add, ZMod.torusCast_single, add_assoc]
  obtain ⟨v, hv, hva, hvs⟩ := exists_box_of_mem_doubleBlockLinks h3 hl₁
  obtain ⟨v₄, hv₄, hv₄b, hvs₄⟩ := exists_box_of_mem_doubleBlockLinks h3 hl₄
  obtain rfl : v₄ = v := eq_of_torusBlockCenter_add_torusCast_eq h3 hv₄ hv (hvs₄.trans hvs.symm)
  obtain ⟨v₂, hv₂, hv₂b, hvs₂⟩ := exists_box_of_mem_doubleBlockLinks h3 hl₂
  have e₂ : v₂ = v₄ + Pi.single a 1 := eq_of_torusBlockCenter_add_torusCast_eq h3 hv₂ hva
    (hvs₂.trans (by rw [hcast, hvs]))
  rw [e₂] at hv₂b
  dsimp only at hva hv₄b hv₂b hvs
  have hba : v₄ + Pi.single b 1 + Pi.single a 1 ∈ 𝐁[L, c.dir] := by
    rw [add_right_comm]
    exact hv₂b
  have hsN : torusBlockCenter L N 0 + ZMod.torusCast (L * N) v₄ = s := hvs
  refine ⟨⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v₄, a, b, hab⟩, ?_, ?_⟩
  · have k₁ := LargeField.mem_doubleBlockLinks.1
      (mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M) c.site c.dir hv hva)
    have k₂ := LargeField.mem_doubleBlockLinks.1
      (mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M) c.site c.dir hva hv₂b)
    have k₄ := LargeField.mem_doubleBlockLinks.1
      (mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M) c.site c.dir hv hv₄b)
    dsimp only at k₁ k₂ k₄
    rw [hcast] at k₂
    simp only [corners_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨k₁.1, k₁.2, k₄.2, k₂.2⟩
  · have r₁ := hρ v₄ a hv hva
    have r₂ := hρ (v₄ + Pi.single a 1) b hva hv₂b
    have r₃ := hρ (v₄ + Pi.single b 1) a hv₄b hba
    have r₄ := hρ v₄ b hv hv₄b
    rw [hcast, hcast, hsN] at r₂ r₃
    rw [hsN] at r₁ r₄
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hW _ hl₁, hW _ hl₂, hW _ hl₃, hW _ hl₄, r₁, r₂, r₃, r₄]

variable {A : Type*} [CStarAlgebra A]

/-- **The relative contour average at a background has the finite pattern** (CMP 98 (105) with the
mean over the contour family of CMP 109 p. 252): it reads the background and the field on the box
of the pair of blocks, on tori of any sides (`relativeLogAverageUnits_eq_of_box` is the case of the
flat background). -/
theorem relativeLogAverageUnits_eq_of_box_pair {M M' : ℕ} [NeZero M] [NeZero M']
    {V W : LatticeLink (ι → ZMod (L * M)) ι → Aˣ} {V' W' : LatticeLink (ι → ZMod (L * M')) ι → Aˣ}
    (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι) (hdir : c.dir = c'.dir)
    (hbox : ∀ (v : ι → ℤ) (ν : ι), v ∈ 𝐁[L, c.dir] → v + Pi.single ν 1 ∈ 𝐁[L, c.dir] →
      V ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ =
          V' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') v, ν⟩ ∧
        W ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ =
          W' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') v, ν⟩) :
    relativeLogAverageUnits (Pi.single · 1) contourFamily L V W (torusBlockCenter L M c.site) =
        relativeLogAverageUnits (Pi.single · 1) contourFamily L V' W'
          (torusBlockCenter L M' c'.site) ∧
      relativeLogAverageUnits (Pi.single · 1) contourFamily L V W
          (torusBlockCenter L M (c.target (Pi.single · 1))) =
        relativeLogAverageUnits (Pi.single · 1) contourFamily L V' W'
          (torusBlockCenter L M' (c'.target (Pi.single · 1))) := by
  have key : ∀ (y : ι → ZMod (L * M)) (y' : ι → ZMod (L * M')),
      (∀ (v : ι → ℤ) (ν : ι), v ∈ (blockOffsets L : Finset (ι → ℤ)) →
        v + Pi.single ν 1 ∈ (blockOffsets L : Finset (ι → ℤ)) →
        V ⟨y + ZMod.torusCast (L * M) v, ν⟩ = V' ⟨y' + ZMod.torusCast (L * M') v, ν⟩ ∧
          W ⟨y + ZMod.torusCast (L * M) v, ν⟩ = W' ⟨y' + ZMod.torusCast (L * M') v, ν⟩) →
      relativeLogAverageUnits (Pi.single · 1) contourFamily L V W y =
        relativeLogAverageUnits (Pi.single · 1) contourFamily L V' W' y' := fun y y' h ↦ by
    refine contourAverage_congr fun m hm Γ hΓ ↦ ?_
    rw [pathHolonomy_eq_of_mem_contourFamily (fun v ν hv hv' ↦ (h v ν hv hv').1) hm hΓ,
      pathHolonomy_eq_of_mem_contourFamily (fun v ν hv hv' ↦ (h v ν hv hv').2) hm hΓ]
  have hmem : ∀ v : ι → ℤ, v ∈ (blockOffsets L : Finset (ι → ℤ)) → ∀ s : ℤ, 0 ≤ s → s ≤ L →
      Pi.single c.dir s + v ∈ 𝐁[L, c.dir] := by
    intro v hv s hs0 hsL ν'
    have h := mem_blockOffsets.1 hv ν'
    by_cases hν : ν' = c.dir
    · subst hν
      simp only [Pi.add_apply, Pi.single_eq_same]
      constructor <;> omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hν, zero_add, add_zero]
      constructor <;> omega
  have hmem0 : ∀ v : ι → ℤ, v ∈ (blockOffsets L : Finset (ι → ℤ)) → v ∈ 𝐁[L, c.dir] :=
    fun v hv ↦ by
      have := hmem v hv 0 le_rfl (Nat.cast_nonneg L)
      rwa [Pi.single_zero, zero_add] at this
  refine ⟨key _ _ fun v ν hv hv' ↦ hbox v ν (hmem0 v hv) (hmem0 _ hv'),
    key _ _ fun v ν hv hv' ↦ ?_⟩
  rw [torusBlockCenter_target_add_torusCast, torusBlockCenter_target_add_torusCast, ← hdir]
  have h1 := hmem v hv L (Nat.cast_nonneg L) le_rfl
  have h2 := hmem _ hv' L (Nat.cast_nonneg L) le_rfl
  rw [← add_assoc] at h2
  exact hbox _ ν h1 h2

end LatticeGauge
