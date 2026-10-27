/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.Regions
public import GibbsMeasure.Model.LatticeGauge.LargeField.CellTower

/-!
# The box of the large-field operation and its collar

T. Bałaban, CMP 122 (1989) 175, (1.73): the domain `Λ = (Ω_{k₀+1}^{-4})ᶜ ∩ Z` on which the
operation `𝐑` integrates out all the field variables, obtained by adding one layer of `M`-cubes to
`Z″_k`; `Z` is a union of components of the large-field region satisfying conditions (i)–(ii)
(p. 177). On the `M`-cubes (the cells `ι → ZMod N` of the level), with `Ωᶜ` the cells of the
large-field set of level `k₀ + 1`,

* `largeFieldBox Ωc Z = Ωc^{∼4} ∩ Z` (`Ω^{-4} = ((Ωᶜ)^{∼4})ᶜ`, the carrier's `cubeNbhd`);
* `healedDomain Ω Z = Ω ∪ Z`, the small-field domain after `𝐑` has acted on `Z` (companion
  account [CA], `Λ_j(ℓ) = Λ_j^𝐓 ∪ ⋃_a X_a` with the healed islands `X_a`); this is the domain
  `Ω′_k` of the regularity test (1.75), which CMP 122 does not define (research note RS11
  `solution.md` §2.5).

**The collar premise** (RS11 Lemma 2.4, the incidence `coreCone_subset_guard` needs): if `Z` is a
union of components of the large-field set `Ωᶜ` (`IsComponentUnion`), every cell touching `Z` lies
in `Ω ∪ Z` (`cubeNbhd_one_subset_healedDomain`), so the one-layer collar of the box lies in the
healed domain (`cubeNbhd_one_largeFieldBox_subset_healedDomain`); on the fine torus, every site
within `r ≤ ℓ` of a site of the box (cubes of side `ℓ`) lies in a cube of the healed domain
(`cubeIndex_mem_healedDomain_of_mem_cubeNbhd`, via `cubeIndex_image_cubeNbhd_subset`).
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

variable {ι : Type*} {N : ℕ}

/-- **The box of the large-field operation** (CMP 122 (1989) 175, (1.73)):
`Λ = (Ω^{-4})ᶜ ∩ Z = (Ωᶜ)^{∼4} ∩ Z`, the cells of `Z` within four layers of the large-field set
`Ωᶜ` of level `k₀ + 1`. -/
def largeFieldBox (Ωc Z : Set (ι → ZMod N)) : Set (ι → ZMod N) :=
  cubeNbhd 4 Ωc ∩ Z

/-- **The healed domain** `Ω′ = Ω ∪ Z`: the small-field domain after the large-field operation has
acted on `Z` (the domain of the regularity test of CMP 122 (1989) 175, (1.75)). -/
def healedDomain (Ω Z : Set (ι → ZMod N)) : Set (ι → ZMod N) :=
  Ω ∪ Z

/-- **`Z` is a union of components of the large-field set `Ωᶜ`**: it lies in `Ωᶜ`, and every
cell of `Ωᶜ` touching a cell of `Z` is in `Z`. -/
def IsComponentUnion (Ω Z : Set (ι → ZMod N)) : Prop :=
  Z ⊆ Ωᶜ ∧ ∀ z ∈ Z, ∀ c ∉ Ω, CellsTouch z c → c ∈ Z

theorem largeFieldBox_subset (Ωc Z : Set (ι → ZMod N)) : largeFieldBox Ωc Z ⊆ Z :=
  inter_subset_right

/-- A cell within one layer of a cell touches it. -/
theorem cellsTouch_of_mem_cubeNbhd_one {c z : ι → ZMod N} {t : ι → ℤ}
    (ht : ∀ i, |t i| ≤ ((1 : ℕ) : ℤ)) (hz : c + (fun i ↦ (t i : ZMod N)) = z) :
    CellsTouch z c := by
  intro ν
  have hν : |t ν| ≤ 1 := by simpa using ht ν
  have h : c ν - z ν = -((t ν : ℤ) : ZMod N) := by
    rw [← hz]
    simp
  rw [h]
  rcases abs_le.1 hν with ⟨h1, h2⟩
  interval_cases (t ν) <;> simp

/-- **The collar of a union of components lies in the healed domain**: every cell touching `Z`
is in `Ω ∪ Z`. -/
theorem cubeNbhd_one_subset_healedDomain {Ω Z : Set (ι → ZMod N)} (hZ : IsComponentUnion Ω Z) :
    cubeNbhd 1 Z ⊆ healedDomain Ω Z := by
  rintro c ⟨t, ht, hcZ⟩
  by_cases hc : c ∈ Ω
  · exact Or.inl hc
  · exact Or.inr (hZ.2 _ hcZ c hc (cellsTouch_of_mem_cubeNbhd_one ht rfl))

/-- **The collar premise** (RS11 Lemma 2.4 for the box (1.73)): the one-layer collar of the box
lies in the healed domain. -/
theorem cubeNbhd_one_largeFieldBox_subset_healedDomain {Ωc Ω Z : Set (ι → ZMod N)}
    (hZ : IsComponentUnion Ω Z) : cubeNbhd 1 (largeFieldBox Ωc Z) ⊆ healedDomain Ω Z :=
  (cubeNbhd_mono 1 (largeFieldBox_subset Ωc Z)).trans (cubeNbhd_one_subset_healedDomain hZ)

/-- **The collar premise on the fine torus**: for cubes of side `ℓ` and `r ≤ ℓ`, every fine site
within sup distance `r` of a site of the box lies in a cube of the healed domain. -/
theorem cubeIndex_mem_healedDomain_of_mem_cubeNbhd {m ℓ : ℕ} [NeZero m] (hℓ : 0 < ℓ)
    (hm : m = ℓ * N) {r : ℕ} (hr : r ≤ ℓ) {Ωc Ω Z : Set (ι → ZMod N)} (hZ : IsComponentUnion Ω Z)
    {x : ι → ZMod m} (hx : x ∈ cubeNbhd r (cubeIndex ℓ N ⁻¹' largeFieldBox Ωc Z)) :
    cubeIndex ℓ N x ∈ healedDomain Ω Z := by
  have h := cubeIndex_image_cubeNbhd_subset hℓ hm r (cubeIndex ℓ N ⁻¹' largeFieldBox Ωc Z)
    (mem_image_of_mem _ hx)
  have hle : (r + ℓ - 1) / ℓ ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hℓ]
    omega
  have h' := cubeNbhd_mono_left hle _ h
  refine cubeNbhd_one_largeFieldBox_subset_healedDomain hZ
    (cubeNbhd_mono 1 (image_preimage_subset _ _) h')

end LatticeGauge.LargeField
