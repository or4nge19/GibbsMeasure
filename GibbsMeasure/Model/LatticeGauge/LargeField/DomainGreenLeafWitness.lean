/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainGreenLeaf
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorusJoint

/-!
# A joint curved witness of the domain Green premises on the leaf's torus

`eventuallyChosenAt_exists_domainGreen_premises_witness`: the premises of the readings of
`DomainGreenLeaf` and `DomainGreenLeafEndpoint` hold together at a box with a plaquette of holonomy
`-1` outside it, at every level read at depth `1`.
-/

@[expose] public section

open Finset Filter
open scoped ComplexOrder

namespace LatticeGauge

open LargeField Multiscale

open scoped Matrix.Norms.L2Operator in
/-- **The premises of the domain Green bounds on the leaf's torus hold together at a curved
field**: far enough along the order with the class constant, at every `p` read at depth `1`
(`volumeFloor L y + 1 ≤ p`), the block of the origin as `Ω 1`, the box `S` of half-width
`L^{r'₁} + 1`, the field equal to `-1` on the links transverse to `μ₀` based on a hyperplane
outside `S`, `ϱ = R₁ = L^{r'₁}` and `α = 0` satisfy the premises of
`exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_of_volumeFloor` at `k = 1`.
The box fits because the order gives `L ≥ 2` and `r'₁ ≤ m'`.

Exercises: (iii) `S ≠ univ` and a plaquette of holonomy `-1` (stated); (i) premise satisfiability
for the rest. -/
theorem eventuallyChosenAt_exists_domainGreen_premises_witness {ι : Type*} [Fintype ι]
    [LinearOrder ι] {A : Type*} [CStarAlgebra A] {μ₀ ν₀ : ι} (hν₀ : ν₀ ≠ μ₀) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L] (p : ℕ) (y : ℝ),
      𝔭.volumeFloor L y + 1 ≤ p →
      ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 p))) (o : List ι) (ϱ : ℝ)
        (F : (ι → ℤ) → Finset (List (ι × Bool)))
        (U : LatticeLink (ι → ZMod (towerSize L 2 p)) ι → unitary A)
        (S : Finset (ι → ZMod (towerSize L 2 p))) (α : ℝ),
        IsMultiscaleGeometry L 1 Ω ∧ o.Nodup ∧ (∀ ν, ν ∈ o) ∧ (L : ℝ) ^ 𝔭.r₁' ≤ ϱ ∧
        (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
          ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
            (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) ∧
        IsContourChoice F ∧ Ω 1 ⊆ S ∧
        (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
          (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) ∧
        0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ εᵥ ∧
        (∀ q ∈ (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L 2 p)) ι ↦
            ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
              l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
          ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A) - 1‖ ≤
            α / layerScale L 1 Ω q.site ^ 2) ∧
        S ≠ univ ∧ ∃ q, plaquetteHolonomy (Pi.single · 1) U q = -1 := by
  have h2 : EventuallyChosenAt fun L _ _ _ ↦ 2 ≤ L :=
    (eventuallyChosenAt_rBary_εBary_iff (P := fun L _ _ ↦ 2 ≤ L)).2
      (by
        filter_upwards [eventually_ge_atTop 2] with L hL _
        exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ hL)
  refine (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and h2).mono fun L 𝔭 εᵥ _ hc ↦ ?_
  intro _ p y hfl
  have hL2 : 2 ≤ L := hc.2
  have hr7 : 𝔭.m₁' + 7 ≤ 𝔭.r₁' := hc.1.2.2.1
  have hrm : 𝔭.r₁' ≤ 𝔭.m' := hc.1.2.2.2.1
  have hε : 0 < εᵥ := hc.1.2.2.2.2
  have hp := 𝔭.add_le_of_volumeFloor_add_le hfl
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = L ^ 𝔭.r₁' + 1 := ⟨_, rfl⟩
  have hL0 : 0 < L := by omega
  have hP : L ≤ L ^ 𝔭.r₁' := Nat.le_self_pow (by omega) L
  have hn : 2 * r + 3 * L ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    have h1 : L ^ (𝔭.r₁' + 2) ≤ L ^ p := Nat.pow_le_pow_right hL0 (by omega)
    have h3 : L ^ 𝔭.r₁' * 4 ≤ L ^ 𝔭.r₁' * (L * L) :=
      Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul hL2 hL2; omega)
    have h4 : L ^ (𝔭.r₁' + 2) = L ^ 𝔭.r₁' * (L * L) := by ring
    omega
  have hdvd : L ∣ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (dvd_pow_self L (by omega)) 2
  let x₀ : ι → ZMod (towerSize L 2 p) :=
    Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L 2 p))
  let S : Finset (ι → ZMod (towerSize L 2 p)) :=
    univ.filter fun x ↦ ∀ μ, (x μ + (r : ZMod (towerSize L 2 p))).val < 2 * r + 2 * L
  let W : LatticeLink (ι → ZMod (towerSize L 2 p)) ι → unitary A := fun l ↦
    if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1
  let Ω : ℕ → Finset (ι → ZMod (towerSize L 2 p)) := fun j ↦
    if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
  have hv1 : (1 : ZMod (towerSize L 2 p)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h1n : (1 : ZMod (towerSize L 2 p)) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [hv1, ZMod.val_zero] at h'
    exact one_ne_zero h'
  have hx₀ : x₀ μ₀ + 1 = ((r + 2 * L : ℕ) : ZMod (towerSize L 2 p)) := by
    change (Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L 2 p)) :
      ι → ZMod (towerSize L 2 p)) μ₀ + 1 = _
    rw [Pi.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  have hS : ∀ z ∈ S, z μ₀ ≠ x₀ μ₀ + 1 := fun z hz hzμ ↦ by
    have h' := (mem_filter.1 hz).2 μ₀
    rw [hzμ, hx₀, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at h'
    omega
  have hΩS : Ω 1 ⊆ S := fun y hy ↦ by
    have hy0 : blockCorner L 1 y = 0 := by simpa [Ω] using hy
    refine mem_filter.2 ⟨mem_univ _, fun μ ↦ ?_⟩
    have hyv := val_lt_of_blockCorner_one_eq_zero hL0 hy0 μ
    have hvr : ((r : ℕ) : ZMod (towerSize L 2 p)).val = r := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_add, hvr, Nat.mod_eq_of_lt (by omega)]
    omega
  have hϱr : (L : ℝ) ^ 𝔭.r₁' < r := by
    rw [hr]
    push_cast
    linarith
  have hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, (L : ℝ) ^ 𝔭.r₁' < ((SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ) :=
    fun x hx y hy ↦ by
      have hy0 : blockCorner L 1 y = 0 := by simpa [Ω] using hy
      have h := lt_torusDist_of_not_forall_val_add_lt hL0 hn
        (fun h ↦ hx (mem_filter.2 ⟨mem_univ _, h⟩)) hy0
      rw [torusDist_eq_dist] at h
      exact hϱr.trans h
  have hP1 : ∀ q ∈ (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L 2 p)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      plaquetteHolonomy (Pi.single · 1) W q = 1 := fun q hq ↦
    plaquetteHolonomy_eq_one_of_forall_mem_pathLinks q fun l hl ↦
      hyperplaneField_eq_one_of_mem x₀ μ₀ hS l ((mem_filter.1 hq).2 l hl)
  have hplaq : ∃ q, plaquetteHolonomy (Pi.single · 1) W q = -1 := by
    rcases lt_or_gt_of_ne hν₀ with h | h
    · exact ⟨⟨x₀, ν₀, μ₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
    · exact ⟨⟨x₀, μ₀, ν₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
  have hSne : S ≠ univ := fun h ↦ hS (x₀ + Pi.single μ₀ 1) (by rw [h]; exact mem_univ _)
    (by simp)
  refine ⟨Ω, (univ : Finset ι).toList, (L : ℝ) ^ 𝔭.r₁', contourFamily, W, S, 0,
    isMultiscaleGeometry_blockOfOrigin (by omega) hdvd, nodup_toList _,
    fun μ ↦ mem_toList.2 (mem_univ μ), le_rfl, fun j hj hj1 ↦ absurd hj1 (by omega),
    isContourChoice_contourFamily, hΩS, hsepS, le_rfl, by rw [mul_zero]; exact hε.le,
    fun q hq ↦ ?_, hSne, hplaq⟩
  rw [hP1 q hq, OneMemClass.coe_one, sub_self, norm_zero]
  exact div_nonneg le_rfl (sq_nonneg _)

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_domainGreen_premises_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_domainGreen_premises_witness
