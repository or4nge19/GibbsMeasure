/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.MagneticCube
public import GibbsMeasure.Model.ChamberDirac.TerminalTorus

/-! # A local mean bound on a chamber multiplier over a torus -/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- An aligned mean bound for a chamber multiplier on any partition of the photon sites
into embedded cubes. The partition origins may be chosen independently. -/
theorem sum_mul_sq_norm_le_chamberEnergy_of_cube_partition {X B : Type*} [AddCommGroup X]
    [DecidableEq X] [Fintype X] [DecidableEq B] (p : (Fin (n + 1) → ℤ) →+ X) (β : X → B)
    {ℓ : ℕ} (hβ : ∀ x, ∃ x₀, Injective (photonCubeSite p x₀ ℓ) ∧
      ({y | β y = β x} : Finset X) = photonCube p x₀ ℓ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {w : Fin (n + 2) → ℝ} (hw : ∀ i, 0 < w i)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) (τ : X × SignedPerm (Fin (n + 1)) → ℝ)
    {A T : ℝ} (hτ : ∀ x, 0 ≤ τ x) (hT : ∀ x, τ x ≤ T)
    (hmean : ∀ x, let S := ({y | β y = β x} : Finset X) ×ˢ
      (univ : Finset (SignedPerm (Fin (n + 1))))
      (∑ y ∈ S, τ y) ≤ A * S.card) :
    let C := 1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) +
      (internalGap w)⁻¹
    ∑ x, τ x * (∑ α, ‖f (x, α)‖ ^ 2) ≤ 2 * A * (∑ x, ∑ α, ‖f (x, α)‖ ^ 2) +
      2 * T * (C * ℓ ^ 2 * chamberEnergy p u w f) := by
  intro C
  have : NeZero ℓ := by
    obtain ⟨x₀, _, hE⟩ := hβ 0
    have hm : (0 : X) ∈ photonCube p x₀ ℓ := hE ▸ mem_filter.2 ⟨mem_univ _, rfl⟩
    obtain ⟨y, _, _⟩ := mem_image.1 hm
    exact ⟨Nat.ne_of_gt ((Nat.zero_le (y 0).val).trans_lt (y 0).isLt)⟩
  let blocks := univ.image β
  let E := fun e ↦ ({x | β x = e} : Finset X)
  let S := fun e ↦ E e ×ˢ (univ : Finset (SignedPerm (Fin (n + 1))))
  let F := fun x ↦ ∑ α, ‖f (x, α)‖ ^ 2
  have hpartition (g : X × SignedPerm (Fin (n + 1)) → ℝ) :
      ∑ e ∈ blocks, ∑ x ∈ S e, g x = ∑ x, g x := by
    simp only [S, sum_product, Fintype.sum_prod_type]
    exact sum_fiberwise_of_maps_to (fun x _ ↦ mem_image_of_mem β (mem_univ x)) _
  have hT0 : 0 ≤ T := (hτ (0, 1)).trans (hT _)
  have hC : 0 ≤ C := by
    have hgap := internalGap_pos (n := n) (fun i ↦ hw i.castSucc)
    have hmin := lt_min (hw (Fin.last (n + 1))) hgap
    dsimp [C]; positivity
  have per (e) (he : e ∈ blocks) : ∑ x ∈ S e, τ x * F x ≤
      2 * A * (∑ x ∈ S e, F x) + 2 * T * (C * ℓ ^ 2 * chamberEnergyOn p u w (E e) f) := by
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    obtain ⟨x₀, hi, hE⟩ := hβ x
    have hE' : E (β x) = photonCube p x₀ ℓ := hE
    have hS : 0 < (S (β x)).card :=
      card_pos.2 ⟨(x, 1), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, mem_univ _⟩⟩
    have h := sum_mul_sq_norm_le_chamberEnergyOn_photonCube p u hw x₀ hi f τ T
      (fun y _ ↦ hτ y) (fun y _ ↦ hT y)
    have hm := hmean x
    rw [← hE'] at h
    have hav : (∑ y ∈ S (β x), τ y) / (S (β x)).card ≤ A :=
      (div_le_iff₀ (Nat.cast_pos.2 hS)).2 hm
    exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hav (by norm_num : (0 : ℝ) ≤ 2))
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)) _)
  rw [← hpartition (fun y ↦ τ y * F y), ← hpartition F]
  calc
    _ ≤ ∑ e ∈ blocks, (2 * A * (∑ x ∈ S e, F x) +
        2 * T * (C * ℓ ^ 2 * chamberEnergyOn p u w (E e) f)) :=
      sum_le_sum per
    _ = 2 * A * (∑ e ∈ blocks, ∑ x ∈ S e, F x) +
        2 * T * (C * ℓ ^ 2 * ∑ e ∈ blocks, chamberEnergyOn p u w (E e) f) := by
      simp only [sum_add_distrib, mul_sum]
    _ ≤ _ := by
      gcongr
      exact sum_chamberEnergyOn_fiber_le p u (hw _).le β f

/-- The norm of a multiplier on a torus partitioned into cubes is bounded by its
mean square on each cube and its supremum times the magnetic gradient of the spinor. -/
theorem sum_mul_sq_norm_le_chamberEnergy_of_cube_mean {N ℓ : ℕ} [NeZero N]
    (hdvd : ℓ ∣ N) (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    {w : Fin (n + 2) → ℝ} (hw : ∀ i, 0 < w i)
    (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ)
    (τ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℝ)
    {A T : ℝ} (hτ : ∀ x, 0 ≤ τ x) (hT : ∀ x, τ x ≤ T)
    (hmean : ∀ x, let S := photonCube p x ℓ ×ˢ (univ : Finset (SignedPerm (Fin (n + 1))))
      (∑ y ∈ S, τ y) ≤ A * S.card) :
    let C := 1 / (8 * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1)))) +
      (internalGap w)⁻¹
    ∑ x, τ x * (∑ α, ‖f (x, α)‖ ^ 2) ≤ 2 * A * (∑ x, ∑ α, ‖f (x, α)‖ ^ 2) +
      2 * T * (C * ℓ ^ 2 * chamberEnergy p u w f) := by
  obtain ⟨M, rfl⟩ := hdvd
  have : NeZero ℓ := ⟨fun h ↦ NeZero.ne (ℓ * M) (by rw [h, zero_mul])⟩
  have : NeZero M := ⟨fun h ↦ NeZero.ne (ℓ * M) (by rw [h, mul_zero])⟩
  apply sum_mul_sq_norm_le_chamberEnergy_of_cube_partition p (torusBlockIndex ℓ M)
    (exists_photonCube_torusBlockIndex hp) u hw f τ hτ hT
  intro x
  obtain ⟨x₀, _, hE⟩ := exists_photonCube_torusBlockIndex (ℓ := ℓ) (J := M) hp x
  dsimp only
  rw [hE]
  exact hmean x₀

/-- On four cyclic sites, the two aligned blocks of length two can both have weight one
while a shifted block has weight two. -/
theorem exists_weight_aligned_pairs_lt_shifted :
    ∃ τ : ZMod 4 → ℕ, (∀ b : Fin 2, ∑ t : Fin 2, τ ((2 * b.val + t.val : ℕ) : ZMod 4) = 1) ∧
      ∑ t : Fin 2, τ ((1 + t.val : ℕ) : ZMod 4) = 2 := by
  refine ⟨fun z ↦ if z = 1 ∨ z = 2 then 1 else 0, ?_⟩
  decide

end AffineSignedPerm

/-- info: 'AffineSignedPerm.sum_mul_sq_norm_le_chamberEnergy_of_cube_mean'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_mul_sq_norm_le_chamberEnergy_of_cube_mean

/-- info: 'AffineSignedPerm.sum_mul_sq_norm_le_chamberEnergy_of_cube_partition'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_mul_sq_norm_le_chamberEnergy_of_cube_partition

/-- info: 'AffineSignedPerm.exists_weight_aligned_pairs_lt_shifted'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.exists_weight_aligned_pairs_lt_shifted
