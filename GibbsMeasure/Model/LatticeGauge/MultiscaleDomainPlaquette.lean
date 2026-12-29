/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineEnergyCompare
public import GibbsMeasure.Model.LatticeGauge.BackgroundQuarticHessian

/-!
# The plaquettes of a domain near the bonds of the levels

For nested domains `Ω j` separated by `ϱ L^j` and a domain `S ⊇ Ω₁` separated from `Ω₁` by `ϱ`,
the sites within `ϱ L^{j(z) - 1}` of a site `z` of positive layer lie in `S`. So the plaquettes
near a bond of a positive level are plaquettes of `S` (all their links meet `S`), and the bound
`ε ℓ(p)⁻²` on the plaquettes of `S` alone (T. Bałaban, CMP 99 (1985), 389, (3.35) on `Ω₀ = S`)
bounds them at the scale of the bond.

* `mem_of_torusDist_le_of_one_le_layer`, `forall_mem_pathLinks_squareWord_of_torusDist_le`,
  `mem_filter_of_torusDist_le_of_le_layer`: the plaquettes near a site of positive layer;
* `norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_mem`: the plaquette bound near a bond;
* `norm_plaquetteHolonomy_sub_one_le_of_near_of_mem`: the premise of
  `norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_near` from the plaquettes of `S`;
* `levelLineSum_zero_congr`: the line sums of level `0` do not read the field.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- **The sites near a site of positive layer lie in `S`**: for nested domains separated by
`ϱ L^j` and `S ⊇ Ω₁` separated from `Ω₁` by `ϱ`, every site within `ϱ L^{j(z) - 1}` of a site
`z` of layer `j(z) ≥ 1` lies in `S`. -/
theorem mem_of_torusDist_le_of_one_le_layer (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (hSsep : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {z : ι → ZMod n} (hz : 1 ≤ layer k Ω z) {x : ι → ZMod n}
    (hx : torusDist z x ≤ ϱ * (L : ℝ) ^ (layer k Ω z - 1)) : x ∈ S := by
  rcases Nat.lt_or_ge 1 (layer k Ω z) with h2 | h1
  · have hlay := sub_one_le_layer_of_torusDist_le hΩ hsep hx
    exact hS (mem_of_le_layer hΩ le_rfl (by omega))
  · have hz1 : z ∈ Ω 1 := mem_of_le_layer hΩ le_rfl hz
    by_contra hxS
    have h3 := hSsep x hxS z hz1
    have h4 := dist_le_torusDist x z
    rw [torusDist_comm] at h4
    rw [show layer k Ω z - 1 = 0 by omega, pow_zero, mul_one] at hx
    linarith

/-- **The plaquettes near a site of positive layer are plaquettes of `S`**: under the hypotheses
of `mem_of_torusDist_le_of_one_le_layer`, every link of a plaquette based within
`ϱ L^{j(z) - 1} - 1` of `z` has its base site in `S`. -/
theorem forall_mem_pathLinks_squareWord_of_torusDist_le
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (hSsep : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {z : ι → ZMod n} (hz : 1 ≤ layer k Ω z) (p : LatticePlaquette (ι → ZMod n) ι)
    (hp : torusDist z p.site + 1 ≤ ϱ * (L : ℝ) ^ (layer k Ω z - 1)) :
    ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
      l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S := by
  intro l hl
  refine Or.inl (mem_of_torusDist_le_of_one_le_layer hΩ hsep hS hSsep hz ?_)
  have h1 : torusDist p.site l.site ≤ 1 := by
    rcases site_eq_or_of_mem_pathLinks_squareWord _ p hl with h | h | h <;> rw [h]
    · rw [torusDist_self]
      exact zero_le_one
    · exact torusDist_add_single_le p.site p.dir1
    · exact torusDist_add_single_le p.site p.dir2
  linarith [torusDist_triangle z p.site l.site]

/-- **The plaquettes near a bond of a positive level are small at its scale, from the plaquettes
of `S` alone**: under the hypotheses of `mem_of_torusDist_le_of_one_le_layer` with
`ϱ ≥ (R + 2) L`, if every plaquette of `S` is within `ε₁ ℓ(p)⁻²` of `1`, every plaquette based
within `R L^j` of the corner of a bond of the level `j ≥ 1` is within `L² ε₁ L^{-2j}` of `1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_mem {A : Type*} [CStarAlgebra A]
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R) (hϱ : (R + 2) * L ≤ ϱ)
    {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (hSsep : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hU : ∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2)
    {T : Finset (ι → ZMod n)} {j : ℕ} (hj1 : 1 ≤ j) {y : ι → ZMod n} {μ : ι}
    (hb : IsLevelBond T L k Ω j y μ)
    (p : LatticePlaquette (ι → ZMod n) ι) (hp : torusDist p.site y ≤ R * (L : ℝ) ^ j) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      (L : ℝ) ^ 2 * ε₁ / ((L : ℝ) ^ j) ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨z, hz, hzy⟩ : ∃ z, layer k Ω z = j ∧ torusDist z y ≤ (L : ℝ) ^ j := by
    rcases hb.2.2.2.1 with h | h
    · exact ⟨y, h, by rw [torusDist_self]; positivity⟩
    · refine ⟨_, h, ?_⟩
      have h2 := Abelian.torusDist_add_nsmul_single_le y (L ^ j) μ
      rw [Nat.cast_pow] at h2
      exact h2
  have h1 : torusDist z p.site ≤ (R + 1) * (L : ℝ) ^ j := by
    have h3 := torusDist_triangle z y p.site
    rw [torusDist_comm y p.site] at h3
    linarith
  have h2 : (L : ℝ) ^ j ≤ L * (L : ℝ) ^ (j - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ hL1
  have hp' : torusDist z p.site + 1 ≤ ϱ * (L : ℝ) ^ (layer k Ω z - 1) := by
    rw [hz]
    calc torusDist z p.site + 1 ≤ (R + 2) * (L : ℝ) ^ j := by linarith
      _ ≤ (R + 2) * (L * (L : ℝ) ^ (j - 1)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (R + 2) * L * (L : ℝ) ^ (j - 1) := by ring
      _ ≤ ϱ * (L : ℝ) ^ (j - 1) := mul_le_mul_of_nonneg_right hϱ (by positivity)
  have hzp : torusDist z p.site ≤ ϱ * (L : ℝ) ^ (layer k Ω z - 1) := by linarith
  have hlay := sub_one_le_layer_of_torusDist_le hΩ hsep hzp
  rw [hz] at hlay
  have hℓ : (L : ℝ) ^ j ≤ L * layerScale L k Ω p.site := by
    rw [layerScale, ← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  have hℓ0 : 0 < layerScale L k Ω p.site := layerScale_pos (by omega) p.site
  have h3 : ((L : ℝ) ^ j) ^ 2 ≤ (L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hℓ 2
  refine (hU p (mem_filter.2 ⟨mem_univ _, forall_mem_pathLinks_squareWord_of_torusDist_le hΩ hsep
    hS hSsep (by omega) p hp'⟩)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ε₁ * ((L : ℝ) ^ j) ^ 2 ≤ ε₁ * ((L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hε₁
    _ = (L : ℝ) ^ 2 * ε₁ * layerScale L k Ω p.site ^ 2 := by ring

/-- **The line sums of level `0` do not read the field**: `Q_0(U) v (y, μ) = Q_0(U') v (y, μ)`
(the blocks of side `1` are the sites and the lines have length `1`). -/
theorem levelLineSum_zero_congr {κ : Type*} [Fintype κ] (o : List ι) (L : ℕ)
    (U U' : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L 0 U v y μ = levelLineSum o L 0 U' v y μ := by
  have hb : ∀ (V : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (x : ι → ZMod n),
      blockTransport o L 0 V x = 1 := by
    intro V x
    have h0 : (fun ν ↦ (((x ν - blockCorner L 0 x ν).val : ℕ) : ℤ)) = 0 := by
      funext ν
      simp [blockCorner]
    rw [blockTransport, h0, axialWord_zero]
    rfl
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t ht ↦ ?_
  have ht0 : t = 0 := by simpa using ht
  subst ht0
  rw [hb U, hb U']
  rfl

/-- **The plaquettes near a site of large layer are plaquettes of `S`**: under the hypotheses of
`mem_of_torusDist_le_of_one_le_layer` with `ϱ ≥ (r + 1) L`, every plaquette based within `r L^m`
of a site `x₀` of layer at least `m ≥ 1` has all its links meeting `S`. -/
theorem mem_filter_of_torusDist_le_of_le_layer (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hL : 1 ≤ L) {r : ℝ} (hr : 0 ≤ r) (hϱ : (r + 1) * L ≤ ϱ)
    {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (hSsep : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {x₀ : ι → ZMod n} {m : ℕ} (hm : 1 ≤ m) (hmx : m ≤ layer k Ω x₀)
    (p : LatticePlaquette (ι → ZMod n) ι) (hp : torusDist x₀ p.site ≤ r * (L : ℝ) ^ m) :
    p ∈ univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : (L : ℝ) ^ m ≤ (L : ℝ) ^ layer k Ω x₀ := pow_le_pow_right₀ hL1 hmx
  have h2 : (1 : ℝ) ≤ (L : ℝ) ^ layer k Ω x₀ := one_le_pow₀ hL1
  have h3 : (L : ℝ) ^ layer k Ω x₀ = L * (L : ℝ) ^ (layer k Ω x₀ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ layer k Ω x₀)]
  have h4 := mul_le_mul_of_nonneg_left h1 hr
  refine mem_filter.2 ⟨mem_univ _, forall_mem_pathLinks_squareWord_of_torusDist_le hΩ hsep hS
    hSsep (z := x₀) (by omega) p ?_⟩
  calc torusDist x₀ p.site + 1 ≤ (r + 1) * (L : ℝ) ^ layer k Ω x₀ := by linarith
    _ = (r + 1) * L * (L : ℝ) ^ (layer k Ω x₀ - 1) := by rw [h3]; ring
    _ ≤ ϱ * (L : ℝ) ^ (layer k Ω x₀ - 1) := mul_le_mul_of_nonneg_right hϱ (by positivity)

/-- **(3.35) on the plaquettes of `S` gives it near the sites of positive layer**: under the
hypotheses of `mem_of_torusDist_le_of_one_le_layer` with `ϱ ≥ (r + 1) L`, a bound on the
plaquettes of `S` holds at every plaquette based within `r ℓ(y)` of a site `y` of positive layer
(the plaquette premise of `norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_near`). -/
theorem norm_plaquetteHolonomy_sub_one_le_of_near_of_mem {A : Type*} [CStarAlgebra A]
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hL : 1 ≤ L) {r : ℝ} (hr : 0 ≤ r) (hϱ : (r + 1) * L ≤ ϱ)
    {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (hSsep : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {ε₁ : ℝ}
    (hU : ∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2)
    (p : LatticePlaquette (ι → ZMod n) ι)
    (hp : ∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ r * layerScale L k Ω y) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      ε₁ / layerScale L k Ω p.site ^ 2 := by
  obtain ⟨y, hy, hpy⟩ := hp
  refine hU p (mem_filter_of_torusDist_le_of_le_layer hΩ hsep hL hr hϱ hS hSsep (x₀ := y)
    (m := layer k Ω y) hy le_rfl p ?_)
  rw [torusDist_comm]
  exact hpy

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mem_of_torusDist_le_of_one_le_layer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mem_of_torusDist_le_of_one_le_layer

/-- info:
'LatticeGauge.Multiscale.forall_mem_pathLinks_squareWord_of_torusDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.forall_mem_pathLinks_squareWord_of_torusDist_le

/-- info:
'LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_mem

/-- info:
'LatticeGauge.Multiscale.levelLineSum_zero_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.levelLineSum_zero_congr

/-- info:
'LatticeGauge.Multiscale.mem_filter_of_torusDist_le_of_le_layer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mem_filter_of_torusDist_le_of_le_layer

/-- info:
'LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_near_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_near_of_mem
