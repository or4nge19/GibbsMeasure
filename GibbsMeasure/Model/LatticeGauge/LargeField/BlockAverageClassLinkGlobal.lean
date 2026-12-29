/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLink

/-!
# The links of the averages of a member of `IsBlockAverage` at a small field

`IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_plaquette`: if every finest plaquette is
within `a` of `1` and every finest link within `d L^j a`, every link of every level `i > K - j`
of the tower of a member is within `L^{K-i} d L^j a + c₁ L^{2(K-i)} a` of `1` (the statement
`IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near` with the whole torus in place of a
block).
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ} [NeZero L]

/-- **The links of the levels at a small field, for every member of `IsBlockAverage`**: there are
`c₀, c₁ ≥ 0`, chosen before the base torus, the depth, the field and the scale, such that for
`L ≥ 2`, every base torus with `M₀ ≤ L N` and `3 ≤ L N`, every depth `K`, `j ≤ K` and `a ≥ 0`
with `c₀ L^{2j} a ≤ 1`: if every finest plaquette is within `a` of `1` and every finest link
within `d L^j a`, then every link of every level `i ∈ (K - j, K]` has the average within
`L^{K-i} d L^j a + c₁ L^{2(K-i)} a` of `1` (the tower induction for links with the set of all
sites, `norm_finestAverage_sub_one_le_of_towerIndex_eq`). -/
theorem IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_plaquette (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ (N K : ℕ) [NeZero N], M₀ ≤ L * N → 3 ≤ L * N →
      ∀ (U : LevelField ι n L N K) (j : ℕ), j ≤ K →
      ∀ a : ℝ, 0 ≤ a → c₀ * ((L : ℝ) ^ (2 * j) * a) ≤ 1 →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ a) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖((U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          Fintype.card ι * (L : ℝ) ^ j * a) →
      ∀ i, K - j < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ‖((finestAverage L N i U l fun m (V : LevelField ι n L N (m + 1)) ↦
            𝓐 (towerSize L N m) V : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * a) +
            c₁ * ((L : ℝ) ^ (2 * (K - i)) * a) := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, HP⟩ :=
    h𝓐.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul hL
  obtain ⟨C, δ₀, hC, hδ₀, HL⟩ := h𝓐.exists_norm_sub_one_le_of_near
  refine ⟨3 * C₀ + 2 / ϖ₀ + 2 / δ₀, C, by positivity, hC,
    fun N K _ hM hN3 U j hjK a ha hc₀ hp hfine i hi hiK l ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (L : ℝ) ^ (2 * j) * a := ⟨_, rfl⟩
  rw [← hε] at hc₀
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have e3 : (3 * C₀ + 2 / ϖ₀ + 2 / δ₀) * ε = 3 * (C₀ * ε) + 2 * ε / ϖ₀ + 2 * ε / δ₀ := by ring
  rw [e3] at hc₀
  have t1 : 0 ≤ C₀ * ε := mul_nonneg hC₀ hε0
  have t2 : 0 ≤ 2 * ε / ϖ₀ := div_nonneg (by positivity) hϖ₀.le
  have t3 : 0 ≤ 2 * ε / δ₀ := div_nonneg (by positivity) hδ₀.le
  have h1 : C₀ * ε ≤ 1 / 3 := by linarith
  have h2 : 2 * ε ≤ ϖ₀ := by
    have h : 2 * ε / ϖ₀ ≤ 1 := by linarith
    rwa [div_le_one hϖ₀] at h
  have h3 : 2 * ε ≤ δ₀ := by
    have h : 2 * ε / δ₀ ≤ 1 := by linarith
    rwa [div_le_one hδ₀] at h
  have hpow : ∀ m, m ≤ j → (L : ℝ) ^ (2 * m) * a ≤ ε := fun m hm ↦ by
    rw [hε]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha
  have hside : ∀ i', 1 ≤ i' → M₀ ≤ towerSize L N i' ∧ 3 ≤ towerSize L N i' := fun i' hi' ↦
    ⟨le_towerSize_of_le (i₀ := 1) hM hi', le_towerSize_of_le (i₀ := 1) hN3 hi'⟩
  -- the plaquettes of the levels above `K - j`
  have hplaq : ∀ i', K - j < i' → i' < K →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (i' + 1))) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ finestAverage L N (i' + 1) U l
            fun m (V : LevelField ι n L N (m + 1)) ↦ 𝓐 (towerSize L N m) V) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          2 * ((L : ℝ) ^ (2 * (K - (i' + 1))) * a) := by
    intro i' hi' hi'K p
    have hα := hpow (K - (i' + 1)) (by omega)
    have hα0 : 0 ≤ (L : ℝ) ^ (2 * (K - (i' + 1))) * a := by positivity
    have hq' : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∀ x ∈ q.corners (Pi.single · 1),
          towerIndex L N K (i' + 1) x ∈ p.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤
          (L : ℝ) ^ (2 * (K - (i' + 1))) * a / (L : ℝ) ^ (2 * (K - (i' + 1))) := fun q _ ↦ by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hL0)]
      exact hp q
    have key := HP N K (i' + 1) hi'K (hside (i' + 1) (by omega)).1 (hside (i' + 1) (by omega)).2
      U _ hα0 ((mul_le_mul_of_nonneg_left hα hC₀).trans h1) (by linarith) p hq'
    exact key.1.trans key.2
  refine norm_finestAverage_sub_one_le_of_towerIndex_eq
    (fun m (V : LevelField ι n L N (m + 1)) ↦ 𝓐 (towerSize L N m) V) (C := C) (δ₀ := δ₀)
    (t := K - j) (i₀ := K - j + 1) (Nat.le_succ _)
    (fun m hm _ c' W δ b hδ0 hδ hW hlk ↦ HL (towerSize L N m) (hside m (by omega)).1
      (hside m (by omega)).2 W c' δ b hδ0 hδ hW hlk)
    U Set.univ
    (b := fun i ↦ (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * a) +
      C * ((L : ℝ) ^ (2 * (K - i)) * a))
    (δ := fun i ↦ 2 * ((L : ℝ) ^ (2 * (K - i)) * a))
    (fun i' hi' hi'K ↦ ⟨?_, ?_⟩) (fun l' _ _ ↦ (hfine l').trans ?_)
    (fun i' hi' hi'K _ _ p _ ↦ hplaq i' (by omega) hi'K p) (fun i' hi' hi'K ↦ ?_)
    (by omega) hiK l (Set.mem_univ _) (Set.mem_univ _)
  · positivity
  · have := hpow (K - (i' + 1)) (by omega)
    linarith
  · have hCa : 0 ≤ C * a := mul_nonneg hC ha
    simp only [Nat.sub_self, pow_zero, one_mul, mul_zero]
    linarith
  · have e1 : (L : ℝ) ^ (K - i') = L * (L : ℝ) ^ (K - (i' + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have e2 : (L : ℝ) ^ (2 * (K - i')) = (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * (K - (i' + 1))) := by
      rw [← pow_add]
      congr 1
      omega
    have hX0 : 0 ≤ (L : ℝ) ^ (2 * (K - (i' + 1))) * a := by positivity
    have hq : (2 : ℝ) + L ≤ (L : ℝ) ^ 2 := by nlinarith
    rw [e1, e2]
    nlinarith [mul_nonneg (mul_nonneg hC hX0) (sub_nonneg.2 hq)]

end LatticeGauge

/-- info:
'LatticeGauge.IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_plaquette' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_plaquette
