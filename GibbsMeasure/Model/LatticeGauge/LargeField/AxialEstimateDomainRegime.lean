/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainClass

/-!
# The axial-gauge estimate below a threshold fixed before the volume

T. Bałaban, CMP 99 (1985), 75, Lemma 1 and (1.65), with the regime conditions of
`exists_norm_finestAverage_sub_le_of_mem_domainRegularSet` discharged at the order of constants
of the leaf's frame: a plaquette threshold `α₀ > 0` chosen after `L`, `ι`, `n` and before `N`,
`K` and the domains, and the separation `ϱ ≥ (d + 1) L` from `⌈ϱ₀⌉₊ + 4 + 2 d L ≤ L^r`.

* `exists_threshold_norm_finestAverage_sub_le`: the estimate at every threshold `α ≤ α₀`.
* `exists_threshold_norm_finestAverage_sub_le_truncatedDomains`: the same at the leaf's tower.
* `exists_threshold_norm_finestAverage_sub_lt`: (1.65) with the strict inequality.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **A positive threshold for the plaquette regime**: for `C₀ ≥ 0`, `ϖ₀ > 0` and `c ≥ 0` there is
`α₀ > 0` with `C₀ α ≤ 1/3`, `2 α ≤ ϖ₀` and `c (2 α) < 2` whenever `0 ≤ α ≤ α₀`. -/
theorem exists_pos_forall_le_regime_constants (C₀ ϖ₀ c : ℝ) (hC₀ : 0 ≤ C₀) (hϖ₀ : 0 < ϖ₀)
    (hc : 0 ≤ c) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
      C₀ * α ≤ 1 / 3 ∧ 2 * α ≤ ϖ₀ ∧ c * (2 * α) < 2 := by
  have h1 : (0 : ℝ) < 3 * (C₀ + 1) := by linarith
  have h3 : (0 : ℝ) < 2 * (c + 1) := by linarith
  refine ⟨min (min (1 / (3 * (C₀ + 1))) (ϖ₀ / 2)) (1 / (2 * (c + 1))),
    lt_min (lt_min (div_pos one_pos h1) (half_pos hϖ₀)) (div_pos one_pos h3),
    fun α hα hαα₀ ↦ ?_⟩
  have ha1 : α ≤ 1 / (3 * (C₀ + 1)) := hαα₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha2 : α ≤ ϖ₀ / 2 := hαα₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha3 : α ≤ 1 / (2 * (c + 1)) := hαα₀.trans (min_le_right _ _)
  rw [le_div_iff₀ h1] at ha1
  rw [le_div_iff₀ h3] at ha3
  exact ⟨by nlinarith, by linarith, by nlinarith⟩

/-- **The separation of the leaf's tower**: `⌈ϱ₀⌉₊ + 4 + 2 d L ≤ L^r` and `1 ≤ L^m` give
`ϱ₀ ≤ L^r L^m` and `(d + 1) L ≤ L^r L^m`, for `d ≥ 1`. -/
theorem le_cast_pow_mul_pow_of_ceil_add_le {L r m d : ℕ} {ϱ₀ : ℝ} (hd : 0 < d)
    (hm : 1 ≤ L ^ m) (hr : ⌈ϱ₀⌉₊ + 4 + 2 * d * L ≤ L ^ r) :
    ϱ₀ ≤ ((L ^ r * L ^ m : ℕ) : ℝ) ∧ ((d : ℝ) + 1) * L ≤ ((L ^ r * L ^ m : ℕ) : ℝ) := by
  have h1 : ⌈ϱ₀⌉₊ + 4 + 2 * d * L ≤ L ^ r * L ^ m :=
    hr.trans ((le_of_eq (mul_one _).symm).trans (Nat.mul_le_mul le_rfl hm))
  have h2 : ((⌈ϱ₀⌉₊ : ℕ) : ℝ) + 4 + 2 * (d : ℝ) * L ≤ ((L ^ r * L ^ m : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : ϱ₀ ≤ ((⌈ϱ₀⌉₊ : ℕ) : ℝ) := Nat.le_ceil ϱ₀
  have h4 : (0 : ℝ) ≤ ((⌈ϱ₀⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h5 : ((d : ℝ) + 1) * L ≤ 2 * (d : ℝ) * L := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **The axial-gauge estimate on the regularity class below a threshold fixed before the volume**
(T. Bałaban, CMP 99 (1985), 75, Lemma 1 and (1.65); CMP 98 (1985), 17, Proposition 2): there is
`α₀ > 0`, fixed before `N`, `K` and the domains, such that for `N ≥ 3`, `ϱ ≥ (d + 1) L` and every
threshold `α ≤ α₀` the averages of two fields of the class on the slice, with mixed data within
`a₁`, are within `(1 + L + d L) a₁ + 256 (d + 1)³ L³ 2α / (1 - L⁻²)` on the links meeting the
chain domain. -/
theorem exists_threshold_norm_finestAverage_sub_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), 3 ≤ N →
      IsDomainSequence L N K M ϱ Ω → ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ →
      ∀ (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) (εl : ℕ → ℝ)
        (Y : Set (ι → ZMod (towerSize L N K))),
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Y →
      ∀ r α a₁ : ℝ, r ≤ 1 / 4 → 0 ≤ α → α ≤ α₀ → 0 ≤ a₁ →
      ∀ U₀ U : LevelField ι n L N K, IsDomainRelativeAxial r Ω U₀ U →
        (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
          ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁) →
        toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y →
        toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y →
      ∀ i ≤ K, ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        (c.site ∈ domainCoarseSites Ω i ∨ c.target (Pi.single · 1) ∈ domainCoarseSites Ω i) →
        ‖(finestAverage L N i U c : Matrix n n ℂ) - finestAverage L N i U₀ c‖ ≤
          (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
            (L : ℝ) ^ 3 * (2 * α / (1 - ((L : ℝ) ^ 2)⁻¹)) := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ :=
    exists_norm_finestAverage_sub_le_of_mem_domainRegularSet (ι := ι) (n := n) hL
  obtain ⟨α₀, hα₀, hreg⟩ := exists_pos_forall_le_regime_constants C₀ ϖ₀
    ((Fintype.card n : ℝ) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) hC₀ hϖ₀
    (by positivity)
  refine ⟨α₀, hα₀, fun N _ K M ϱ Ω hN hΩ hϱ S εl Y hY r α a₁ hr hα hαα₀ ha₁ ↦ ?_⟩
  refine h N K M ϱ Ω hN hΩ hϱ S εl Y hY r α a₁ hr hα ha₁ (hreg α hα hαα₀).1
    (hreg α hα hαα₀).2.1 ?_
  rw [← mul_assoc]
  exact (hreg α hα hαα₀).2.2

/-- **The axial-gauge estimate at the leaf's tower** (T. Bałaban, CMP 99 (1985), 75, (1.65)): the
regime conditions of `exists_threshold_norm_finestAverage_sub_le` from the frame of the leaf, with
`α₀` fixed before `ϱ₀`, `m`, `r`, `N`, `K` and the domains: `2 ≤ L^m` gives `L ≥ 2`,
`⌈ϱ₀⌉₊ + 4 + 2 d L ≤ L^r` the separation `(d + 1) L ≤ L^r L^m`; the domains are truncated after
`k ≤ K` steps and the class is read at `k` on the region `Ω_0`. -/
theorem exists_threshold_norm_finestAverage_sub_le_truncatedDomains [Nonempty ι] (L : ℕ)
    [NeZero L] :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ (ϱ₀ : ℝ) (m r : ℕ), 2 ≤ L ^ m →
      ⌈ϱ₀⌉₊ + 4 + 2 * Fintype.card ι * L ≤ L ^ r →
      ∀ (N : ℕ) [NeZero N] (K M : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), 3 ≤ N →
      IsDomainSequence L N K M ((L ^ r * L ^ m : ℕ) : ℝ) Ω → ∀ k ≤ K,
      ∀ (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) (εl : ℕ → ℝ),
      ∀ r' α a₁ : ℝ, r' ≤ 1 / 4 → 0 ≤ α → α ≤ α₀ → 0 ≤ a₁ →
      ∀ U₀ U : LevelField ι n L N K, IsDomainRelativeAxial r' (truncatedDomains Ω k) U₀ U →
        (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K (truncatedDomains Ω k) i)),
          ‖(mixedData (truncatedDomains Ω k) U i b : Matrix n n ℂ) -
            mixedData (truncatedDomains Ω k) U₀ i b‖ ≤ a₁) →
        toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl
          (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
        toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl
          (truncatedDomains Ω k) k (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
      ∀ i ≤ K, ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        (c.site ∈ domainCoarseSites (truncatedDomains Ω k) i ∨
          c.target (Pi.single · 1) ∈ domainCoarseSites (truncatedDomains Ω k) i) →
        ‖(finestAverage L N i U c : Matrix n n ℂ) - finestAverage L N i U₀ c‖ ≤
          (1 + ((L + Fintype.card ι * L : ℕ) : ℝ)) * a₁ + 256 * (Fintype.card ι + 1 : ℝ) ^ 3 *
            (L : ℝ) ^ 3 * (2 * α / (1 - ((L : ℝ) ^ 2)⁻¹)) := by
  by_cases hL : 2 ≤ L
  · obtain ⟨α₀, hα₀, h⟩ := exists_threshold_norm_finestAverage_sub_le (ι := ι) (n := n) hL
    refine ⟨α₀, hα₀, fun ϱ₀ m r hm hr N _ K M Ω hN hΩ k hk S εl r' α a₁ hr' hα hαα₀ ha₁
      U₀ U hax hdata hU₀ hU ↦ ?_⟩
    have hU₀' : toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl
        (truncatedDomains Ω k) K (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
      rw [domainRegularSet_truncatedDomains hk]
      exact hU₀
    have hU' : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl
        (truncatedDomains Ω k) K (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
      rw [domainRegularSet_truncatedDomains hk]
      exact hU
    have hY : ((truncatedDomains Ω k 0 : Finset (ι → ZMod (towerSize L N K))) :
        Set (ι → ZMod (towerSize L N K))) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K))) :=
      fun x hx ↦ by rwa [truncatedDomains_of_le (Nat.zero_le k)] at hx
    exact h N K M _ (truncatedDomains Ω k) hN (isDomainSequence_truncatedDomains hΩ k)
      (le_cast_pow_mul_pow_of_ceil_add_le Fintype.card_pos (le_trans (by norm_num) hm) hr).2
      S εl _ hY r' α a₁ hr' hα hαα₀ ha₁ U₀ U hax hdata hU₀' hU'
  · refine ⟨1, one_pos, fun ϱ₀ m r hm ↦ ?_⟩
    have h1 : L = 1 := by have := NeZero.ne L; omega
    rw [h1, one_pow] at hm
    exact absurd hm (by norm_num)

/-- **The arithmetic of the strict form of (1.65)**: for `A, P, Q ≥ 0`, `D > 0`, `α, a ≥ 0` and
`0 < α + a`, `(1 + A) a + 256 P Q (2α / D) < (2 + A + 512 P Q / D) (α + a)`. -/
theorem one_add_mul_add_mul_div_lt {A P Q D α a : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hD : 0 < D) (hα : 0 ≤ α) (ha : 0 ≤ a) (hpos : 0 < α + a) :
    (1 + A) * a + 256 * P * Q * (2 * α / D) < (2 + A + 512 * P * Q / D) * (α + a) := by
  have hE : 0 ≤ 512 * P * Q / D :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hP) hQ) hD.le
  have h1 : 256 * P * Q * (2 * α / D) = 512 * P * Q / D * α := by ring
  rw [h1]
  nlinarith [mul_nonneg hA hα, mul_nonneg hE ha]

/-- **(1.65) with the strict inequality** (T. Bałaban, CMP 99 (1985), 75, (1.65)): there is
`α₀ > 0`, fixed before `N`, `K` and the domains, such that for `N ≥ 3`, `ϱ ≥ (d + 1) L` and
`α, a₁ ≥ 0` with `0 < α + a₁ ≤ α₀` the averages on the links meeting the chain domain are within
`(c_H + 1) (α + a₁)`, strictly, `c_H = 1 + L + d L + 512 (d + 1)³ L³ / (1 - L⁻²)`. On a region
met by a plaquette `0 < α` (`pos_of_mem_domainRegularSet_const`); at `α = a₁ = 0` the
non-strict form `exists_threshold_norm_finestAverage_sub_le` gives equality. -/
theorem exists_threshold_norm_finestAverage_sub_lt {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), 3 ≤ N →
      IsDomainSequence L N K M ϱ Ω → ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ →
      ∀ (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) (εl : ℕ → ℝ)
        (Y : Set (ι → ZMod (towerSize L N K))),
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Y →
      ∀ r α a₁ : ℝ, r ≤ 1 / 4 → 0 ≤ α → 0 ≤ a₁ → 0 < α + a₁ → α + a₁ ≤ α₀ →
      ∀ U₀ U : LevelField ι n L N K, IsDomainRelativeAxial r Ω U₀ U →
        (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
          ‖(mixedData Ω U i b : Matrix n n ℂ) - mixedData Ω U₀ i b‖ ≤ a₁) →
        toUnitaryLevelField U₀ ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y →
        toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y →
      ∀ i ≤ K, ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        (c.site ∈ domainCoarseSites Ω i ∨ c.target (Pi.single · 1) ∈ domainCoarseSites Ω i) →
        ‖(finestAverage L N i U c : Matrix n n ℂ) - finestAverage L N i U₀ c‖ <
          (2 + ((L + Fintype.card ι * L : ℕ) : ℝ) + 512 * (Fintype.card ι + 1 : ℝ) ^ 3 *
            (L : ℝ) ^ 3 / (1 - ((L : ℝ) ^ 2)⁻¹)) * (α + a₁) := by
  obtain ⟨α₀, hα₀, h⟩ := exists_threshold_norm_finestAverage_sub_le (ι := ι) (n := n) hL
  have hD : (0 : ℝ) < 1 - ((L : ℝ) ^ 2)⁻¹ := sub_pos.2
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (show 1 < L by omega)) two_ne_zero))
  refine ⟨α₀, hα₀, fun N _ K M ϱ Ω hN hΩ hϱ S εl Y hY r α a₁ hr hα ha₁ hpos hαa U₀ U hax
    hdata hU₀ hU i hi c hc ↦ ?_⟩
  exact (h N K M ϱ Ω hN hΩ hϱ S εl Y hY r α a₁ hr hα (by linarith) ha₁ U₀ U hax hdata hU₀ hU
    i hi c hc).trans_lt (one_add_mul_add_mul_div_lt (Nat.cast_nonneg _) (by positivity)
      (by positivity) hD hα ha₁ hpos)

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_pos_forall_le_regime_constants'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_pos_forall_le_regime_constants

/-- info:
'LatticeGauge.LargeField.le_cast_pow_mul_pow_of_ceil_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.le_cast_pow_mul_pow_of_ceil_add_le

/-- info:
'LatticeGauge.LargeField.exists_threshold_norm_finestAverage_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_threshold_norm_finestAverage_sub_le

/-- info:
'LatticeGauge.LargeField.pos_of_mem_domainRegularSet_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.pos_of_mem_domainRegularSet_const

/-- info:
'LatticeGauge.LargeField.exists_threshold_norm_finestAverage_sub_le_truncatedDomains'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_threshold_norm_finestAverage_sub_le_truncatedDomains

/-- info:
'LatticeGauge.LargeField.one_add_mul_add_mul_div_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.one_add_mul_add_mul_div_lt

/-- info:
'LatticeGauge.LargeField.exists_threshold_norm_finestAverage_sub_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_threshold_norm_finestAverage_sub_lt
