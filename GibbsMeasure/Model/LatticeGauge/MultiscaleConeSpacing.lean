/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowChain
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariant
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegionDomain

/-!
# Layers and link spacing in the two blocks over a coarse link

The distance to the fine corner places both blocks in the radius of local layer
comparison. The loss of at most one layer costs one factor of `L` in the link spacing.
Only the layer of the corner enters the hypothesis on the coarse link.
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Layers on the fine cone of a link**. Under the separation `ϱ ≥ 2 (d + 1) L`, every fine
site in the two blocks of a link `c₀` of level `j ≥ K - j(z₀)`, `z₀` the fine corner of `c₀`, has
layer at least `j(z₀) - 1`. -/
theorem layer_towerCorner_sub_one_le_layer_of_towerIndex_mem {L N K M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) {j : ℕ} (hjK : j ≤ K)
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hj : K - Multiscale.layer K Ω (towerCorner L N K j c₀.site) ≤ j)
    {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K j x = c₀.site ∨ towerIndex L N K j x = c₀.site + Pi.single c₀.dir 1) :
    Multiscale.layer K Ω (towerCorner L N K j c₀.site) - 1 ≤ Multiscale.layer K Ω x := by
  have hL1 : 1 ≤ L := NeZero.one_le
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hd := torusDist_towerIndex_towerCorner_le_of_mem hjK le_rfl c₀
    (Finset.mem_insert.2 (Or.imp_right Finset.mem_singleton.2 hx))
  rw [towerIndex_self] at hd
  have hpow : (L : ℝ) ^ (K - j) ≤
      (L : ℝ) ^ Multiscale.layer K Ω (towerCorner L N K j c₀.site) :=
    pow_le_pow_right₀ hL1' (by omega)
  have hz : torusDist (towerCorner L N K j c₀.site) x ≤ ((Fintype.card ι : ℝ) + 1) *
      (L : ℝ) ^ Multiscale.layer K Ω (towerCorner L N K j c₀.site) := by
    rw [torusDist_comm]
    have h := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ Fintype.card ι + 1)
    linarith only [hd, h, hd0]
  exact (Multiscale.local_layers_radius hL1 (fun j _ hj ↦ hΩ.antitone j hj)
    hΩ.separated_of_one_le (by positivity) hϱ hz).1

/-- **Link spacing on a fine cone**. Under the separation `ϱ ≥ 2 (d + 1) L`,
every fine link `b` with its site in the two blocks of a link `c₀` of level `j ≥ K - j(z₀)` has
`ξ_{j(b)} ≤ L · L^{-(K-j)}`, `ξ_i = L^{-i}`, `j(b)` the layer of `b`. -/
theorem levelSpacing_linkLayer_le_of_towerIndex_mem {L N K M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) {j : ℕ} (hjK : j ≤ K)
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hj : K - Multiscale.layer K Ω (towerCorner L N K j c₀.site) ≤ j)
    {b : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hb : towerIndex L N K j b.site = c₀.site ∨
      towerIndex L N K j b.site = c₀.site + Pi.single c₀.dir 1) :
    levelSpacing L (linkLayer (Pi.single · 1) K Ω b) ≤ L * ((L : ℝ) ^ (K - j))⁻¹ := by
  have h₁ := layer_towerCorner_sub_one_le_layer_of_towerIndex_mem hΩ hϱ hjK c₀ hj hb
  have h₂ : Multiscale.layer K Ω b.site ≤ linkLayer (Pi.single · 1) K Ω b := le_max_left _ _
  rw [levelSpacing_eq_mul_succ]
  exact mul_le_mul_of_nonneg_left (levelSpacing_anti (L := L) NeZero.one_le
    (show K - j ≤ linkLayer (Pi.single · 1) K Ω b + 1 by omega)) (Nat.cast_nonneg _)

end LatticeGauge
