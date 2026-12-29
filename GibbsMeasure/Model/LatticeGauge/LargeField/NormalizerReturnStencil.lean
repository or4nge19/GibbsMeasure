/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClassPlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnLift
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariant
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence

/-!
# The cone premises of the normalizer return from the regularity class

T. Bałaban, CMP 99 (1985), 75, p. 77 and CMP 98 (1985), 17, (53), Proposition 1: on the regularity
class at a constant plaquette threshold `α`, with `Ω₀` the whole torus, the fine plaquettes near a
site `z` of layer `J` are within `L² α ℓ(z)⁻²` of `1` (the layers near `z` are at least `J - 1`
when the domains are separated), so the level plaquettes and the loops on the backward cone of a
link of level `≥ K - J` are small.

* `norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_of_torusDist_le`: the fine stencil.
* `norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_mem_domainRegularSet`: the level plaquettes on
  the cone.
* `norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet` (on the cone) and
  `…_of_layer` (on the cones of the layer blocks): the loops.

The separation `ϱ ≥ 2 r₀ L` is that of `Multiscale.local_layers_radius` at the radius `r₀` of the
ball of CMP 98 Proposition 1 (`(d + 1) (3 (d + 1) + 5 L + 2)` for the loops).
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}

/-- **The fine plaquettes near a site, from the class**: on the regularity class at a constant
plaquette threshold `α`, with `Ω₀` the whole torus and the separation `ϱ ≥ 2 r₀ L`, every fine
plaquette within `r₀ ℓ(z)` of a site `z` is within `L² α ℓ(z)⁻²` of `1`, `ℓ(z) = L^{j(z)}`: its
site has layer at least `j(z) - 1` (`Multiscale.local_layers_radius`). -/
theorem norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_of_torusDist_le
    {A : Type*} [CStarAlgebra A] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = Finset.univ)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {α : ℝ} (hα : 0 ≤ α) {εl : ℕ → ℝ}
    {Y : Set (ι → ZMod (towerSize L N K))} (hY : (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Y)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hU : U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hϱ : 2 * r₀ * L ≤ ϱ) (z : ι → ZMod (towerSize L N K))
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
    (hp : torusDist p.site z ≤ r₀ * Multiscale.layerScale L K Ω z) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      (L : ℝ) ^ 2 * α / Multiscale.layerScale L K Ω z ^ 2 := by
  have hL1 : 1 ≤ L := NeZero.one_le
  have hzp : torusDist z p.site ≤ r₀ * (L : ℝ) ^ Multiscale.layer K Ω z := by
    rw [torusDist_comm]
    exact hp
  obtain ⟨hlay, -, -⟩ := Multiscale.local_layers_radius hL1 (fun j _ hj ↦ hΩ.antitone j hj)
    hΩ.separated_of_one_le hr₀ hϱ hzp
  have hJK : Multiscale.layer K Ω z - 1 ≤ K := (Nat.sub_le _ 1).trans (Multiscale.layer_le K Ω z)
  have hs0 : p.site ∈ Ω 0 := by
    rw [h0]
    exact Finset.mem_univ _
  have hsJ : p.site ∈ Ω (Multiscale.layer K Ω z - 1) := (hΩ.mem_iff_le_layer hJK hs0).2 hlay
  have hb := LargeField.norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_const hL1 hα
    hU hJK
    (Or.inl (hY (Finset.mem_coe.2 hs0))) (Or.inl (Finset.mem_coe.2 hsJ))
  refine hb.trans ?_
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hq : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hJ : ((L : ℝ) ^ Multiscale.layer K Ω z) ^ 2 ≤
      ((L : ℝ) ^ 2) ^ (Multiscale.layer K Ω z - 1) * (L : ℝ) ^ 2 := by
    rw [← pow_mul (L : ℝ) (Multiscale.layer K Ω z) 2, mul_comm (Multiscale.layer K Ω z) 2,
      pow_mul (L : ℝ) 2, ← pow_succ]
    exact pow_le_pow_right₀ (one_le_pow₀ hL1') (by omega)
  have hinv : ((L : ℝ) ^ 2)⁻¹ ^ (Multiscale.layer K Ω z - 1) *
      ((L : ℝ) ^ 2) ^ (Multiscale.layer K Ω z - 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hq.ne', one_pow]
  have hnn : 0 ≤ α * ((L : ℝ) ^ 2)⁻¹ ^ (Multiscale.layer K Ω z - 1) :=
    mul_nonneg hα (pow_nonneg (inv_nonneg.2 hq.le) _)
  rw [le_div_iff₀ (pow_pos (Multiscale.layerScale_pos (NeZero.pos L) z) 2)]
  calc α * ((L : ℝ) ^ 2)⁻¹ ^ (Multiscale.layer K Ω z - 1) * Multiscale.layerScale L K Ω z ^ 2
      ≤ α * ((L : ℝ) ^ 2)⁻¹ ^ (Multiscale.layer K Ω z - 1) *
          (((L : ℝ) ^ 2) ^ (Multiscale.layer K Ω z - 1) * (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hJ hnn
    _ = α * (((L : ℝ) ^ 2)⁻¹ ^ (Multiscale.layer K Ω z - 1) *
          ((L : ℝ) ^ 2) ^ (Multiscale.layer K Ω z - 1)) * (L : ℝ) ^ 2 := by ring
    _ = (L : ℝ) ^ 2 * α := by rw [hinv]; ring

/-- **The level plaquettes on a backward cone, from the class** (CMP 98 (1985), 17, (53) and
Proposition 1 localised to a ball, `norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near`,
at the fine stencil): if `432 κ² L² α ≤ 1/3`, `κ = π (d + 1) (2 d + 3)`, every plaquette of level
`m ∈ [j, K]` over the two blocks of a link `c₀` of level `j ≥ K - j(z₀)`, `z₀` the fine corner of
`c₀`, is within `2 L^{2(K-m)} L² α ℓ(z₀)⁻²` of `1`. -/
theorem norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_mem_domainRegularSet
    {A : Type*} [CStarAlgebra A] (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (h0 : Ω 0 = Finset.univ)
    (hϱ : 2 * ((Fintype.card ι : ℝ) + 1 + (5 * Fintype.card ι + 5) * L + 2) * L ≤ ϱ)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {α : ℝ} (hα : 0 ≤ α)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * α) ≤ 1 / 3) {εl : ℕ → ℝ}
    {Y : Set (ι → ZMod (towerSize L N K))} (hY : (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Y)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hU : U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y)
    {j : ℕ} (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hj : K - Multiscale.layer K Ω (towerCorner L N K j c₀.site) ≤ j)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι)
    (hp : ∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
      towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
      2 * ((L : ℝ) ^ (2 * (K - m)) * ((L : ℝ) ^ 2 * α /
        Multiscale.layerScale L K Ω (towerCorner L N K j c₀.site) ^ 2)) := by
  have hJK := Multiscale.layer_le K Ω (towerCorner L N K j c₀.site)
  have hscale : Multiscale.layerScale L K Ω (towerCorner L N K j c₀.site) =
      (L : ℝ) ^ Multiscale.layer K Ω (towerCorner L N K j c₀.site) := rfl
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  refine norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near
    (s := (Fintype.card ι : ℝ) + 1) hL hN U (towerCorner L N K j c₀.site) hJK
    (div_nonneg (mul_nonneg (sq_nonneg _) hα) (sq_nonneg _)) ?_ hC (fun q hq ↦ ?_) (by omega)
    hmK p ?_
  · rw [hscale, ← pow_mul (L : ℝ) (Multiscale.layer K Ω (towerCorner L N K j c₀.site)) 2,
      mul_comm (Multiscale.layer K Ω (towerCorner L N K j c₀.site)) 2]
    exact mul_div_cancel₀ _ (by positivity)
  · exact norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_of_torusDist_le hΩ h0 hα hY
      hU (by positivity) hϱ _ q hq
  · have hsc : p.site ∈ p.corners (Pi.single · 1) :=
      (corners_eq p).symm.subset (Set.mem_insert _ _)
    have hd := torusDist_towerIndex_towerCorner_le_of_mem hjm hmK c₀
      (Finset.mem_insert.2 (Or.imp_right Finset.mem_singleton.2 (hp p.site hsc)))
    have e1 : (L : ℝ) ^ (m - j) ≤
        (L : ℝ) ^ (m - (K - Multiscale.layer K Ω (towerCorner L N K j c₀.site))) :=
      pow_le_pow_right₀ hL1 (by omega)
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ Fintype.card ι + 1)
    have e3 : (0 : ℝ) ≤ 2 * (Fintype.card ι + 1) * L + 1 := by positivity
    linarith

/-- **The loops on a backward cone, from the class** (`Multiscale.norm_pathHolonomy_blockLoopWord_
levelFieldN_sub_one_le_of_cone` at the fine stencil): if `432 κ² L² α ≤ 1/3`, every loop of the
double-contour average of level `t + 1` from the block centre of a link of level `t ∈ [j, K)` over
the two blocks of a link `c₀` of level `j ≥ K - j(z₀)` is within `8 (d + 1)² L² α` of `1`. -/
theorem norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet
    {A : Type*} [CStarAlgebra A] (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (h0 : Ω 0 = Finset.univ)
    (hϱ : 2 * (((Fintype.card ι : ℝ) + 1) * (3 * (Fintype.card ι + 1) + 5 * L + 2)) * L ≤ ϱ)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {α : ℝ} (hα : 0 ≤ α)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * α) ≤ 1 / 3) {εl : ℕ → ℝ}
    {Y : Set (ι → ZMod (towerSize L N K))} (hY : (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Y)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hU : U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y)
    {j : ℕ} (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hj : K - Multiscale.layer K Ω (towerCorner L N K j c₀.site) ≤ j)
    {t : ℕ} (hjt : j ≤ t) (htK : t < K) (c : LatticeLink (ι → ZMod (towerSize L N t)) ι)
    (hc : (towerIndex L N t j c.site = c₀.site ∨
        towerIndex L N t j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N t j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N t j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1))
    {τ : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (hτ : τ ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
      (torusBlockCenter L (towerSize L N t) c.site) (blockLoopWord L c.dir τ.2.1 τ.2.2) :
        unitary A) : A) - 1‖ ≤ 8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * α) :=
  Multiscale.norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_cone hL hN le_rfl Ω U
    (mul_nonneg (sq_nonneg _) hα) hC c₀ hj (s := Fintype.card ι + 1) le_rfl
    (fun q hq ↦ norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_of_torusDist_le hΩ h0
      hα hY hU (by positivity) (by exact_mod_cast hϱ) _ q hq) t hjt htK c
    (Finset.mem_insert.2 (Or.imp_right Finset.mem_singleton.2 hc.1))
    (Finset.mem_insert.2 (Or.imp_right Finset.mem_singleton.2 hc.2)) τ hτ

/-- **The loops on the cones of the layer blocks, from the class** (the loop premise of
`exists_specialUnitary_normalizerReturnGauge_of_close` without its margin): for a site `x` of
layer `J` and a link `c` of level `j ∈ [K - J, K)` in the block of `x` of level `K - J`, every loop
of level `j + 1` at `c` is within `8 (d + 1)² L² α` of `1`; the corner of `c` lies in `Ω_J`. -/
theorem norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet_of_layer
    {A : Type*} [CStarAlgebra A] (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (h0 : Ω 0 = Finset.univ)
    (hϱ : 2 * (((Fintype.card ι : ℝ) + 1) * (3 * (Fintype.card ι + 1) + 5 * L + 2)) * L ≤ ϱ)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {α : ℝ} (hα : 0 ≤ α)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * α) ≤ 1 / 3) {εl : ℕ → ℝ}
    {Y : Set (ι → ZMod (towerSize L N K))} (hY : (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Y)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hU : U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Y)
    (x : ι → ZMod (towerSize L N K)) {j : ℕ} (hxj : K - Multiscale.layer K Ω x ≤ j) (hjK : j < K)
    (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hc : towerIndex L N j (K - Multiscale.layer K Ω x) c.site =
      towerIndex L N K (K - Multiscale.layer K Ω x) x)
    {τ : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (hτ : τ ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
      (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir τ.2.1 τ.2.2) :
        unitary A) : A) - 1‖ ≤ 8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * α) := by
  have hJK := Multiscale.layer_le K Ω x
  have hx0 : x ∈ Ω 0 := by
    rw [h0]
    exact Finset.mem_univ _
  have hxJ : x ∈ Ω (Multiscale.layer K Ω x) := (hΩ.mem_iff_le_layer hJK hx0).2 le_rfl
  have hidx : towerIndex L N K (K - Multiscale.layer K Ω x) x =
      towerIndex L N K (K - Multiscale.layer K Ω x) (towerCorner L N K j c.site) := by
    rw [← LargeField.towerIndex_towerIndex (by omega : K - Multiscale.layer K Ω x ≤ j) hjK.le
      (towerCorner L N K j c.site), towerIndex_towerCorner hjK.le, hc]
  have hz : towerCorner L N K j c.site ∈ Ω (Multiscale.layer K Ω x) :=
    hΩ.mem_of_towerIndex_eq (by omega) (by omega) hJK hidx hxJ
  have hz0 : towerCorner L N K j c.site ∈ Ω 0 := by
    rw [h0]
    exact Finset.mem_univ _
  have hle := (hΩ.mem_iff_le_layer hJK hz0).1 hz
  exact norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet hL hN hΩ h0 hϱ hα hC
    hY hU c (by omega) le_rfl hjK c ⟨Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩ hτ

end LatticeGauge

/-- info:
'LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_of_torusDist_le

/-- info:
'LatticeGauge.norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_mem_domainRegularSet

/-- info:
'LatticeGauge.norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet

/-- info:
'LatticeGauge.norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet_of_layer
