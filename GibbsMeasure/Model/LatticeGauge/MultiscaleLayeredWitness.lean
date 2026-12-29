/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness

/-!
# A layered background: the hypothesis at the layers without the bound of the top layer

Said first: a witness of a hypothesis about the carrier's `levelFieldN` (a READING of the print's
`Ū^n` over CMP 98 (42)); NO PRINTED COUNTERPART; the values are ABELIAN (in `ℂ`), and the geometry
has depth `1` (the cell of the origin has side `L`, one averaging step).

The witnesses `Multiscale.exists_nonabelian_hypotheses_levelFieldN_of_layer` and
`Multiscale.exists_twoLayer_nonabelian_hypotheses_levelFieldN_of_layer` meet the plaquette bound of
the TOP layer at every site, so they also satisfy the global plaquette hypothesis of the
uniform-tower statements (the plaquette bound (52) of CMP 98, extract B.md:113, at every plaquette).
This file compiles a field that meets the hypothesis of
`Multiscale.exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer` at every site of
the two-layer geometry of the block of the origin and VIOLATES the bound of the top layer away from
that block: one link far from the block carries a unitary at distance `ε₀ / 2` from `1`. WHAT IT
SHOWS: the hypothesis of `exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer` at
EVERY site of a two-layer geometry of depth 1, at a field one of whose plaquettes exceeds the
top-layer bound `ε₀ L⁻²` AT THE SAME `ε₀` (it is at distance `ε₀ / 2`: the field meets the bound of
the top layer with `ε₀` replaced by `L² ε₀ / 2`, so at depth one the layered and the global
plaquette hypotheses differ by the factor `L² / 2` only). WHAT IT DOES NOT SHOW: that
`TowerLoopsNear` fails (the global hypothesis of the uniform-tower identities, ruling 43 item 4; by
hand it HOLDS at this field for small `ε₀`, the field being `1` off one link); a non-abelian field;
a depth larger than one; a field that is not flat on the balls read by the top layer (every
plaquette within `(d + 1) (3 s + 5 L + 2) L` of the block of the origin is `1`).

* `norm_plaquetteHolonomy_sub_one_le_two_mul_of_dir`: a field whose links off one direction are `1`
  and whose links are within `a` of `1` has every plaquette within `2 a` of `1`;
* `exists_unitary_complex_norm_sub_one_eq`: for `0 ≤ a ≤ 2` a unitary complex number at distance
  `a` from `1`;
* `Multiscale.exists_layered_hypotheses_levelFieldN_and_not_top`: the witness.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

section Dir

variable {ι A : Type*} [CStarAlgebra A] [LinearOrder ι]

/-- **A field trivial off one direction**: if every link of `U` is within `a` of `1` and the links
of the directions other than `μ₀` are `1`, every plaquette of `U` is within `2 a` of `1` (a
plaquette has two links of each of its two different directions). -/
theorem norm_plaquetteHolonomy_sub_one_le_two_mul_of_dir {X : Type*} [AddCommGroup X] (e : ι → X)
    {U : LatticeLink X ι → unitary A} {μ₀ : ι} {a : ℝ}
    (hU : ∀ l, ‖((U l : unitary A) : A) - 1‖ ≤ a)
    (hU1 : ∀ l : LatticeLink X ι, l.dir ≠ μ₀ → U l = 1) (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ 2 * a := by
  have hz (l : LatticeLink X ι) (hl : l.dir ≠ μ₀) : ‖((U l : unitary A) : A) - 1‖ = 0 := by
    rw [hU1 l hl, OneMemClass.coe_one, sub_self, norm_zero]
  have h2 := CStarRing.norm_coe_unitary_mul_mul_sub_one_le (U ⟨p.site, p.dir1⟩)
    (U ⟨p.site + e p.dir1, p.dir2⟩) 1
  rw [mul_one, OneMemClass.coe_one, sub_self, norm_zero, add_zero] at h2
  have h4 := CStarRing.norm_coe_unitary_mul_mul_sub_one_le
    (U ⟨p.site, p.dir1⟩ * U ⟨p.site + e p.dir1, p.dir2⟩) (U ⟨p.site + e p.dir2, p.dir1⟩)⁻¹
    (U ⟨p.site, p.dir2⟩)⁻¹
  rw [CStarRing.norm_coe_unitary_inv_sub_one, CStarRing.norm_coe_unitary_inv_sub_one] at h4
  have hsum : ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤
      ‖((U ⟨p.site, p.dir1⟩ : unitary A) : A) - 1‖ +
        ‖((U ⟨p.site + e p.dir1, p.dir2⟩ : unitary A) : A) - 1‖ +
        ‖((U ⟨p.site + e p.dir2, p.dir1⟩ : unitary A) : A) - 1‖ +
        ‖((U ⟨p.site, p.dir2⟩ : unitary A) : A) - 1‖ := by
    change ‖((U ⟨p.site, p.dir1⟩ * U ⟨p.site + e p.dir1, p.dir2⟩ *
      (U ⟨p.site + e p.dir2, p.dir1⟩)⁻¹ * (U ⟨p.site, p.dir2⟩)⁻¹ : unitary A) : A) - 1‖ ≤ _
    linarith
  have hne : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
  by_cases hμ : p.dir1 = μ₀
  · have hν : p.dir2 ≠ μ₀ := fun h ↦ hne (hμ.trans h.symm)
    have e2 := hz ⟨p.site + e p.dir1, p.dir2⟩ hν
    have e4 := hz ⟨p.site, p.dir2⟩ hν
    linarith [hU ⟨p.site, p.dir1⟩, hU ⟨p.site + e p.dir2, p.dir1⟩]
  · have e1 := hz ⟨p.site, p.dir1⟩ hμ
    have e3 := hz ⟨p.site + e p.dir2, p.dir1⟩ hμ
    linarith [hU ⟨p.site + e p.dir1, p.dir2⟩, hU ⟨p.site, p.dir2⟩]

end Dir

/-- **A unitary complex number at a given distance from `1`**: for `0 ≤ a ≤ 2` the unitary
`exp (2 i arcsin (a / 2))` is at distance `a` from `1` (`‖e^{iθ} - 1‖ = 2 |sin (θ / 2)|`). -/
theorem exists_unitary_complex_norm_sub_one_eq {a : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 2) :
    ∃ g : unitary ℂ, ‖(g : ℂ) - 1‖ = a := by
  have hmem : ((2 * Real.arcsin (a / 2) : ℝ) : ℂ) ∈ selfAdjoint ℂ := by
    rw [selfAdjoint.mem_iff, Complex.star_def, Complex.conj_ofReal]
  refine ⟨selfAdjoint.expUnitary ⟨_, hmem⟩, ?_⟩
  have hcoe : ((selfAdjoint.expUnitary ⟨_, hmem⟩ : unitary ℂ) : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.arcsin (a / 2) : ℝ) : ℂ)) := by
    rw [selfAdjoint.expUnitary_coe, Complex.exp_eq_exp_ℂ]
    rfl
  rw [hcoe, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.arcsin (a / 2) / 2 = Real.arcsin (a / 2) by ring,
    Real.sin_arcsin (by linarith) (by linarith), Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  ring

namespace Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Said first: a witness of a hypothesis about the carrier's `levelFieldN` (a READING of the
print's `Ū^n`); NO PRINTED COUNTERPART; ABELIAN values (in `ℂ`); depth `1` (the cell of the origin
has side `L`); the torus is large, `2 ((d + 1) (3 s + 5 L + 2) L + L + 2) ≤ N`.

**A layered background: the hypothesis at the layers holds, the bound of the top layer fails** (a
witness of the hypothesis of `exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer`
at a field that does not meet the plaquette bound (52) of CMP 98, extract B.md:113, at the scale of
the top layer). WHAT IT SHOWS: the hypothesis of
`exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer` at EVERY site of a two-layer
geometry of depth 1, at a field one of whose plaquettes exceeds the top-layer bound `ε₀ L⁻²` AT THE
SAME `ε₀` (it is at distance `ε₀ / 2`: the field meets the bound of the top layer with `ε₀` replaced
by `L² ε₀ / 2`, so at depth one the layered and the global plaquette hypotheses differ by the factor
`L² / 2` only). WHAT IT DOES NOT SHOW: that `TowerLoopsNear` fails (the global hypothesis of the
uniform-tower identities, ruling 43 item 4; by hand it HOLDS at this field for small `ε₀`, the field
being `1` off one link); a non-abelian field; a depth larger than one; a field that is not flat on
the balls read by the top layer (every plaquette within `(d + 1) (3 s + 5 L + 2) L` of the block of
the origin is `1`). For `L ≥ 2`, `K ≥ 1`, directions `μ₀ < ν₀`, `0 < ε₀ ≤ 4` and every radius
parameter `s`, there are domains and a field on the finest torus with: the geometry of the block of
the origin (the origin of layer `1`, a site of layer `0`); at every site `c` the plaquettes within
`(d + 1) (3 s + 5 L + 2) ℓ(c)` of `c` within `ε₀ ℓ(c)⁻²` of `1`; and a plaquette FARTHER than
`ε₀ ℓ(0)⁻² = ε₀ L⁻²` from `1` (the bound of the top layer, met by the witnesses of
`MultiscaleLevelBoundWitness` at every site, fails). The field is `1` except on one link of
direction `μ₀` at distance about `N / 2` from the block, which carries `e^{iθ}` at distance `ε₀ / 2`
from `1`. -/
theorem exists_layered_hypotheses_levelFieldN_and_not_top {L N K : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hK : 1 ≤ K) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hε₄ : ε₀ ≤ 4) (s : ℕ)
    (hN : 2 * ((Fintype.card ι + 1) * (3 * s + 5 * L + 2) * L + L + 2) ≤ N) :
    ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary ℂ),
      IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ (∃ y, layer 1 Ω y = 0) ∧
      (∀ (c : ι → ZMod (towerSize L N K)) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
        torusDist p.site c ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * layerScale L 1 Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary ℂ) : ℂ) - 1‖ ≤
          ε₀ / layerScale L 1 Ω c ^ 2) ∧
      ∃ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ε₀ / layerScale L 1 Ω 0 ^ 2 <
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary ℂ) : ℂ) - 1‖ := by
  classical
  have hLn : 0 < L := by omega
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℕ, R₁ = (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * L := ⟨_, rfl⟩
  rw [← hR₁] at hN
  have hNn : N ≤ towerSize L N K := le_towerSize K
  have hLlt : L < towerSize L N K := by omega
  have hLd : L ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (dvd_pow_self L (by omega)) N
  have : Nonempty ι := ⟨μ₀⟩
  have : Fact (1 < towerSize L N K) := ⟨by omega⟩
  obtain ⟨g, hg⟩ := exists_unitary_complex_norm_sub_one_eq (a := ε₀ / 2) (by positivity)
    (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = towerSize L N K / 2 := ⟨_, rfl⟩
  have hmR : R₁ + L + 2 ≤ m := by omega
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ι → ZMod (towerSize L N K), x₁ = Pi.single μ₀ (m : ZMod _) :=
    ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary ℂ,
      ∀ l, U l = if l.site = x₁ ∧ l.dir = μ₀ then g else 1 := ⟨_, fun _ ↦ rfl⟩
  have hUa (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ‖((U l : unitary ℂ) : ℂ) - 1‖ ≤ ε₀ / 2 := by
    rw [hU l]
    split_ifs
    · exact hg.le
    · rw [OneMemClass.coe_one, sub_self, norm_zero]
      positivity
  have hU1 (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (hl : l.dir ≠ μ₀) : U l = 1 := by
    rw [hU l]
    exact ite_eq_right fun h ↦ hl h.2
  have hP (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary ℂ) : ℂ) - 1‖ ≤ ε₀ :=
    (norm_plaquetteHolonomy_sub_one_le_two_mul_of_dir _ hUa hU1 p).trans_eq (by ring)
  -- the plaquettes away from the link are `1`
  have hone (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) (hp : 1 < torusDist p.site x₁) :
      plaquetteHolonomy (Pi.single · 1) U p = 1 := by
    have h0 (y : ι → ZMod (towerSize L N K)) (μ : ι) (hy : torusDist p.site y ≤ 1) :
        U ⟨y, μ⟩ = 1 := by
      rw [hU]
      refine ite_eq_right fun h ↦ ?_
      have hy' : torusDist p.site x₁ ≤ 1 := by
        have e : y = x₁ := h.1
        rw [← e]
        exact hy
      linarith
    have hself : torusDist p.site p.site ≤ 1 := by
      rw [torusDist_self]
      norm_num
    have e1 : U ⟨p.site, p.dir1⟩ = 1 := h0 _ _ hself
    have e2 : U ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ = 1 :=
      h0 _ _ (torusDist_add_single_le _ _)
    have e3 : U ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ = 1 :=
      h0 _ _ (torusDist_add_single_le _ _)
    have e4 : U ⟨p.site, p.dir2⟩ = 1 := h0 _ _ hself
    change U ⟨p.site, p.dir1⟩ * U ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ *
      (U ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)⁻¹ * (U ⟨p.site, p.dir2⟩)⁻¹ = 1
    rw [e1, e2, e3, e4]
    simp
  have hgeom := isMultiscaleGeometry_blockOfOrigin (ι := ι) (show 1 ≤ L by omega) hLd
  obtain ⟨hl0, -, hy⟩ := layer_blockOfOrigin (ι := ι) (show 1 ≤ L by omega) hLlt
  refine ⟨_, U, hgeom, hl0, ⟨_, hy⟩, fun c p hp ↦ ?_, ⟨x₁, μ₀, ν₀, hμν⟩, ?_⟩
  · -- the hypothesis at the layers
    by_cases hc : layer 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c = 0
    · have hs : layerScale L 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c = 1 := by
        rw [layerScale, hc, pow_zero]
      rw [hs, one_pow, div_one]
      exact hP p
    · have hc1 : layer 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c = 1 := by
        have := layer_le 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c
        omega
      have hmem := Nat.findGreatest_of_ne_zero (P := fun j ↦ c ∈ (fun j ↦ if j = 1 then
        univ.filter (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) j)
        hc1 one_ne_zero
      simp only [↓reduceIte, mem_filter, mem_univ, true_and] at hmem
      have hcv (μ : ι) : (c μ).val < L := by
        have h := congrArg (fun z : ι → ZMod (towerSize L N K) ↦ (z μ).val) hmem
        simp only [val_blockCorner, pow_one, Pi.zero_apply, ZMod.val_zero] at h
        have h1 : (c μ).val / L = 0 := by
          rcases Nat.mul_eq_zero.1 h with h | h
          · exact h
          · omega
        have h2 := Nat.div_add_mod (c μ).val L
        rw [h1, mul_zero, zero_add] at h2
        rw [← h2]
        exact Nat.mod_lt _ hLn
      have hs : layerScale L 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c = L := by
        rw [layerScale, hc1, pow_one]
      rw [hs] at hp
      by_cases hP1 : plaquetteHolonomy (Pi.single · 1) U p = 1
      · rw [hP1, OneMemClass.coe_one, sub_self, norm_zero]
        positivity
      · exfalso
        have hd : torusDist x₁ p.site ≤ 1 := by
          rw [torusDist_comm]
          by_contra h
          exact hP1 (hone p (lt_of_not_ge h))
        -- the link is far from the block
        have hlow : ((R₁ + 3 : ℕ) : ℝ) ≤ torusDist x₁ c := by
          have hv := hcv μ₀
          obtain ⟨v, hvdef⟩ : ∃ v, v = (c μ₀).val := ⟨_, rfl⟩
          rw [← hvdef] at hv
          have hcμ : c μ₀ = (v : ZMod (towerSize L N K)) := by
            rw [hvdef, ZMod.natCast_zmod_val]
          have hvm : v ≤ m := by omega
          have hsub : x₁ μ₀ - c μ₀ = ((m - v : ℕ) : ZMod (towerSize L N K)) := by
            rw [hx₁, Pi.single_eq_same, hcμ, Nat.cast_sub hvm]
          have hhalf : m - v ≤ towerSize L N K / 2 := by omega
          have hval : (x₁ μ₀ - c μ₀).valMinAbs.natAbs = m - v := by
            rw [hsub, ZMod.valMinAbs_natCast_of_le_half hhalf]
            simp
          have hsingle := single_le_sum
            (f := fun ν ↦ (((x₁ ν - c ν).valMinAbs.natAbs : ℕ) : ℝ))
            (fun _ _ ↦ by positivity) (mem_univ μ₀)
          have hR : R₁ + 3 ≤ m - v := by omega
          calc ((R₁ + 3 : ℕ) : ℝ) ≤ ((m - v : ℕ) : ℝ) := by exact_mod_cast hR
            _ = (((x₁ μ₀ - c μ₀).valMinAbs.natAbs : ℕ) : ℝ) := by rw [hval]
            _ ≤ torusDist x₁ c := hsingle
        have htri := torusDist_triangle x₁ p.site c
        have hR₁r : (R₁ : ℝ) = (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * L := by
          rw [hR₁]
          push_cast
          ring
        push_cast at hlow
        linarith
  · -- the bound of the top layer fails
    have hs0 : layerScale L 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) 0 = L := by
      rw [layerScale, hl0, pow_one]
    rw [hs0]
    have e1 : U ⟨x₁, μ₀⟩ = g := by
      rw [hU]
      exact ite_eq_left ⟨rfl, rfl⟩
    have e2 : U ⟨x₁ + Pi.single μ₀ 1, ν₀⟩ = 1 := hU1 _ hμν.ne'
    have e3 : U ⟨x₁ + Pi.single ν₀ 1, μ₀⟩ = 1 := by
      rw [hU]
      refine ite_eq_right fun h ↦ ?_
      have h0 : x₁ + Pi.single ν₀ 1 = x₁ := h.1
      have h1 : (Pi.single ν₀ (1 : ZMod (towerSize L N K)) : ι → ZMod (towerSize L N K)) = 0 :=
        add_eq_left.1 h0
      have h2 := congrFun h1 ν₀
      rw [Pi.single_eq_same, Pi.zero_apply] at h2
      exact one_ne_zero h2
    have e4 : U ⟨x₁, ν₀⟩ = 1 := hU1 _ hμν.ne'
    have hPg : plaquetteHolonomy (Pi.single · 1) U ⟨x₁, μ₀, ν₀, hμν⟩ = g := by
      change U ⟨x₁, μ₀⟩ * U ⟨x₁ + Pi.single μ₀ 1, ν₀⟩ * (U ⟨x₁ + Pi.single ν₀ 1, μ₀⟩)⁻¹ *
        (U ⟨x₁, ν₀⟩)⁻¹ = g
      rw [e1, e2, e3, e4]
      simp
    rw [hPg, hg]
    have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hL2 : (2 : ℝ) < (L : ℝ) ^ 2 := by nlinarith
    rw [div_lt_div_iff_of_pos_left hε₀ (by positivity) (by norm_num)]
    exact hL2

end Multiscale

end LatticeGauge
