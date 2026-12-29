/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnStencil
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariant
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowChain
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnCompare

/-!
# The new averages on every retained bond are analytic at the background

On the regularity class at a small constant plaquette threshold, with `Ω₀` the whole torus,
the new average of the twisted field `exp (i Y) U` on every retained bond is analytic in `Y`
at `0`, entering and leaving bonds included. A retained bond has a fine corner of layer at
least `K - i` (`exists_towerCorner_le_layer_of_mem_retainedBonds`, CMP 99 (1985), 75,
(1.12)–(1.13)). Its cone lies near that corner, so the loops of the cone are small
(`Multiscale.norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_layer`), and the cone
form `analyticAt_coe_towerNewAverage_apply_of_cone` applies. The threshold depends only on
`d`, `L` and the algebra.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The new averages on the retained bonds are analytic at the background, from the class**:
for `2 ≤ L` there is `ε > 0`, depending on `d`, `L` and the algebra, such that on every torus
with `2 ((2 d + 3) L + 1) ≤ L N`, for a domain sequence with `Ω₀` the whole torus and
separation `ϱ ≥ 2 (d + 1) (3 (d + 2) + 5 L + 2) L`, every member `U` of the regularity class at
a constant plaquette threshold `α ≤ ε` and every retained bond `b` of level `i`, the map
`Y ↦ Ū^{K-i}_{new}(exp (i Y) U)(b)` is analytic at `0`. -/
theorem exists_analyticAt_coe_towerNewAverage_apply_of_mem_retainedBonds (A : Type*)
    [CStarAlgebra A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > 0, ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      2 * (((Fintype.card ι : ℝ) + 1) * (3 * ((Fintype.card ι : ℝ) + 2) + 5 * L + 2)) * L ≤
        ϱ →
      IsDomainSequence L N K M ϱ Ω → Ω 0 = Finset.univ →
      ∀ {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
        LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {α : ℝ} {εl : ℕ → ℝ}
        {Yr : Set (ι → ZMod (towerSize L N K))},
      (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Yr → 0 ≤ α → α ≤ ε →
      ∀ {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A},
      U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Yr →
      ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
          (towerNewAverage contourFamily U (twistField U Y) i b.1 : A)) 0 := by
  obtain ⟨r, hr, harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 8 * ((Fintype.card ι : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  refine ⟨min ((1 / 3) / (κ * (L : ℝ) ^ 2)) ((r / 2) / (q * (L : ℝ) ^ 2)),
    lt_min (by positivity) (by positivity), ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ h0 S α εl Yr hY hα hαε U hU i b
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  obtain ⟨x₀, hx₀, hlay⟩ := exists_towerCorner_le_layer_of_mem_retainedBonds hΩ b.2
  have hε₀ : (0 : ℝ) ≤ (L : ℝ) ^ 2 * α := by positivity
  have hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * α) ≤ 1 / 3 := by
    rw [← hκ]
    have h := le_of_le_min_left hαε
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hq8 : 8 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * α) < r := by
    rw [← hq]
    have h := le_of_le_min_right hαε
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hplaq : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site x₀ ≤ (Fintype.card ι + 1) *
        (3 * ((Fintype.card ι + 2 : ℕ) : ℝ) + 5 * L + 2) * Multiscale.layerScale L K Ω x₀ →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        (L : ℝ) ^ 2 * α / Multiscale.layerScale L K Ω x₀ ^ 2 := by
    intro p hp
    refine norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_of_torusDist_le hΩ h0 hα hY
      hU (r₀ := (Fintype.card ι + 1) * (3 * ((Fintype.card ι + 2 : ℕ) : ℝ) + 5 * L + 2))
      (by positivity) ?_ x₀ p hp
    push_cast
    linarith
  have hloop : ∀ t, (i : ℕ) ≤ t → t < K →
      ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
        (torusBlockCenter L (towerSize L N t) c'.site)
        (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r := by
    intro t hit htK c' h1 _ τ hτ
    have hd : torusDist c'.site (towerIndex L N K t x₀) ≤
        ((Fintype.card ι : ℝ) + 2) * (L : ℝ) ^ (t - i) - Fintype.card ι := by
      rcases hx₀ with rfl | rfl
      · refine (torusDist_towerIndex_towerCorner_le_of_mem hit htK.le b.1 h1).trans ?_
        have : (0 : ℝ) ≤ (L : ℝ) ^ (t - i) := by positivity
        linarith
      · have h := torusDist_towerIndex_towerCorner_le_of_mem_of_le hit htK.le
          ⟨b.1.site + Pi.single b.1.dir 1, b.1.dir⟩ b.1 (σ := 1)
          (torusDist_add_single_le _ _) h1
        refine h.trans (le_of_eq ?_)
        ring
    have hpow : (L : ℝ) ^ (t - i) ≤ (L : ℝ) ^ (t - (K - Multiscale.layer K Ω x₀)) :=
      pow_le_pow_right₀ hL1 (by omega)
    have hb := Multiscale.norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_layer
      (A := A) hL hN le_rfl Ω U hε₀ hC (s := Fintype.card ι + 2) x₀ hplaq (by omega) htK c'
      (by
        refine hd.trans ?_
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hpow
          (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) + 2)]) hτ
    exact hb.trans_lt hq8
  exact analyticAt_coe_towerNewAverage_apply_of_cone (fun hf h ↦ harg hf h)
    isContourChoice_contourFamily U b.1 hloop i hiK le_rfl b.1
    (by simp) (by simp)

end LatticeGauge

/-- info:
'LatticeGauge.exists_analyticAt_coe_towerNewAverage_apply_of_mem_retainedBonds' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_analyticAt_coe_towerNewAverage_apply_of_mem_retainedBonds
