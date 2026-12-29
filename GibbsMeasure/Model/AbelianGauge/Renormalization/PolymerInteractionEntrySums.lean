/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionMixedPlacements

/-!
# The entry sums of the marked coarse kernels, and the clause at the zero probe

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18551-18761).

* `AbelianGauge.sum_sum_norm_mul_setDistWeight_le_of_chain`: the weighted entry sums of a first
  coarse derivative (l.18633-18639), in the form of the premises `hA₁N`, `hA₁ρ` of
  `treeNorms_polymerInteraction_le_of_mixedSplit`, from the row and column majorants of
  eq:interacting-coarse-first (l.17472-17474) at `E = e^{-γ d}`, a REDUCTION.
* `AbelianGauge.sum_sum_norm_le_of_mixedChain`: the entry sum of a mixed coarse derivative
  (l.18703-18708), in the form of the premise `hA₂`, from the row majorant of
  eq:interacting-coarse-mixed (l.17481-17488), a REDUCTION.
* `AbelianGauge.eq_zero_of_hasDerivAt_repr_of_forall_eq`,
  `AbelianGauge.eq_zero_of_hasDerivAt_repr_of_forall_eq_update`: the clause at the zero probe
  (l.18547-18548, l.18757-18758): the marked derivatives of an element that does not depend on
  the marks vanish, in one mark and in two.
-/

@[expose] public section

noncomputable section

open Function Filter Topology Finset Module ExteriorAlgebra

namespace AbelianGauge

/-- **The weighted entry sums of a first coarse derivative, a REDUCTION** (QED3.tex 31a47c5,
proof of prop:interacting-differentiated-norms, l.18633-18639). PREMISES, named first: the row and
the column majorants of the entries `A j j'` (`j, j'` the coarse generators, `π' j` the coarse site
of `j`) by the chains of eq:interacting-coarse-first (l.17472-17474) at `E = e^{-γ d}`, with
`C = 226 (C^F)²` (the entries of the coarse kernel as those of `∂_c D_*`, stated on the entries);
at most four generators at a site; the distance `d(j, P_c)` a function of the site of `j`, at most
`d(y, z)` for `z ∈ P_c`; `ϑ ≤ γ/2`; the lattice sum at the rate `γ/2` (l.17444-17447) for a
symmetric `d ≥ 0`; `|P_c| ≤ p_β`; `C s_F² ≤ C_K` (l.17441: `C_K = 226 𝒮²`, `𝒮 = C^F s_F`).
CONCLUSION: `∑_{j, j'} |A j j'| w_{P_c}({j, j'}) ≤ 4 C_K ε_c p_β`, and the sum over the pairs
through any generator is `≤ 4 C_K ε_c` (met with `2 C_K ε_c`): the premises `hA₁N`, `hA₁ρ` of
`treeNorms_polymerInteraction_le_of_mixedSplit` at `A = ∂_c K`. -/
theorem sum_sum_norm_mul_setDistWeight_le_of_chain {J Z : Type*} [Fintype J] [DecidableEq J]
    [Fintype Z] [DecidableEq Z] (A : J → J → ℂ) (π' : J → Z) (dP : J → ℕ) (dPs : Z → ℕ)
    (dY : Z → Z → ℝ) (Pc : Finset Z) {ϑ γ C εc sF CK pβ : ℝ} (hϑ : 0 ≤ ϑ) (hϑγ : ϑ ≤ γ / 2)
    (hC : 0 ≤ C) (hεc : 0 ≤ εc) (hsF0 : 0 ≤ sF) (hdY0 : ∀ x y, 0 ≤ dY x y)
    (hdYs : ∀ x y, dY x y = dY y x) (hsumY : ∀ x, ∑ y, Real.exp (-(γ / 2 * dY x y)) ≤ sF)
    (hfib : ∀ y, ((univ.filter fun j ↦ π' j = y).card : ℝ) ≤ 4)
    (hdPs : ∀ j, dP j = dPs (π' j)) (hdPz : ∀ y, ∀ z ∈ Pc, (dPs y : ℝ) ≤ dY y z)
    (hrow : ∀ j y', ∑ j' ∈ univ.filter (fun j' ↦ π' j' = y'), ‖A j j'‖ ≤
      C * εc * ∑ z ∈ Pc, Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z y')))
    (hcol : ∀ j' y, ∑ j ∈ univ.filter (fun j ↦ π' j = y), ‖A j j'‖ ≤
      C * εc * ∑ z ∈ Pc, Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z (π' j'))))
    (hPc : (Pc.card : ℝ) ≤ pβ) (hCK : C * sF ^ 2 ≤ CK) :
    ∑ j, ∑ j', ‖A j j'‖ * setDistWeight ϑ dP {j, j'} ≤ 4 * CK * εc * pβ ∧
    ∀ u, ∑ j, ∑ j',
      (if u = j ∨ u = j' then ‖A j j'‖ * setDistWeight ϑ dP {j, j'} else 0) ≤ 4 * CK * εc := by
  have he : ∀ u : ℝ, 0 ≤ Real.exp u := fun u ↦ (Real.exp_pos u).le
  have hCε : 0 ≤ C * εc := mul_nonneg hC hεc
  have hCK0 : 0 ≤ CK := (mul_nonneg hC (sq_nonneg sF)).trans hCK
  have hsub : ∀ (S : Finset Z) (x : Z), ∑ z ∈ S, Real.exp (-(γ / 2 * dY x z)) ≤ sF :=
    fun S x ↦ (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun z _ _ ↦ he _).trans (hsumY x)
  have hsumY' : ∀ x, ∑ y, Real.exp (-(γ / 2 * dY y x)) ≤ sF := fun x ↦
    (sum_congr rfl fun y _ ↦ by rw [hdYs]).trans_le (hsumY x)
  have hw : ∀ j j', setDistWeight ϑ dP {j, j'} ≤
      Real.exp (ϑ * dPs (π' j)) * Real.exp (ϑ * dPs (π' j')) := by
    intro j j'
    rw [setDistWeight, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hϑ
    have hs : ({j, j'} : Finset J).sup dP ≤ dPs (π' j) + dPs (π' j') := by
      refine Finset.sup_le fun i hi ↦ ?_
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hdPs]
        omega
      · rw [Finset.mem_singleton.1 hi, hdPs]
        omega
    exact_mod_cast hs
  have hdz : ∀ y, ∀ z ∈ Pc, Real.exp (ϑ * dPs y) ≤ Real.exp (ϑ * dY y z) := fun y z hz ↦
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hdPz y z hz) hϑ)
  have habs : ∀ x z, Real.exp (ϑ * dY x z) * Real.exp (-(γ * dY x z)) ≤
      Real.exp (-(γ / 2 * dY x z)) := fun x z ↦ by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hϑγ (hdY0 x z)]
  have hfibsum : ∀ g : Z → ℝ, (∀ y, 0 ≤ g y) → ∑ j, g (π' j) ≤ 4 * ∑ y, g y := by
    intro g hg
    calc ∑ j, g (π' j) = ∑ y, ∑ j ∈ univ.filter (fun j ↦ π' j = y), g (π' j) :=
          (sum_fiberwise univ π' _).symm
      _ = ∑ y, ((univ.filter fun j ↦ π' j = y).card : ℝ) * g y := by
          refine sum_congr rfl fun y _ ↦ ?_
          have h1 : ∑ j ∈ univ.filter (fun j ↦ π' j = y), g (π' j) =
              ∑ j ∈ univ.filter (fun j ↦ π' j = y), g y :=
            sum_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2]
          rw [h1, sum_const, nsmul_eq_mul]
      _ ≤ ∑ y, 4 * g y := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hfib y) (hg y)
      _ = 4 * ∑ y, g y := by rw [mul_sum]
  have hrowW : ∀ j, ∑ j', ‖A j j'‖ * setDistWeight ϑ dP {j, j'} ≤
      C * εc * sF * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dY (π' j) z)) := by
    intro j
    calc ∑ j', ‖A j j'‖ * setDistWeight ϑ dP {j, j'}
        ≤ ∑ j', ‖A j j'‖ * (Real.exp (ϑ * dPs (π' j)) * Real.exp (ϑ * dPs (π' j'))) :=
          sum_le_sum fun j' _ ↦ mul_le_mul_of_nonneg_left (hw j j') (norm_nonneg _)
      _ = ∑ y', ∑ j' ∈ univ.filter (fun j' ↦ π' j' = y'),
          ‖A j j'‖ * (Real.exp (ϑ * dPs (π' j)) * Real.exp (ϑ * dPs (π' j'))) :=
          (sum_fiberwise univ π' _).symm
      _ = ∑ y', Real.exp (ϑ * dPs (π' j)) * Real.exp (ϑ * dPs y') *
          ∑ j' ∈ univ.filter (fun j' ↦ π' j' = y'), ‖A j j'‖ := by
          refine sum_congr rfl fun y' _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun j' hj' ↦ by rw [(mem_filter.1 hj').2]; ring
      _ ≤ ∑ y', Real.exp (ϑ * dPs (π' j)) * Real.exp (ϑ * dPs y') * (C * εc *
          ∑ z ∈ Pc, Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z y'))) :=
          sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (hrow j y') (mul_nonneg (he _) (he _))
      _ ≤ ∑ y', C * εc * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dY (π' j) z)) *
          Real.exp (-(γ / 2 * dY z y')) := by
          refine sum_le_sum fun y' _ ↦ ?_
          rw [mul_left_comm, mul_sum]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz ↦ ?_) hCε
          have h2 : Real.exp (ϑ * dPs y') ≤ Real.exp (ϑ * dY z y') :=
            (hdz y' z hz).trans_eq (by rw [hdYs])
          calc Real.exp (ϑ * dPs (π' j)) * Real.exp (ϑ * dPs y') *
                (Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z y')))
              = (Real.exp (ϑ * dPs (π' j)) * Real.exp (-(γ * dY (π' j) z))) *
                (Real.exp (ϑ * dPs y') * Real.exp (-(γ * dY z y'))) := by ring
            _ ≤ Real.exp (-(γ / 2 * dY (π' j) z)) * Real.exp (-(γ / 2 * dY z y')) :=
                mul_le_mul ((mul_le_mul_of_nonneg_right (hdz _ z hz) (he _)).trans (habs _ _))
                  ((mul_le_mul_of_nonneg_right h2 (he _)).trans (habs _ _))
                  (mul_nonneg (he _) (he _)) (he _)
      _ = C * εc * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dY (π' j) z)) *
          ∑ y', Real.exp (-(γ / 2 * dY z y')) := by
          rw [← mul_sum, sum_comm]
          congr 1
          exact sum_congr rfl fun z _ ↦ by rw [mul_sum]
      _ ≤ C * εc * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dY (π' j) z)) * sF :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_left (hsumY z) (he _)) hCε
      _ = C * εc * sF * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dY (π' j) z)) := by
          rw [← sum_mul]
          ring
  have hcolW : ∀ j', ∑ j, ‖A j j'‖ * setDistWeight ϑ dP {j, j'} ≤
      C * εc * sF * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dY z (π' j'))) := by
    intro j'
    calc ∑ j, ‖A j j'‖ * setDistWeight ϑ dP {j, j'}
        ≤ ∑ j, ‖A j j'‖ * (Real.exp (ϑ * dPs (π' j)) * Real.exp (ϑ * dPs (π' j'))) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw j j') (norm_nonneg _)
      _ = ∑ y, ∑ j ∈ univ.filter (fun j ↦ π' j = y),
          ‖A j j'‖ * (Real.exp (ϑ * dPs (π' j)) * Real.exp (ϑ * dPs (π' j'))) :=
          (sum_fiberwise univ π' _).symm
      _ = ∑ y, Real.exp (ϑ * dPs y) * Real.exp (ϑ * dPs (π' j')) *
          ∑ j ∈ univ.filter (fun j ↦ π' j = y), ‖A j j'‖ := by
          refine sum_congr rfl fun y _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2]; ring
      _ ≤ ∑ y, Real.exp (ϑ * dPs y) * Real.exp (ϑ * dPs (π' j')) * (C * εc *
          ∑ z ∈ Pc, Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z (π' j')))) :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hcol j' y) (mul_nonneg (he _) (he _))
      _ ≤ ∑ y, C * εc * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dY y z)) *
          Real.exp (-(γ / 2 * dY z (π' j'))) := by
          refine sum_le_sum fun y _ ↦ ?_
          rw [mul_left_comm, mul_sum]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz ↦ ?_) hCε
          have h2 : Real.exp (ϑ * dPs (π' j')) ≤ Real.exp (ϑ * dY z (π' j')) :=
            (hdz (π' j') z hz).trans_eq (by rw [hdYs])
          calc Real.exp (ϑ * dPs y) * Real.exp (ϑ * dPs (π' j')) *
                (Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z (π' j'))))
              = (Real.exp (ϑ * dPs y) * Real.exp (-(γ * dY y z))) *
                (Real.exp (ϑ * dPs (π' j')) * Real.exp (-(γ * dY z (π' j')))) := by ring
            _ ≤ Real.exp (-(γ / 2 * dY y z)) * Real.exp (-(γ / 2 * dY z (π' j'))) :=
                mul_le_mul ((mul_le_mul_of_nonneg_right (hdz y z hz) (he _)).trans (habs _ _))
                  ((mul_le_mul_of_nonneg_right h2 (he _)).trans (habs _ _))
                  (mul_nonneg (he _) (he _)) (he _)
      _ = C * εc * ∑ z ∈ Pc, (∑ y, Real.exp (-(γ / 2 * dY y z))) *
          Real.exp (-(γ / 2 * dY z (π' j'))) := by
          rw [← mul_sum, sum_comm]
          congr 1
          exact sum_congr rfl fun z _ ↦ by rw [sum_mul]
      _ ≤ C * εc * ∑ z ∈ Pc, sF * Real.exp (-(γ / 2 * dY z (π' j'))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_right (hsumY' z) (he _)) hCε
      _ = C * εc * sF * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dY z (π' j'))) := by
          rw [← mul_sum]
          ring
  have hrow1 : ∀ j, ∑ j', ‖A j j'‖ * setDistWeight ϑ dP {j, j'} ≤ C * εc * sF * sF :=
    fun j ↦ (hrowW j).trans (mul_le_mul_of_nonneg_left (hsub Pc (π' j)) (mul_nonneg hCε hsF0))
  have hcol1 : ∀ j', ∑ j, ‖A j j'‖ * setDistWeight ϑ dP {j, j'} ≤ C * εc * sF * sF := by
    intro j'
    refine (hcolW j').trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCε hsF0))
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ Pc) fun z _ _ ↦ he _).trans
      (hsumY' (π' j'))
  refine ⟨?_, fun u ↦ ?_⟩
  · calc ∑ j, ∑ j', ‖A j j'‖ * setDistWeight ϑ dP {j, j'}
        ≤ ∑ j, C * εc * sF * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dY (π' j) z)) :=
          sum_le_sum fun j _ ↦ hrowW j
      _ = C * εc * sF * ∑ z ∈ Pc, ∑ j, Real.exp (-(γ / 2 * dY (π' j) z)) := by
          rw [← mul_sum, sum_comm]
      _ ≤ C * εc * sF * ∑ _z ∈ Pc, 4 * sF := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ ?_) (mul_nonneg hCε hsF0)
          exact (hfibsum (fun y ↦ Real.exp (-(γ / 2 * dY y z))) fun y ↦ he _).trans
            (mul_le_mul_of_nonneg_left (hsumY' z) (by norm_num))
      _ = 4 * (C * sF ^ 2 * εc * (Pc.card : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ 4 * (CK * εc * pβ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hCK hεc) hPc (Nat.cast_nonneg _)
            (mul_nonneg hCK0 hεc)
      _ = 4 * CK * εc * pβ := by ring
  · have hf0 : ∀ j j', 0 ≤ ‖A j j'‖ * setDistWeight ϑ dP {j, j'} := fun j j' ↦
      mul_nonneg (norm_nonneg _) (zero_le_one.trans (one_le_setDistWeight hϑ dP _))
    have hite : ∀ j j',
        (if u = j ∨ u = j' then ‖A j j'‖ * setDistWeight ϑ dP {j, j'} else 0) ≤
          (if u = j then ‖A j j'‖ * setDistWeight ϑ dP {j, j'} else 0) +
            (if u = j' then ‖A j j'‖ * setDistWeight ϑ dP {j, j'} else 0) := by
      intro j j'
      by_cases h1 : u = j
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]
        refine le_add_of_nonneg_right ?_
        by_cases h2 : u = j'
        · rw [ite_eq_left h2]
          exact hf0 j j'
        · rw [ite_eq_right h2]
      · by_cases h2 : u = j'
        · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
        · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero]
    calc ∑ j, ∑ j', (if u = j ∨ u = j' then ‖A j j'‖ * setDistWeight ϑ dP {j, j'} else 0)
        ≤ ∑ j, ∑ j', ((if u = j then ‖A j j'‖ * setDistWeight ϑ dP {j, j'} else 0) +
          (if u = j' then ‖A j j'‖ * setDistWeight ϑ dP {j, j'} else 0)) :=
          sum_le_sum fun j _ ↦ sum_le_sum fun j' _ ↦ hite j j'
      _ = ∑ j', ‖A u j'‖ * setDistWeight ϑ dP {u, j'} +
          ∑ j, ‖A j u‖ * setDistWeight ϑ dP {j, u} := by
          simp only [sum_add_distrib]
          congr 1
          · rw [sum_comm]
            simp only [sum_ite_eq, mem_univ, ite_true]
          · simp only [sum_ite_eq, mem_univ, ite_true]
      _ ≤ C * εc * sF * sF + C * εc * sF * sF := add_le_add (hrow1 u) (hcol1 u)
      _ ≤ 4 * CK * εc := by
          have h1 := mul_le_mul_of_nonneg_right hCK hεc
          linarith only [h1, mul_nonneg hCK0 hεc]

/-- **The entry sum of a mixed coarse derivative, a REDUCTION** (QED3.tex 31a47c5, proof of
prop:interacting-differentiated-norms, l.18703-18708). PREMISES, named first: the row majorant of
the entries `A j j'` by the two ordered chains of eq:interacting-coarse-mixed (l.17481-17488) at
`E = e^{-γ d}` through `P_c` and `P_{c'}`; at most four generators at a site; `d(z, z') ≥ d_sep`
for `z ∈ P_c`, `z' ∈ P_{c'}` (l.18529); the lattice sum at the rate `γ/2` (l.17444-17447) for a
symmetric `d ≥ 0`; `|P_c| ≤ p_β`; `ε_c, ε_{c'} ≤ q_x`. CONCLUSION:
`∑_{j, j'} |A j j'| ≤ 8 C_H² s_F³ p_β q_x² e^{-(γ/2) d_sep}`: the premise `hA₂` of
`treeNorms_polymerInteraction_le_of_mixedSplit` at `A = ∂_c ∂_{c'} K`. -/
theorem sum_sum_norm_le_of_mixedChain {J Z : Type*} [Fintype J] [Fintype Z] [DecidableEq Z]
    (A : J → J → ℂ) (π' : J → Z) (dY : Z → Z → ℝ) (Pc Pc' : Finset Z)
    {γ CH εc εc' sF pβ qx dsep : ℝ} (hγ : 0 ≤ γ) (hεc : 0 ≤ εc) (hεc' : 0 ≤ εc') (hsF0 : 0 ≤ sF)
    (hdY0 : ∀ x y, 0 ≤ dY x y) (hdYs : ∀ x y, dY x y = dY y x)
    (hsumY : ∀ x, ∑ y, Real.exp (-(γ / 2 * dY x y)) ≤ sF)
    (hfib : ∀ y, ((univ.filter fun j ↦ π' j = y).card : ℝ) ≤ 4)
    (hrow : ∀ j y', ∑ j' ∈ univ.filter (fun j' ↦ π' j' = y'), ‖A j j'‖ ≤
      CH ^ 2 * εc * εc' * ∑ z ∈ Pc, ∑ z' ∈ Pc',
        (Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z z')) *
            Real.exp (-(γ * dY z' y')) +
          Real.exp (-(γ * dY (π' j) z')) * Real.exp (-(γ * dY z' z)) *
            Real.exp (-(γ * dY z y'))))
    (hsep : ∀ z ∈ Pc, ∀ z' ∈ Pc', dsep ≤ dY z z') (hPc : (Pc.card : ℝ) ≤ pβ)
    (hqc : εc ≤ qx) (hqc' : εc' ≤ qx) :
    ∑ j, ∑ j', ‖A j j'‖ ≤ 8 * CH ^ 2 * sF ^ 3 * pβ * qx ^ 2 * Real.exp (-(γ / 2 * dsep)) := by
  have he : ∀ u : ℝ, 0 ≤ Real.exp u := fun u ↦ (Real.exp_pos u).le
  have hK : 0 ≤ CH ^ 2 * εc * εc' := mul_nonneg (mul_nonneg (sq_nonneg CH) hεc) hεc'
  have hqx0 : 0 ≤ qx := hεc.trans hqc
  have hrowγ : ∀ x, ∑ y, Real.exp (-(γ * dY x y)) ≤ sF := fun x ↦
    (sum_le_sum fun y _ ↦ Real.exp_le_exp.2 (by nlinarith [mul_nonneg hγ (hdY0 x y)])).trans
      (hsumY x)
  have hcolγ : ∀ x, ∑ y, Real.exp (-(γ * dY y x)) ≤ sF := fun x ↦
    (sum_congr rfl fun y _ ↦ by rw [hdYs]).trans_le (hrowγ x)
  have hsub : ∀ (S : Finset Z) (x : Z), ∑ z ∈ S, Real.exp (-(γ / 2 * dY x z)) ≤ sF :=
    fun S x ↦ (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun z _ _ ↦ he _).trans (hsumY x)
  have hfibsum : ∀ g : Z → ℝ, (∀ y, 0 ≤ g y) → ∑ j, g (π' j) ≤ 4 * ∑ y, g y := by
    intro g hg
    calc ∑ j, g (π' j) = ∑ y, ∑ j ∈ univ.filter (fun j ↦ π' j = y), g (π' j) :=
          (sum_fiberwise univ π' _).symm
      _ = ∑ y, ((univ.filter fun j ↦ π' j = y).card : ℝ) * g y := by
          refine sum_congr rfl fun y _ ↦ ?_
          have h1 : ∑ j ∈ univ.filter (fun j ↦ π' j = y), g (π' j) =
              ∑ j ∈ univ.filter (fun j ↦ π' j = y), g y :=
            sum_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2]
          rw [h1, sum_const, nsmul_eq_mul]
      _ ≤ ∑ y, 4 * g y := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hfib y) (hg y)
      _ = 4 * ∑ y, g y := by rw [mul_sum]
  have hswap : ∀ F : Z → Z → Z → ℝ, ∑ y, ∑ z ∈ Pc, ∑ z' ∈ Pc', F y z z' =
      ∑ z ∈ Pc, ∑ z' ∈ Pc', ∑ y, F y z z' := fun F ↦
    sum_comm.trans (sum_congr rfl fun z _ ↦ sum_comm)
  have hzz : ∀ z ∈ Pc, ∀ z' ∈ Pc', Real.exp (-(γ * dY z z')) ≤
      Real.exp (-(γ / 2 * dsep)) * Real.exp (-(γ / 2 * dY z z')) := by
    intro z hz z' hz'
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (hsep z hz z' hz') hγ]
  have hΦ : ∀ j, ∑ j', ‖A j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z ∈ Pc, ∑ z' ∈ Pc',
      sF * (Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z z')) +
        Real.exp (-(γ * dY (π' j) z')) * Real.exp (-(γ * dY z' z))) := by
    intro j
    calc ∑ j', ‖A j j'‖ = ∑ y', ∑ j' ∈ univ.filter (fun j' ↦ π' j' = y'), ‖A j j'‖ :=
          (sum_fiberwise univ π' _).symm
      _ ≤ ∑ y', CH ^ 2 * εc * εc' * ∑ z ∈ Pc, ∑ z' ∈ Pc',
          (Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z z')) *
              Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (π' j) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y'))) := sum_le_sum fun y' _ ↦ hrow j y'
      _ = CH ^ 2 * εc * εc' * ∑ z ∈ Pc, ∑ z' ∈ Pc', ∑ y',
          (Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z z')) *
              Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (π' j) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y'))) := by
          rw [← mul_sum]
          congr 1
          exact hswap _
      _ ≤ CH ^ 2 * εc * εc' * ∑ z ∈ Pc, ∑ z' ∈ Pc',
          sF * (Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z z')) +
            Real.exp (-(γ * dY (π' j) z')) * Real.exp (-(γ * dY z' z))) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ sum_le_sum fun z' _ ↦ ?_) hK
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          have h1 := mul_le_mul_of_nonneg_left (hrowγ z')
            (mul_nonneg (he (-(γ * dY (π' j) z))) (he (-(γ * dY z z'))))
          have h2 := mul_le_mul_of_nonneg_left (hrowγ z)
            (mul_nonneg (he (-(γ * dY (π' j) z'))) (he (-(γ * dY z' z))))
          linarith only [h1, h2]
  have hΨ : ∀ y, 0 ≤ ∑ z ∈ Pc, ∑ z' ∈ Pc',
      sF * (Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z z')) +
        Real.exp (-(γ * dY y z')) * Real.exp (-(γ * dY z' z))) := fun y ↦
    sum_nonneg fun z _ ↦ sum_nonneg fun z' _ ↦ mul_nonneg hsF0
      (add_nonneg (mul_nonneg (he _) (he _)) (mul_nonneg (he _) (he _)))
  have hsumΨ : ∑ y, ∑ z ∈ Pc, ∑ z' ∈ Pc',
      sF * (Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z z')) +
        Real.exp (-(γ * dY y z')) * Real.exp (-(γ * dY z' z))) ≤
      2 * sF ^ 3 * Real.exp (-(γ / 2 * dsep)) * (Pc.card : ℝ) := by
    refine (hswap _).trans_le ?_
    calc ∑ z ∈ Pc, ∑ z' ∈ Pc', ∑ y,
          sF * (Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z z')) +
            Real.exp (-(γ * dY y z')) * Real.exp (-(γ * dY z' z)))
        ≤ ∑ z ∈ Pc, ∑ z' ∈ Pc',
          2 * sF ^ 2 * Real.exp (-(γ / 2 * dsep)) * Real.exp (-(γ / 2 * dY z z')) := by
          refine sum_le_sum fun z hz ↦ sum_le_sum fun z' hz' ↦ ?_
          rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul]
          have h4 : Real.exp (-(γ * dY z' z)) = Real.exp (-(γ * dY z z')) := by rw [hdYs]
          rw [h4]
          have h1 := mul_le_mul_of_nonneg_right (hcolγ z) (he (-(γ * dY z z')))
          have h2 := mul_le_mul_of_nonneg_right (hcolγ z') (he (-(γ * dY z z')))
          calc sF * ((∑ y, Real.exp (-(γ * dY y z))) * Real.exp (-(γ * dY z z')) +
                (∑ y, Real.exp (-(γ * dY y z'))) * Real.exp (-(γ * dY z z')))
              ≤ sF * (sF * Real.exp (-(γ * dY z z')) + sF * Real.exp (-(γ * dY z z'))) :=
                mul_le_mul_of_nonneg_left (add_le_add h1 h2) hsF0
            _ = 2 * sF ^ 2 * Real.exp (-(γ * dY z z')) := by ring
            _ ≤ 2 * sF ^ 2 * (Real.exp (-(γ / 2 * dsep)) * Real.exp (-(γ / 2 * dY z z'))) :=
                mul_le_mul_of_nonneg_left (hzz z hz z' hz') (by positivity)
            _ = 2 * sF ^ 2 * Real.exp (-(γ / 2 * dsep)) * Real.exp (-(γ / 2 * dY z z')) := by
                ring
      _ ≤ ∑ _z ∈ Pc, 2 * sF ^ 2 * Real.exp (-(γ / 2 * dsep)) * sF := by
          refine sum_le_sum fun z _ ↦ ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hsub Pc' z) (by positivity)
      _ = 2 * sF ^ 3 * Real.exp (-(γ / 2 * dsep)) * (Pc.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
          ring
  have hεε : εc * εc' * (Pc.card : ℝ) ≤ qx ^ 2 * pβ := by
    have h := mul_le_mul hqc hqc' hεc' hqx0
    rw [← sq] at h
    exact mul_le_mul h hPc (Nat.cast_nonneg _) (sq_nonneg qx)
  calc ∑ j, ∑ j', ‖A j j'‖
      ≤ ∑ j, CH ^ 2 * εc * εc' * ∑ z ∈ Pc, ∑ z' ∈ Pc',
          sF * (Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z z')) +
            Real.exp (-(γ * dY (π' j) z')) * Real.exp (-(γ * dY z' z))) :=
        sum_le_sum fun j _ ↦ hΦ j
    _ = CH ^ 2 * εc * εc' * ∑ j, ∑ z ∈ Pc, ∑ z' ∈ Pc',
          sF * (Real.exp (-(γ * dY (π' j) z)) * Real.exp (-(γ * dY z z')) +
            Real.exp (-(γ * dY (π' j) z')) * Real.exp (-(γ * dY z' z))) := by
        rw [← mul_sum]
    _ ≤ CH ^ 2 * εc * εc' * (4 * ∑ y, ∑ z ∈ Pc, ∑ z' ∈ Pc',
          sF * (Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z z')) +
            Real.exp (-(γ * dY y z')) * Real.exp (-(γ * dY z' z)))) :=
        mul_le_mul_of_nonneg_left (hfibsum (fun y ↦ ∑ z ∈ Pc, ∑ z' ∈ Pc',
          sF * (Real.exp (-(γ * dY y z)) * Real.exp (-(γ * dY z z')) +
            Real.exp (-(γ * dY y z')) * Real.exp (-(γ * dY z' z)))) hΨ) hK
    _ ≤ CH ^ 2 * εc * εc' * (4 * (2 * sF ^ 3 * Real.exp (-(γ / 2 * dsep)) * (Pc.card : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumΨ (by norm_num)) hK
    _ = 8 * CH ^ 2 * sF ^ 3 * Real.exp (-(γ / 2 * dsep)) * (εc * εc' * (Pc.card : ℝ)) := by
        ring
    _ ≤ 8 * CH ^ 2 * sF ^ 3 * Real.exp (-(γ / 2 * dsep)) * (qx ^ 2 * pβ) :=
        mul_le_mul_of_nonneg_left hεε (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (sq_nonneg CH)) (pow_nonneg hsF0 3)) (he _))
    _ = 8 * CH ^ 2 * sF ^ 3 * pβ * qx ^ 2 * Real.exp (-(γ / 2 * dsep)) := by ring

/-- **The clause at the zero probe, one mark** (QED3.tex 31a47c5
prop:interacting-differentiated-norms, l.18547-18548; proof l.18757-18758): if `V(u) = V(t)` for
every mark `u` (no mark dependence) and the coefficients of `z ↦ V(t with t_c = z)` have the
derivatives of those of `x` at `t_c`, then `x = 0`. -/
theorem eq_zero_of_hasDerivAt_repr_of_forall_eq {M I C : Type*} [AddCommGroup M] [Module ℂ M]
    [LinearOrder I] [DecidableEq C] (b : Basis I ℂ M) {V : (C → ℂ) → ExteriorAlgebra ℂ M}
    {t : C → ℂ} (hV : ∀ u, V u = V t) (c : C) {x : ExteriorAlgebra ℂ M}
    (hx : ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (V (update t c z)) S)
      (b.ExteriorAlgebra.repr x S) (t c)) : x = 0 := by
  have h : ∀ S, b.ExteriorAlgebra.repr x S = 0 := fun S ↦ by
    have hf : (fun z ↦ b.ExteriorAlgebra.repr (V (update t c z)) S) =
        fun _ ↦ b.ExteriorAlgebra.repr (V t) S :=
      funext fun z ↦ congrArg (fun v ↦ b.ExteriorAlgebra.repr v S) (hV _)
    have hc : HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (V (update t c z)) S) 0 (t c) := by
      rw [hf]
      exact hasDerivAt_const (t c) _
    exact (hx S).unique hc
  exact b.ExteriorAlgebra.repr.injective (by ext S; simp [h S])

/-- **The clause at the zero probe, two marks** (QED3.tex 31a47c5
prop:interacting-differentiated-norms, l.18547-18548; proof l.18757-18758): if `V(u) = V(t)` for
every mark `u`, `c ≠ c'`, `D(w)` is the `t_c`-derivative of `V` at `t_{c'} = w` for `w` near
`t_{c'}` (coefficientwise) and `x` is the `t_{c'}`-derivative of `D` at `t_{c'}`, then `x = 0`. -/
theorem eq_zero_of_hasDerivAt_repr_of_forall_eq_update {M I C : Type*} [AddCommGroup M]
    [Module ℂ M] [LinearOrder I] [DecidableEq C] (b : Basis I ℂ M)
    {V : (C → ℂ) → ExteriorAlgebra ℂ M} {t : C → ℂ} (hV : ∀ u, V u = V t) {c c' : C}
    (hcc : c ≠ c') {D : ℂ → ExteriorAlgebra ℂ M}
    (hD : ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt
      (fun z ↦ b.ExteriorAlgebra.repr (V (update (update t c' w) c z)) S)
      (b.ExteriorAlgebra.repr (D w) S) (t c))
    {x : ExteriorAlgebra ℂ M}
    (hx : ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (D w) S)
      (b.ExteriorAlgebra.repr x S) (t c')) : x = 0 := by
  have hD0 : ∀ᶠ w in 𝓝 (t c'), D w = 0 := hD.mono fun w hw ↦ by
    have hw' : ∀ S, HasDerivAt
        (fun z ↦ b.ExteriorAlgebra.repr (V (update (update t c' w) c z)) S)
        (b.ExteriorAlgebra.repr (D w) S) ((update t c' w) c) := by
      rw [update_of_ne hcc]
      exact hw
    exact eq_zero_of_hasDerivAt_repr_of_forall_eq b (fun u ↦ (hV u).trans (hV _).symm) c hw'
  have h : ∀ S, b.ExteriorAlgebra.repr x S = 0 := fun S ↦ by
    have hc : HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (D w) S) 0 (t c') :=
      (hasDerivAt_const (t c') (0 : ℂ)).congr_of_eventuallyEq
        (hD0.mono fun w hw ↦ by simp [hw])
    exact (hx S).unique hc
  exact b.ExteriorAlgebra.repr.injective (by ext S; simp [h S])

end AbelianGauge
