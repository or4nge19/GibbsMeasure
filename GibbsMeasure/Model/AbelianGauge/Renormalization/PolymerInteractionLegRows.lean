/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The differentiated legs of the polymer interaction in row-sum form

QED3.tex 31a47c5, prop:interacting-local-insertions (l.17451-17503) and the proof of
prop:interacting-differentiated-norms (l.18651-18714): from the chain majorant of a differentiated
leg (eq:interacting-leg-first, second line, l.17494-17496) to its coefficient rows with the
weights of the proof and the lattice sum (l.17444-17447).

* `AbelianGauge.legDeriv_rows_le_of_chain`: the summed differentiated leg with the decay to `P_c⁺`
  (l.18665-18668), the same with `s_F²` (l.18686-18687) and the fixed differentiated leg
  (l.18679-18683), each with the weight `e^{ϑ d(X⁺, P_c)} e^{ϑ e_X(j)}`: the premises `hlegD`,
  `hlegD₂`, `hfixD` of `AbelianGauge.treeNorms_polymerInteraction_le_of_legs`.
* `AbelianGauge.sum_legDeriv_le_of_chain`: the summed differentiated leg at weight one with the
  decay `e^{-(γ/2) d(X⁺, P_c⁺)}` kept (l.18713-18714).
-/

@[expose] public section

noncomputable section

open Finset Module

namespace AbelianGauge

variable {R N J M I : Type*} [SeminormedCommRing R] [AddCommGroup N] [Module R N] [Fintype J]
  [AddCommGroup M] [Module R M]

/-- **The differentiated legs in row-sum form** (QED3.tex 31a47c5, eq:interacting-leg-first,
l.17494-17496, summed as in the proof of prop:interacting-differentiated-norms, l.18651-18689).
PREMISES, named first: the chain majorant of the leg derivative `g = ∂_c F` on the spin components
of a coarse site `y'` (l.17610-17616), `∑_{π' j = y'} |g(bᵢ)ⱼ| ≤
C_H ε_c ∑_k ∑_{z ∈ P_c⁺} E(w_k, z) E(z, y')`, `E = e^{-γ d}`, at the positions `w_k = pos i k` of
the fine generator `i` (`|pos(u)| ≤ 2`, l.17459: a pair of blocks, the first block twice for a
short pair); the comparisons for `w_k ∈ X⁺` (l.18555-18560) and `z ∈ P_c⁺` with
`d(P_c⁺, P_c) ≤ M + 1` (l.18661): `e_X(j) ≤ d(w_k, y'_j)`, `d(X⁺, P_c) ≤ d(w_k, z) + M + 1`,
`d(z, X⁺) ≤ d(w_k, z)`; the lattice sum `∑_y e^{-(γ/2) d(x, y)} ≤ s_F` (l.17444-17447 at the rate
`γ/2`); `d ≥ 0` with the triangle inequality; `0 ≤ ϑ ≤ γ/8`, `ϑ ≤ 1`, `ϑ M ≤ 1` (l.17788).
CONCLUSION: the summed differentiated leg
`e^{ϑ d(X⁺,P_c)} ∑ⱼ |g(bᵢ)ⱼ| e^{ϑ e_X(j)} ≤ 2e² C_H ε_c s_F ∑_{z ∈ P_c⁺} e^{-(γ/2) d(z, X⁺)}`
(l.18665-18668), the same sum at most `2e² C_H ε_c s_F²` (l.18686-18687) and the fixed
differentiated leg at most `2e² C_H ε_c s_F e^{-(γ/4) e_X(j)}` (l.18679-18683): the premises
`hlegD`, `hlegD₂`, `hfixD` of `treeNorms_polymerInteraction_le_of_legs` and
`treeNorms_legDeriv_le`. -/
theorem legDeriv_rows_le_of_chain {P Y : Type*} [Fintype Y] [DecidableEq Y] (b : Basis I R M)
    (b' : Basis J R N) (g : M →ₗ[R] N) (𝒳 : Finset P) (supp : P → Finset I) (eX : P → J → ℕ)
    (dXP : P → ℝ) (Pc : Finset Y) (dZ : Y → P → ℝ) (π' : J → Y) (pos : I → Fin 2 → Y)
    (d : Y → Y → ℝ) {ϑ γ M₀ CH εc sF : ℝ} (hϑ : 0 ≤ ϑ) (hϑγ : ϑ ≤ γ / 8) (hϑ1 : ϑ ≤ 1)
    (hϑM : ϑ * M₀ ≤ 1) (hCH : 0 ≤ CH) (hεc : 0 ≤ εc) (hd0 : ∀ x y, 0 ≤ d x y)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hsum : ∀ x, ∑ y, Real.exp (-(γ / 2 * d x y)) ≤ sF)
    (hmaj : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (g (b i)) j‖ ≤
        CH * εc * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z y')))
    (heX : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k j, (eX X j : ℝ) ≤ d (pos i k) (π' j))
    (hdXP : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc, dXP X ≤ d (pos i k) z + (M₀ + 1))
    (hdZ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc, dZ z X ≤ d (pos i k) z) :
    (∀ X ∈ 𝒳, ∀ i ∈ supp X, Real.exp (ϑ * dXP X) *
      ∑ j, ‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j) ≤
        2 * Real.exp 2 * CH * εc * sF * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X))) ∧
    (∀ X ∈ 𝒳, ∀ i ∈ supp X, Real.exp (ϑ * dXP X) *
      ∑ j, ‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ 2 * Real.exp 2 * CH * εc * sF ^ 2) ∧
    (∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ j, Real.exp (ϑ * dXP X) *
      (‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j)) ≤
        2 * Real.exp 2 * CH * εc * sF * Real.exp (-(γ / 4 * eX X j))) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hC0 : 0 ≤ CH * εc := mul_nonneg hCH hεc
  have hsF0 : ∀ x : Y, 0 ≤ sF := fun x ↦
    (sum_nonneg fun y _ ↦ (Real.exp_pos (-(γ / 2 * d x y))).le).trans (hsum x)
  have hPc : ∀ x : Y, ∑ z ∈ Pc, Real.exp (-(γ / 2 * d x z)) ≤ sF := fun x ↦
    (sum_le_sum_of_subset_of_nonneg (subset_univ Pc) fun z _ _ ↦ (Real.exp_pos _).le).trans
      (hsum x)
  -- one chain term of a summed leg
  have hterm : ∀ (x : ℝ) (w z y' : Y), x ≤ d w z + (M₀ + 1) →
      Real.exp (ϑ * x) * (Real.exp (-(γ * d w z)) * Real.exp (-(γ * d z y')) *
        Real.exp (ϑ * d w y')) ≤
        Real.exp 2 * (Real.exp (-(γ / 2 * d w z)) * Real.exp (-(γ / 2 * d z y'))) := by
    intro x w z y' hx
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hx hϑ, mul_le_mul_of_nonneg_left (htri w z y') hϑ,
      mul_le_mul_of_nonneg_right hϑγ (hd0 w z), mul_le_mul_of_nonneg_right hϑγ (hd0 z y'),
      mul_nonneg hγ0 (hd0 w z), mul_nonneg hγ0 (hd0 z y'), hϑM, hϑ1]
  -- one chain term of a fixed leg
  have hfterm : ∀ (x e : ℝ) (w z y' : Y), x ≤ d w z + (M₀ + 1) → e ≤ d w y' →
      Real.exp (ϑ * x) * (Real.exp (ϑ * e) *
        (Real.exp (-(γ * d w z)) * Real.exp (-(γ * d z y')))) ≤
        Real.exp 2 * Real.exp (-(γ / 4 * e)) * Real.exp (-(γ / 2 * d w z)) := by
    intro x e w z y' hx he
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hx hϑ, mul_le_mul_of_nonneg_left he hϑ,
      mul_le_mul_of_nonneg_left (htri w z y') hϑ, mul_le_mul_of_nonneg_left he hγ0,
      mul_le_mul_of_nonneg_left (htri w z y') hγ0, mul_le_mul_of_nonneg_right hϑγ (hd0 w z),
      mul_le_mul_of_nonneg_right hϑγ (hd0 z y'), mul_nonneg hγ0 (hd0 z y'), hϑM, hϑ1]
  -- the summed leg before the choice of the decay
  have hrow : ∀ X ∈ 𝒳, ∀ i ∈ supp X, Real.exp (ϑ * dXP X) *
      ∑ j, ‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j) ≤
        Real.exp 2 * (CH * εc) * sF * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) := by
    intro X hX i hi
    have hfib : ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' j = y'),
        ‖b'.repr (g (b i)) j‖ * (Real.exp (ϑ * dXP X) * Real.exp (ϑ * eX X j)) ≤
          ∑ k, ∑ z ∈ Pc, CH * εc * (Real.exp 2 *
            (Real.exp (-(γ / 2 * d (pos i k) z)) * Real.exp (-(γ / 2 * d z y')))) := by
      intro y'
      obtain ⟨m, hm0, hmk, hωm⟩ : ∃ m : ℝ, 0 ≤ m ∧
          (∀ k, m ≤ Real.exp (ϑ * d (pos i k) y')) ∧
          ∀ j ∈ univ.filter (fun j ↦ π' j = y'), Real.exp (ϑ * eX X j) ≤ m :=
        ⟨(univ : Finset (Fin 2)).inf' univ_nonempty fun k ↦ Real.exp (ϑ * d (pos i k) y'),
          le_inf' _ _ fun k _ ↦ (Real.exp_pos _).le, fun k ↦ inf'_le _ (mem_univ k),
          fun j hj ↦ le_inf' _ _ fun k _ ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (by have h := heX X hX i hi k j; rwa [(mem_filter.1 hj).2] at h) hϑ)⟩
      calc ∑ j ∈ univ.filter (fun j ↦ π' j = y'),
            ‖b'.repr (g (b i)) j‖ * (Real.exp (ϑ * dXP X) * Real.exp (ϑ * eX X j))
          ≤ ∑ j ∈ univ.filter (fun j ↦ π' j = y'),
              ‖b'.repr (g (b i)) j‖ * (Real.exp (ϑ * dXP X) * m) :=
            sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hωm j hj)
              (Real.exp_pos _).le) (norm_nonneg _)
        _ = (∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (g (b i)) j‖) *
              (Real.exp (ϑ * dXP X) * m) := (sum_mul _ _ _).symm
        _ ≤ (CH * εc * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ * d (pos i k) z)) *
              Real.exp (-(γ * d z y'))) * (Real.exp (ϑ * dXP X) * m) :=
            mul_le_mul_of_nonneg_right (hmaj X hX i hi y')
              (mul_nonneg (Real.exp_pos _).le hm0)
        _ = ∑ k, ∑ z ∈ Pc, CH * εc * (Real.exp (-(γ * d (pos i k) z)) *
              Real.exp (-(γ * d z y'))) * (Real.exp (ϑ * dXP X) * m) := by
            simp only [mul_sum, sum_mul]
        _ ≤ _ := sum_le_sum fun k _ ↦ sum_le_sum fun z hz ↦ by
            calc CH * εc * (Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z y'))) *
                  (Real.exp (ϑ * dXP X) * m)
                ≤ CH * εc * (Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z y'))) *
                  (Real.exp (ϑ * dXP X) * Real.exp (ϑ * d (pos i k) y')) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmk k)
                    (Real.exp_pos _).le) (mul_nonneg hC0 (mul_nonneg (Real.exp_pos _).le
                    (Real.exp_pos _).le))
              _ = CH * εc * (Real.exp (ϑ * dXP X) * (Real.exp (-(γ * d (pos i k) z)) *
                  Real.exp (-(γ * d z y')) * Real.exp (ϑ * d (pos i k) y'))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hterm _ _ _ _ (hdXP X hX i hi k z hz)) hC0
    calc Real.exp (ϑ * dXP X) * ∑ j, ‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j)
        = ∑ j, ‖b'.repr (g (b i)) j‖ * (Real.exp (ϑ * dXP X) * Real.exp (ϑ * eX X j)) := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring
      _ = ∑ y', ∑ j ∈ univ.filter (fun j ↦ π' j = y'),
            ‖b'.repr (g (b i)) j‖ * (Real.exp (ϑ * dXP X) * Real.exp (ϑ * eX X j)) :=
          (sum_fiberwise univ π' _).symm
      _ ≤ ∑ y', ∑ k, ∑ z ∈ Pc, CH * εc * (Real.exp 2 *
            (Real.exp (-(γ / 2 * d (pos i k) z)) * Real.exp (-(γ / 2 * d z y')))) :=
          sum_le_sum fun y' _ ↦ hfib y'
      _ = ∑ k, ∑ y', ∑ z ∈ Pc, CH * εc * (Real.exp 2 *
            (Real.exp (-(γ / 2 * d (pos i k) z)) * Real.exp (-(γ / 2 * d z y')))) := sum_comm
      _ = ∑ k, ∑ z ∈ Pc, ∑ y', CH * εc * (Real.exp 2 *
            (Real.exp (-(γ / 2 * d (pos i k) z)) * Real.exp (-(γ / 2 * d z y')))) :=
          sum_congr rfl fun k _ ↦ sum_comm
      _ = ∑ k, ∑ z ∈ Pc, Real.exp 2 * (CH * εc) * Real.exp (-(γ / 2 * d (pos i k) z)) *
            ∑ y', Real.exp (-(γ / 2 * d z y')) :=
          sum_congr rfl fun k _ ↦ sum_congr rfl fun z _ ↦ by
            rw [mul_sum]
            exact sum_congr rfl fun y' _ ↦ by ring
      _ ≤ ∑ k, ∑ z ∈ Pc, Real.exp 2 * (CH * εc) * Real.exp (-(γ / 2 * d (pos i k) z)) * sF :=
          sum_le_sum fun k _ ↦ sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hsum z)
            (mul_nonneg (mul_nonneg (Real.exp_pos 2).le hC0) (Real.exp_pos _).le)
      _ = Real.exp 2 * (CH * εc) * sF * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) := by
          simp only [mul_sum]
          exact sum_congr rfl fun k _ ↦ sum_congr rfl fun z _ ↦ by ring
  refine ⟨fun X hX i hi ↦ ?_, fun X hX i hi ↦ ?_, fun X hX i hi j ↦ ?_⟩
  · have hS : ∑ k, ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) ≤
        2 * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X)) := by
      calc ∑ k, ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z))
          ≤ ∑ _k : Fin 2, ∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X)) :=
            sum_le_sum fun k _ ↦ sum_le_sum fun z hz ↦ Real.exp_le_exp.2 (neg_le_neg
              (mul_le_mul_of_nonneg_left (hdZ X hX i hi k z hz) (by linarith)))
        _ = 2 * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X)) := by
            rw [Fin.sum_univ_two]
            ring
    calc Real.exp (ϑ * dXP X) * ∑ j, ‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j)
        ≤ Real.exp 2 * (CH * εc) * sF * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) :=
          hrow X hX i hi
      _ ≤ Real.exp 2 * (CH * εc) * sF * (2 * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X))) :=
          mul_le_mul_of_nonneg_left hS (mul_nonneg (mul_nonneg (Real.exp_pos 2).le hC0)
            (hsF0 (pos i 0)))
      _ = 2 * Real.exp 2 * CH * εc * sF * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X)) := by ring
  · have hS : ∑ k, ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) ≤ 2 * sF := by
      calc ∑ k, ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) ≤ ∑ _k : Fin 2, sF :=
            sum_le_sum fun k _ ↦ hPc (pos i k)
        _ = 2 * sF := by
            rw [Fin.sum_univ_two]
            ring
    calc Real.exp (ϑ * dXP X) * ∑ j, ‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j)
        ≤ Real.exp 2 * (CH * εc) * sF * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) :=
          hrow X hX i hi
      _ ≤ Real.exp 2 * (CH * εc) * sF * (2 * sF) :=
          mul_le_mul_of_nonneg_left hS (mul_nonneg (mul_nonneg (Real.exp_pos 2).le hC0)
            (hsF0 (pos i 0)))
      _ = 2 * Real.exp 2 * CH * εc * sF ^ 2 := by ring
  · calc Real.exp (ϑ * dXP X) * (‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j))
        ≤ Real.exp (ϑ * dXP X) * ((∑ j' ∈ univ.filter (fun j' ↦ π' j' = π' j),
            ‖b'.repr (g (b i)) j'‖) * Real.exp (ϑ * eX X j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (single_le_sum (f := fun j' ↦ ‖b'.repr (g (b i)) j'‖) (fun j' _ ↦ norm_nonneg _)
              (mem_filter.2 ⟨mem_univ j, rfl⟩)) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ Real.exp (ϑ * dXP X) * ((CH * εc * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ * d (pos i k) z)) *
            Real.exp (-(γ * d z (π' j)))) * Real.exp (ϑ * eX X j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmaj X hX i hi (π' j))
            (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = ∑ k, ∑ z ∈ Pc, Real.exp (ϑ * dXP X) * (CH * εc * (Real.exp (-(γ * d (pos i k) z)) *
            Real.exp (-(γ * d z (π' j)))) * Real.exp (ϑ * eX X j)) := by
          simp only [mul_sum, sum_mul]
      _ ≤ ∑ k, ∑ z ∈ Pc, CH * εc * (Real.exp 2 * Real.exp (-(γ / 4 * eX X j)) *
            Real.exp (-(γ / 2 * d (pos i k) z))) :=
          sum_le_sum fun k _ ↦ sum_le_sum fun z hz ↦ by
            calc Real.exp (ϑ * dXP X) * (CH * εc * (Real.exp (-(γ * d (pos i k) z)) *
                  Real.exp (-(γ * d z (π' j)))) * Real.exp (ϑ * eX X j))
                = CH * εc * (Real.exp (ϑ * dXP X) * (Real.exp (ϑ * eX X j) *
                  (Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z (π' j)))))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hfterm _ _ _ _ _ (hdXP X hX i hi k z hz)
                  (heX X hX i hi k j)) hC0
      _ ≤ ∑ _k : Fin 2, CH * εc * (Real.exp 2 * Real.exp (-(γ / 4 * eX X j))) * sF :=
          sum_le_sum fun k _ ↦ by
            calc ∑ z ∈ Pc, CH * εc * (Real.exp 2 * Real.exp (-(γ / 4 * eX X j)) *
                  Real.exp (-(γ / 2 * d (pos i k) z)))
                = CH * εc * (Real.exp 2 * Real.exp (-(γ / 4 * eX X j))) *
                  ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) := by
                  rw [mul_sum]
                  exact sum_congr rfl fun z _ ↦ by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hPc (pos i k)) (mul_nonneg hC0
                  (mul_nonneg (Real.exp_pos 2).le (Real.exp_pos _).le))
      _ = 2 * Real.exp 2 * CH * εc * sF * Real.exp (-(γ / 4 * eX X j)) := by
          rw [Fin.sum_univ_two]
          ring

/-- **The summed differentiated leg at weight one** (QED3.tex 31a47c5, proof of
prop:interacting-differentiated-norms, l.18713-18714: `2 C_H ε_c s_F² e^{-(γ/2) d₁}`,
`d₁ = d(X⁺, P_c⁺)`). PREMISES, named first: the chain majorant of the leg derivative as in
`legDeriv_rows_le_of_chain` (eq:interacting-leg-first, l.17494-17496), the comparison
`d(X⁺, P_c⁺) ≤ d(w_k, z)` for the positions `w_k ∈ X⁺` and `z ∈ P_c⁺`, the lattice sum at the rate
`γ/2` (l.17444-17447) and `d ≥ 0`. CONCLUSION: `∑ⱼ |g(bᵢ)ⱼ| ≤ 2 C_H ε_c s_F² e^{-(γ/2) d₁}`. -/
theorem sum_legDeriv_le_of_chain {P Y : Type*} [Fintype Y] [DecidableEq Y] (b : Basis I R M)
    (b' : Basis J R N) (g : M →ₗ[R] N) (𝒳 : Finset P) (supp : P → Finset I) (d₁ : P → ℝ)
    (Pc : Finset Y) (π' : J → Y) (pos : I → Fin 2 → Y) (d : Y → Y → ℝ) {γ CH εc sF : ℝ}
    (hγ : 0 ≤ γ) (hCH : 0 ≤ CH) (hεc : 0 ≤ εc) (hd0 : ∀ x y, 0 ≤ d x y)
    (hsum : ∀ x, ∑ y, Real.exp (-(γ / 2 * d x y)) ≤ sF)
    (hmaj : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (g (b i)) j‖ ≤
        CH * εc * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ * d (pos i k) z)) * Real.exp (-(γ * d z y')))
    (hd₁ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc, d₁ X ≤ d (pos i k) z) :
    ∀ X ∈ 𝒳, ∀ i ∈ supp X,
      ∑ j, ‖b'.repr (g (b i)) j‖ ≤ 2 * CH * εc * sF ^ 2 * Real.exp (-(γ / 2 * d₁ X)) := by
  intro X hX i hi
  have hC0 : 0 ≤ CH * εc := mul_nonneg hCH hεc
  have hsF0 : 0 ≤ sF :=
    (sum_nonneg fun y _ ↦ (Real.exp_pos (-(γ / 2 * d (pos i 0) y))).le).trans (hsum (pos i 0))
  have hrow : ∀ z, ∑ y', Real.exp (-(γ * d z y')) ≤ sF := fun z ↦
    (sum_le_sum fun y' _ ↦ Real.exp_le_exp.2 (by nlinarith [mul_nonneg hγ (hd0 z y')])).trans
      (hsum z)
  have hdec : ∀ k, ∀ z ∈ Pc, Real.exp (-(γ * d (pos i k) z)) ≤
      Real.exp (-(γ / 2 * d₁ X)) * Real.exp (-(γ / 2 * d (pos i k) z)) := fun k z hz ↦ by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (hd₁ X hX i hi k z hz) hγ]
  have hPc : ∀ k, ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) ≤ sF := fun k ↦
    (sum_le_sum_of_subset_of_nonneg (subset_univ Pc) fun z _ _ ↦ (Real.exp_pos _).le).trans
      (hsum (pos i k))
  calc ∑ j, ‖b'.repr (g (b i)) j‖
      = ∑ y', ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (g (b i)) j‖ :=
        (sum_fiberwise univ π' _).symm
    _ ≤ ∑ y', CH * εc * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ * d (pos i k) z)) *
          Real.exp (-(γ * d z y')) := sum_le_sum fun y' _ ↦ hmaj X hX i hi y'
    _ = ∑ y', ∑ k, ∑ z ∈ Pc, CH * εc * (Real.exp (-(γ * d (pos i k) z)) *
          Real.exp (-(γ * d z y'))) := by simp only [mul_sum]
    _ = ∑ k, ∑ y', ∑ z ∈ Pc, CH * εc * (Real.exp (-(γ * d (pos i k) z)) *
          Real.exp (-(γ * d z y'))) := sum_comm
    _ = ∑ k, ∑ z ∈ Pc, ∑ y', CH * εc * (Real.exp (-(γ * d (pos i k) z)) *
          Real.exp (-(γ * d z y'))) := sum_congr rfl fun k _ ↦ sum_comm
    _ = ∑ k, ∑ z ∈ Pc, CH * εc * Real.exp (-(γ * d (pos i k) z)) *
          ∑ y', Real.exp (-(γ * d z y')) :=
        sum_congr rfl fun k _ ↦ sum_congr rfl fun z _ ↦ by
          rw [mul_sum]
          exact sum_congr rfl fun y' _ ↦ by ring
    _ ≤ ∑ k, ∑ z ∈ Pc, CH * εc * (Real.exp (-(γ / 2 * d₁ X)) *
          Real.exp (-(γ / 2 * d (pos i k) z))) * sF :=
        sum_le_sum fun k _ ↦ sum_le_sum fun z hz ↦ mul_le_mul
          (mul_le_mul_of_nonneg_left (hdec k z hz) hC0) (hrow z)
          (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          (mul_nonneg hC0 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    _ ≤ ∑ _k : Fin 2, CH * εc * Real.exp (-(γ / 2 * d₁ X)) * sF * sF :=
        sum_le_sum fun k _ ↦ by
          calc ∑ z ∈ Pc, CH * εc * (Real.exp (-(γ / 2 * d₁ X)) *
                Real.exp (-(γ / 2 * d (pos i k) z))) * sF
              = CH * εc * Real.exp (-(γ / 2 * d₁ X)) * sF *
                ∑ z ∈ Pc, Real.exp (-(γ / 2 * d (pos i k) z)) := by
                rw [mul_sum]
                exact sum_congr rfl fun z _ ↦ by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hPc k) (mul_nonneg (mul_nonneg hC0
                (Real.exp_pos _).le) hsF0)
    _ = 2 * CH * εc * sF ^ 2 * Real.exp (-(γ / 2 * d₁ X)) := by
        rw [Fin.sum_univ_two]
        ring

end AbelianGauge
