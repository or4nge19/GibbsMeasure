/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormInteraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormPolymerSum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The tree norm of the polymer interaction

QED3.tex 31a47c5, prop:interacting-differentiated-norms, the first line of
eq:interacting-differentiated-norms (l.18535-18536): `ρ_G(V₊(t); w_δ) ≤ r̄` with
`r̄ = 4 h_G² C_K e_*^{2ε} + 650 K_pol e_*^{1/4-7ε}` (eq:interacting-tree-smallness l.18521-18528),
where `V₊ = V - V₀`, `V = -⟨Ψ̄, KΨ⟩ + ∑_X E^a(X)[H_*^# Ψ]`, `V₀ = ∑_X E^a_{00}(X)`
(eq:interacting-tree-interaction l.18501-18507). In the monomial reading of `TreeNorm`,
`ρ_G = treeRootNorm`, `N_G = treeSumNorm`, `w_δ = diamWeight` (l.18440-18455). Its proof
(l.18551-18628): the substituted kernels are summed leg by leg (`TreeNormMap`, l.18578-18591), the
polymers by the rooted polymer sum eq:interacting-rooted-polymer-sum (l.18594-18607) inside the
supremum of `ρ_G` (`treeRootNorm_le_add_of_norm_repr_le`, l.18612-18616), the degrees by
`∑_p p 5^{-p}` (l.18617-18624), and the quadratic term is added (l.18625-18628).

* `ExteriorAlgebra.treeRootNorm_neg_add_sum_map_sub_algebraMap_le`: the first line of
  eq:interacting-differentiated-norms, a REDUCTION (its premises are statements of the print,
  listed in its docstring).

The activities, the legs and the quadratic element are data (the carrier has no `V(t)` object).
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

variable {R N J : Type*} [SeminormedCommRing R] [AddCommGroup N] [Module R N] [Fintype J]
  [LinearOrder J]

variable {M I : Type*} [AddCommGroup M] [Module R M] [Fintype I] [LinearOrder I]

/-- **The first line of eq:interacting-differentiated-norms** (QED3.tex 31a47c5
prop:interacting-differentiated-norms, l.18535-18536; proof l.18551-18628), a REDUCTION at host
generality and at one value of the marks (the print's `|t|_∞ ≤ t_x` is the closure over `t` of
premises that hold at each `t`). PREMISES, named first, statements of the print: (a)
eq:interacting-absorbed-activity at `a_w = 5 h_L h_G` (l.18481-18486, l.18610),
`‖E^a(X)‖_{a_w} ≤ e_*^{1/4-7ε} e^{-κ d_M(X)}` (the tree-smallness conditions
`5 h_L h_G ≤ e_*^{-1/4+ε}`, `(4 + M³/2) e_*^ε ≤ 1` of l.18522-18523 enter only through it, and
`α_G r̄ ≤ 1/2` is not used by this line); (b) the fine indices of an activity on `X` lie in
`supp X` (l.18555-18560); (c) the legs of prop:interacting-local-insertions (l.17623-17626 and
l.18580-18583): every summed leg `∑ⱼ ‖Leg(i; j)‖ e^{ϑ e_X(j)} ≤ h_L` and every fixed leg
`‖Leg(i; j)‖ e^{ϑ e_X(j)} ≤ e^{-(γ/4) e_X(j)} h_L`, `i ∈ supp X`, with `e_X(j) = d(j, X⁺)`;
(d) `d(i, j) ≤ e_X(i) + D_X + e_X(j)` (l.18588-18591) and eq:interacting-X-diameter
`ϑ D_X ≤ d_M(X) + 3` (l.18560-18564, `D_X = diam X⁺`); (e) eq:interacting-rooted-polymer-sum
(l.18594-18607); (f) the quadratic term `ρ_G(⟨Ψ̄, KΨ⟩; w_δ) ≤ 4 h_G² C_K e_*^{2ε}`
(l.18625-18627). CONCLUSION:
`ρ_G(V₊; w_δ) ≤ r̄` for `V₊ = -Q + ∑_X map f (E X) - ∑_X E_{00}(X)` (l.18501-18507). The printed
constant `650` is met with room: the proof gives `10 e³ < 270` (`∑_p p 5^{-p} ≤ 5/16`). -/
theorem treeRootNorm_neg_add_sum_map_sub_algebraMap_le {P : Type*} (b : Basis I R M)
    (b' : Basis J R N) (f : M →ₗ[R] N) (𝒳 : Finset P) (E : P → ExteriorAlgebra R M)
    (Q : ExteriorAlgebra R N) (supp : P → Finset I) (d : J → J → ℕ) (eX : P → J → ℕ)
    (DX dM : P → ℝ) {hL hG ϑ γ κ Kpol CK eS ε : ℝ} (hhL : 0 ≤ hL) (hhG : 0 ≤ hG) (hϑ : 0 ≤ ϑ)
    (hγ : 0 ≤ γ) (hKpol : 0 ≤ Kpol) (heS : 0 < eS)
    (hE : ∀ X ∈ 𝒳, weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X) ≤
      eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X)))
    (hsupp : ∀ X ∈ 𝒳, ∀ s, b.ExteriorAlgebra.repr (E X) s ≠ 0 → s ⊆ supp X)
    (hleg : ∀ X ∈ 𝒳, ∀ i ∈ supp X,
      ∑ j, ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ hL)
    (hfix : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ j,
      ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ Real.exp (-(γ / 4 * eX X j)) * hL)
    (hd0 : ∀ j, d j j = 0) (hd : ∀ X ∈ 𝒳, ∀ i j, (d i j : ℝ) ≤ eX X i + DX X + eX X j)
    (hDX : ∀ X ∈ 𝒳, 0 ≤ DX X) (hdiam : ∀ X ∈ 𝒳, ϑ * DX X ≤ dM X + 3)
    (hpol : ∀ j, ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol)
    (hQ : treeRootNorm b' hG (diamWeight ϑ d) Q ≤ 4 * hG ^ 2 * CK * eS ^ (2 * ε)) :
    treeRootNorm b' hG (diamWeight ϑ d)
        (-Q + ∑ X ∈ 𝒳, map f (E X) -
          algebraMap R (ExteriorAlgebra R N) (∑ X ∈ 𝒳, algebraMapInv (E X))) ≤
      4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε) := by
  have he3 : Real.exp 3 < 27 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h0 := Real.exp_pos 1
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [h3]
    calc Real.exp 1 * Real.exp 1 * Real.exp 1 < 3 * 3 * 3 :=
          mul_lt_mul'' (mul_lt_mul'' h1 h1 h0.le h0.le) h1 (mul_pos h0 h0).le h0.le
      _ = 27 := by norm_num
  refine treeRootNorm_neg_add_sum_map_sub_algebraMap_le_of_weight b b' f 𝒳 E Q supp
    (diamWeight ϑ d) eX DX dM hhL hhG (div_nonneg hγ (by norm_num)) (by norm_num)
    (mul_nonneg (by norm_num) hKpol) (Real.rpow_pos_of_pos heS _).le
    (fun s ↦ zero_le_one.trans (one_le_diamWeight hϑ d s)) hE hsupp hleg hfix
    (fun X hX ↦ diamWeight_le_exp_mul_prod hϑ (hDX X hX) hd0 (hd X hX)) hdiam hpol hQ ?_
  have h516 : (5 : ℝ)⁻¹ / (1 - 5⁻¹) ^ 2 = 5 / 16 := by norm_num
  rw [h516]
  nlinarith [mul_nonneg (sub_nonneg.2 he3.le) hKpol]

end ExteriorAlgebra
