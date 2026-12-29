/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormPolymerSum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.MarkDerivativeCauchy

/-!
# The activity-kernel derivative of the polymer interaction

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms, the second type of term of the
first derivative (l.18641-18649): the mark derivative `∂_c` acting on the activity kernels,
`T₂ = ∑_X ∂_c E^a(X; t)[H_*^# Ψ]` without its constant term, over the polymers `X` meeting `P_c`
(l.18497, l.18641). "The same weight comparison uses that meeting point and
eq:interacting-X-diameter. The Cauchy bound multiplies `𝓑 = w_*^E` by `q_x`, and the sum of
polymers meeting `P_c` is at most `K_pol p_β`. Its `N_G` bound is `exp(3) K_pol p_β q_x w_*^E` and
its `ρ_G` bound is `650 K_pol q_x w_*^E`" (l.18642-18649).

* `AbelianGauge.treeNorms_activityDeriv_le`: both bounds, a REDUCTION, through the Cauchy step
  `setWeightedCoeffNorm_markDeriv_le` (l.18487-18492), the full and rooted sums of
  `ExteriorAlgebra.treeSumNorm_sum_map_sub_algebraMap_le` and
  `ExteriorAlgebra.treeRootNorm_neg_add_sum_map_sub_algebraMap_le_of_weight` (l.18617-18624) at the
  weight `w_{P_c} = setDistWeight` (l.18455).
-/

@[expose] public section

noncomputable section

open Function Metric Finset Module ExteriorAlgebra

namespace AbelianGauge

variable {M I N J : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]

/-- **The activity-kernel derivative `T₂`, a REDUCTION** (QED3.tex 31a47c5
prop:interacting-differentiated-norms, proof l.18641-18649) at one mark `t` with `|t_c| ≤ t_x/2`
and `|t|_∞ ≤ t_x`, for the polymers `X ∈ 𝒳` meeting `P_c` (the others have `∂_c E^a(X) = 0` by
locality, l.18497). PREMISES, named first, statements of the print: eq:interacting-absorbed-activity
on the closed polydisc `|t|_∞ ≤ t_x` at `a_w = 5 h_L h_G` (l.18481-18486, l.18610), with
coefficients holomorphic there; the fine indices of `∂_c E^a(X)` in `supp X` (l.18555-18560); the
summed and fixed legs of prop:interacting-local-insertions (l.18580-18583); the weight comparison
through the meeting point `d(j, P_c) ≤ D_X + e_X(j)` (l.18642-18643) with eq:interacting-X-diameter
`ϑ D_X ≤ d_M(X) + 3` (l.18562-18564); eq:interacting-rooted-polymer-sum (l.18594-18597); and the
count `∑_{X ∩ P_c ≠ ∅} e^{-(κ - 1) d_M(X)} ≤ K_pol p_β` (l.18646-18647). CONCLUSION, with
`q_x = 2/t_x` (l.18492) and `DE X` the element whose coefficients are the `t_c`-derivatives of
those of `E^a(X; t)`: `N_G(T₂; w_{P_c}) ≤ e³ K_pol p_β q_x w_*^E` and
`ρ_G(T₂; w_{P_c}) ≤ 650 K_pol q_x w_*^E`, `w_*^E = e_*^{1/4-7ε}` (l.18647-18649). -/
theorem treeNorms_activityDeriv_le {P C : Type*} [Finite C] [DecidableEq C] (b : Basis I ℂ M)
    (b' : Basis J ℂ N) (f : M →ₗ[ℂ] N) (𝒳 : Finset P) (E : P → (C → ℂ) → ExteriorAlgebra ℂ M)
    (DE : P → ExteriorAlgebra ℂ M) (supp : P → Finset I) (dP : J → ℕ) (eX : P → J → ℕ)
    (DX dM : P → ℝ) {hL hG ϑ γ κ Kpol eS ε tx qx pβ : ℝ} {t : C → ℂ} (c : C)
    (hhL : 0 ≤ hL) (hhG : 0 ≤ hG) (hϑ : 0 ≤ ϑ) (hγ : 0 ≤ γ) (hKpol : 0 ≤ Kpol) (heS : 0 < eS)
    (htx : 0 < tx) (hqx : qx = 2 / tx)
    (hEan : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun u ↦ b.ExteriorAlgebra.repr (E X u) S)
      (Set.univ.pi fun _ ↦ closedBall 0 tx))
    (hE : ∀ X ∈ 𝒳, ∀ u ∈ Set.univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx),
      weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X u) ≤
        eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X)))
    (htc : ‖t c‖ ≤ tx / 2) (ht : ∀ c', ‖t c'‖ ≤ tx)
    (hDE : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (E X (update t c z)) S)
      (b.ExteriorAlgebra.repr (DE X) S) (t c))
    (hsupp : ∀ X ∈ 𝒳, ∀ s, b.ExteriorAlgebra.repr (DE X) s ≠ 0 → s ⊆ supp X)
    (hleg : ∀ X ∈ 𝒳, ∀ i ∈ supp X,
      ∑ j, ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ hL)
    (hfix : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ j,
      ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ Real.exp (-(γ / 4 * eX X j)) * hL)
    (hmeet : ∀ X ∈ 𝒳, ∀ j, (dP j : ℝ) ≤ DX X + eX X j) (hDX : ∀ X ∈ 𝒳, 0 ≤ DX X)
    (hdiam : ∀ X ∈ 𝒳, ϑ * DX X ≤ dM X + 3)
    (hpol : ∀ j, ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol)
    (hcount : ∑ X ∈ 𝒳, Real.exp (-((κ - 1) * dM X)) ≤ Kpol * pβ) :
    treeSumNorm b' hG (setDistWeight ϑ dP) (∑ X ∈ 𝒳, ExteriorAlgebra.map f (DE X) -
        algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DE X))) ≤
      Real.exp 3 * Kpol * pβ * qx * eS ^ (1 / 4 - 7 * ε) ∧
    treeRootNorm b' hG (setDistWeight ϑ dP) (∑ X ∈ 𝒳, ExteriorAlgebra.map f (DE X) -
        algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DE X))) ≤
      650 * Kpol * qx * eS ^ (1 / 4 - 7 * ε) := by
  have hqx0 : 0 ≤ qx := by
    rw [hqx]
    exact div_nonneg zero_le_two htx.le
  have hwE : 0 ≤ eS ^ (1 / 4 - 7 * ε) := (Real.rpow_pos_of_pos heS _).le
  have hBq : 0 ≤ qx * eS ^ (1 / 4 - 7 * ε) := mul_nonneg hqx0 hwE
  have hB : ∀ X ∈ 𝒳, weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (DE X) ≤
      qx * eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X)) := by
    intro X hX
    have hW : (0 : Finset I → ℝ) ≤ fun s ↦ ∏ _i ∈ s, (5 * hL * hG) := fun s ↦
      prod_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (by norm_num) hhL) hhG
    have h := setWeightedCoeffNorm_markDeriv_le b hW htx (hEan X hX)
      (fun u hu ↦ hE X hX u hu) c htc ht (hDE X hX)
    calc weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (DE X)
        ≤ 2 / tx * (eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X))) := h
      _ = qx * eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X)) := by
        rw [hqx]
        ring
  have hW0 : 0 ≤ setDistWeight ϑ dP := fun s ↦ zero_le_one.trans (one_le_setDistWeight hϑ dP s)
  have hWX : ∀ X ∈ 𝒳, ∀ s, setDistWeight ϑ dP s ≤
      Real.exp (ϑ * DX X) * ∏ j ∈ s, Real.exp (ϑ * eX X j) := fun X hX ↦
    setDistWeight_le_exp_mul_prod hϑ (hDX X hX) (hmeet X hX)
  have h5 : ∀ n : ℕ, (n : ℝ) ≤ 5 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      have h1 : (1 : ℝ) ≤ 5 ^ k := one_le_pow₀ (by norm_num)
      linarith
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
  have hQ : treeRootNorm b' hG (setDistWeight ϑ dP) 0 ≤ 0 :=
    (treeRootNorm_le_treeSumNorm b' hhG hW0 0).trans
      (le_of_eq (by simp [treeSumNorm, setWeightedCoeffNorm]))
  have hC : Real.exp 3 * (32 * Kpol) * ((5 : ℝ)⁻¹ / (1 - 5⁻¹) ^ 2) ≤ 650 * Kpol := by
    have h516 : (5 : ℝ)⁻¹ / (1 - 5⁻¹) ^ 2 = 5 / 16 := by norm_num
    rw [h516]
    nlinarith [mul_nonneg (sub_nonneg.2 he3.le) hKpol]
  refine ⟨?_, ?_⟩
  · have hN := treeSumNorm_sum_map_sub_algebraMap_le b b' f 𝒳 DE supp (setDistWeight ϑ dP) eX DX
      dM hhG h5 hBq hW0 hB hsupp hleg hWX hdiam
    calc _ ≤ Real.exp 3 * (qx * eS ^ (1 / 4 - 7 * ε)) *
          ∑ X ∈ 𝒳, Real.exp (-((κ - 1) * dM X)) := hN
      _ ≤ Real.exp 3 * (qx * eS ^ (1 / 4 - 7 * ε)) * (Kpol * pβ) :=
          mul_le_mul_of_nonneg_left hcount (mul_nonneg (Real.exp_pos 3).le hBq)
      _ = _ := by ring
  · have hR := treeRootNorm_neg_add_sum_map_sub_algebraMap_le_of_weight b b' f 𝒳 DE 0 supp
      (setDistWeight ϑ dP) eX DX dM hhL hhG (div_nonneg hγ (by norm_num)) (by norm_num)
      (mul_nonneg (by norm_num) hKpol) hBq hW0 hB hsupp hleg hfix hWX hdiam hpol hQ hC
    simp only [neg_zero, zero_add] at hR
    calc _ ≤ 650 * Kpol * (qx * eS ^ (1 / 4 - 7 * ε)) := hR
      _ = _ := by ring

end AbelianGauge
