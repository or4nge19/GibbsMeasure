/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormMapDeriv
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormInteraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormAdd
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The differentiated legs of the polymer interaction

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms, the derivative of one leg
(l.18651-18691): `AbelianGauge.treeNorms_legDeriv_le`, the `N_G` bound
`9500 C_H s_F K_pol w_*^E p_β ε_c` (l.18675-18677) and the `ρ_G` bound
`9500 C_H s_F² K_pol w_*^E ε_c` (l.18688-18689) of `T₃ = ∑_X mapDeriv f g (E^a(X))`, the terms of
`∂_c V₊` in which one leg `f` of the substitution is replaced by its derivative `g = ∂_c f`, as a
REDUCTION to the leg estimates in row-sum form. In the monomial reading of `TreeNorm`,
`N_G = treeSumNorm`, `ρ_G = treeRootNorm`, `w_{P_c} = setDistWeight` (l.18440-18455).
-/

@[expose] public section

noncomputable section

open Finset Module ExteriorAlgebra

namespace AbelianGauge

variable {R N J M I : Type*} [SeminormedCommRing R] [AddCommGroup N] [Module R N] [Fintype J]
  [LinearOrder J] [AddCommGroup M] [Module R M] [Fintype I] [LinearOrder I]

/-- **The differentiated legs `T₃`, a REDUCTION** (QED3.tex 31a47c5, proof of
prop:interacting-differentiated-norms, l.18651-18691) at one value of the marks, for
`T₃ = ∑_{X ∈ 𝒳} mapDeriv f g (E X)` with `f` the leg substitution, `g = ∂_c f` its derivative and
`E X` the activities. PREMISES, named first: the leg estimates of eq:interacting-leg-first
(l.17494-17496) summed in row-sum form, with the weight `e^{ϑ d(X⁺, P_c)}` of the chain through
`P_c⁺` absorbed (l.18656-18661): the summed differentiated leg
`e^{ϑ d(X⁺,P_c)} ∑ⱼ ‖g(bᵢ)ⱼ‖ e^{ϑ e_X(j)} ≤ 2e² C_H ε_c s_F ∑_{z ∈ P_c⁺} e^{-(γ/2) dZ(z, X)}`
(`hlegD`, l.18665-18668), the same with `2e² C_H ε_c s_F²` (`hlegD₂`, l.18686-18687) and the fixed
differentiated leg `e^{ϑ d(X⁺,P_c)} ‖g(bᵢ)ⱼ‖ e^{ϑ e_X(j)} ≤ 2e² C_H ε_c s_F e^{-(γ/4) e_X(j)}`
(`hfixD`, l.18679-18683); the summed and fixed undifferentiated legs (`hleg`, `hfix`,
l.18580-18583);
the weight comparison `d(j, P_c) ≤ D_X + d(X⁺, P_c) + e_X(j)` (`hcmp`) with
eq:interacting-X-diameter `ϑ D_X ≤ d_M(X) + 3` (`hdiam`, l.18562-18564); the absorbed activity
eq:interacting-absorbed-activity at `a_w = 5 h_L h_G` (`hE`, l.18481-18486) with the support of the
activities (`hsupp`, l.18555-18560); eq:interacting-rooted-polymer-sum (`hpol`, l.18594-18596) and
its form with `γ/2` at every `z ∈ P_c⁺` (`hpolD`, l.18673-18674); `|P_c⁺| ≤ p_β` (`hPc`, l.17283).
The letters: `h_L ≥ 1` (`h_L = 6𝒮`, l.17441: the factor `h_L^{p-1}` of l.18665 is bounded by
`h_L^p`), `s_F ≥ 1`, and `ϑ, γ, K_pol, C_H, ε_c, h_G ≥ 0`, `e_* > 0`. The degree sum is
`∑_{p ≥ 0} p² 5^{-p} ≤ 15/32` (no evenness is used, l.18690-18691 has `43/160` on `p ≥ 2`).
CONCLUSION: `N_G(T₃; w_{P_c}) ≤ 9500 C_H s_F K_pol w_*^E p_β ε_c` and
`ρ_G(T₃; w_{P_c}) ≤ 9500 C_H s_F² K_pol w_*^E ε_c`, `w_*^E = e_*^{1/4-7ε}`: the premises `hT₃N`,
`hT₃ρ` of `treeNorms_polymerInteraction_le_of_terms`. The constants are met with room in `ρ_G`
(`30 e⁵ < 4500`) and with `64 e⁵ < 9500` in `N_G`. -/
theorem treeNorms_legDeriv_le {P Z : Type*} (b : Basis I R M) (b' : Basis J R N)
    (f g : M →ₗ[R] N) (𝒳 : Finset P) (E : P → ExteriorAlgebra R M) (supp : P → Finset I)
    (eX : P → J → ℕ) (DX dM dXP : P → ℝ) (dP : J → ℕ) (Pc : Finset Z) (dZ : Z → P → ℝ)
    {hL hG ϑ γ κ Kpol eS ε CH εc sF pβ : ℝ} (hhL : 1 ≤ hL) (hhG : 0 ≤ hG) (hϑ : 0 ≤ ϑ)
    (hγ : 0 ≤ γ) (hKpol : 0 ≤ Kpol) (heS : 0 < eS) (hCH : 0 ≤ CH) (hεc : 0 ≤ εc)
    (hsF : 1 ≤ sF)
    (hE : ∀ X ∈ 𝒳, weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X) ≤
      eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X)))
    (hsupp : ∀ X ∈ 𝒳, ∀ s, b.ExteriorAlgebra.repr (E X) s ≠ 0 → s ⊆ supp X)
    (hleg : ∀ X ∈ 𝒳, ∀ i ∈ supp X,
      ∑ j, ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ hL)
    (hfix : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ j,
      ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ Real.exp (-(γ / 4 * eX X j)) * hL)
    (hlegD : ∀ X ∈ 𝒳, ∀ i ∈ supp X, Real.exp (ϑ * dXP X) *
      ∑ j, ‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j) ≤
        2 * Real.exp 2 * CH * εc * sF * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X)))
    (hlegD₂ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, Real.exp (ϑ * dXP X) *
      ∑ j, ‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ 2 * Real.exp 2 * CH * εc * sF ^ 2)
    (hfixD : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ j, Real.exp (ϑ * dXP X) *
      (‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j)) ≤
        2 * Real.exp 2 * CH * εc * sF * Real.exp (-(γ / 4 * eX X j)))
    (hcmp : ∀ X ∈ 𝒳, ∀ j, (dP j : ℝ) ≤ DX X + dXP X + eX X j)
    (hDX : ∀ X ∈ 𝒳, 0 ≤ DX X) (hdXP : ∀ X ∈ 𝒳, 0 ≤ dXP X)
    (hdiam : ∀ X ∈ 𝒳, ϑ * DX X ≤ dM X + 3)
    (hpol : ∀ j, ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol)
    (hpolD : ∀ z ∈ Pc, ∑ X ∈ 𝒳, Real.exp (-(γ / 2 * dZ z X)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol)
    (hPc : (Pc.card : ℝ) ≤ pβ) :
    treeSumNorm b' hG (setDistWeight ϑ dP) (∑ X ∈ 𝒳, mapDeriv f g (E X)) ≤
      9500 * CH * sF * Kpol * eS ^ (1 / 4 - 7 * ε) * pβ * εc ∧
    treeRootNorm b' hG (setDistWeight ϑ dP) (∑ X ∈ 𝒳, mapDeriv f g (E X)) ≤
      9500 * CH * sF ^ 2 * Kpol * eS ^ (1 / 4 - 7 * ε) * εc := by
  have hL0 : 0 ≤ hL := zero_le_one.trans hhL
  have hsF0 : 0 < sF := zero_lt_one.trans_le hsF
  have hwE0 : 0 < eS ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos heS _
  have hpβ : 0 ≤ pβ := (Nat.cast_nonneg _).trans hPc
  have h5 : 0 ≤ 5 * hL * hG := mul_nonneg (mul_nonneg (by norm_num) hL0) hhG
  have hW0 : 0 ≤ setDistWeight ϑ dP := fun s ↦ zero_le_one.trans (one_le_setDistWeight hϑ dP s)
  have hW : ∀ X ∈ 𝒳, ∀ s, setDistWeight ϑ dP s ≤
      Real.exp (ϑ * (DX X + dXP X)) * ∏ j ∈ s, Real.exp (ϑ * eX X j) := fun X hX s ↦
    setDistWeight_le_exp_mul_prod hϑ (add_nonneg (hDX X hX) (hdXP X hX)) (hcmp X hX) s
  have hcX : ∀ X, Real.exp (ϑ * (DX X + dXP X)) =
      Real.exp (ϑ * DX X) * Real.exp (ϑ * dXP X) := fun X ↦ by
    rw [← Real.exp_add, mul_add]
  have hdecay : ∀ X ∈ 𝒳, Real.exp (ϑ * DX X) * Real.exp (-(κ * dM X)) ≤
      Real.exp 3 * Real.exp (-((κ - 1) * dM X)) := fun X hX ↦ by
    rw [← Real.exp_add, ← Real.exp_add]
    have hk : (κ - 1) * dM X = κ * dM X - dM X := by ring
    exact Real.exp_le_exp.2 (by linarith [hdiam X hX])
  have he5 : Real.exp 5 < 9500 / 64 := by
    have h1 := Real.exp_one_lt_d9
    have h5' : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h5']
    calc Real.exp 1 ^ 5 < 2.7182818286 ^ 5 :=
          pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      _ < 9500 / 64 := by norm_num
  have he32 : Real.exp 3 * Real.exp 2 = Real.exp 5 := by
    rw [← Real.exp_add]
    norm_num
  have hinv : ∀ (u : ℝ) {a A : ℝ}, Real.exp u * a ≤ A → a ≤ A * Real.exp (-u) := by
    intro u a A h
    have h1 : a = Real.exp u * a * Real.exp (-u) := by
      rw [mul_comm (Real.exp u) a, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one]
    rw [h1]
    exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  have hcancel : ∀ (u A : ℝ), Real.exp u * (A * Real.exp (-u)) = A := by
    intro u A
    rw [mul_comm A, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hA0 : 0 ≤ 2 * Real.exp 2 * CH * εc * sF :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 2).le) hCH) hεc)
      hsF0.le
  have hω : ∀ X, (0 : J → ℝ) ≤ fun j ↦ Real.exp (ϑ * eX X j) := fun X j ↦ (Real.exp_pos _).le
  have hrow : ∀ X (φ : M →ₗ[R] N) (i : I),
      ∑ j, ‖b'.repr (φ (b i)) j‖ * (2 * hG * Real.exp (ϑ * eX X j)) =
        2 * hG * ∑ j, ‖b'.repr (φ (b i)) j‖ * Real.exp (ϑ * eX X j) := fun X φ i ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  -- the full sum of one polymer
  have hdeg : ∀ n : ℕ, (n : ℝ) * (2 * hG * (2 * hG * hL) ^ (n - 1)) ≤ (5 * hL * hG) ^ n := by
    intro n
    rcases n with _ | m
    · simp
    · have h1 : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast (m + 1).lt_two_pow_self.le
      have key : ((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1) ≤ 5 ^ (m + 1) :=
        calc ((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1) ≤ 2 ^ (m + 1) * 2 ^ (m + 1) :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num) _)
          _ = 4 ^ (m + 1) := by rw [← mul_pow]; norm_num
          _ ≤ 5 ^ (m + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h2 : hL ^ m ≤ hL ^ (m + 1) := pow_le_pow_right₀ hhL (Nat.le_succ m)
      calc ((m + 1 : ℕ) : ℝ) * (2 * hG * (2 * hG * hL) ^ (m + 1 - 1))
          = ((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1) * (hG ^ (m + 1) * hL ^ m) := by
            rw [Nat.add_sub_cancel]
            ring
        _ ≤ 5 ^ (m + 1) * (hG ^ (m + 1) * hL ^ (m + 1)) :=
            mul_le_mul key (mul_le_mul_of_nonneg_left h2 (pow_nonneg hhG _))
              (mul_nonneg (pow_nonneg hhG _) (pow_nonneg hL0 _)) (pow_nonneg (by norm_num) _)
        _ = (5 * hL * hG) ^ (m + 1) := by ring
  have hNX : ∀ X ∈ 𝒳, treeSumNorm b' hG (setDistWeight ϑ dP) (mapDeriv f g (E X)) ≤
      2 * Real.exp 5 * CH * εc * sF * eS ^ (1 / 4 - 7 * ε) *
        ((∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X))) * Real.exp (-((κ - 1) * dM X))) := by
    intro X hX
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X)) := ⟨_, rfl⟩
    rw [← hσ]
    have hσ0 : 0 ≤ σ := by
      rw [hσ]
      exact sum_nonneg fun z _ ↦ (Real.exp_pos _).le
    obtain ⟨δb, hδb⟩ : ∃ δb, δb = 2 * Real.exp 2 * CH * εc * sF * σ * Real.exp (-(ϑ * dXP X)) :=
      ⟨_, rfl⟩
    have hδb0 : 0 ≤ δb := by
      rw [hδb]
      exact mul_nonneg (mul_nonneg hA0 hσ0) (Real.exp_pos _).le
    obtain ⟨wX, hwX_in, hwX_out⟩ : ∃ wX : I → ℝ, (∀ i ∈ supp X, wX i = 2 * hG * hL) ∧
        (∀ i ∉ supp X, wX i = ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * Real.exp (ϑ * eX X j))) :=
      ⟨fun i ↦ if i ∈ supp X then 2 * hG * hL else
          ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * Real.exp (ϑ * eX X j)),
        fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
    obtain ⟨δX, hδX_in, hδX_out⟩ : ∃ δX : I → ℝ, (∀ i ∈ supp X, δX i = 2 * hG * δb) ∧
        (∀ i ∉ supp X, δX i = ∑ j, ‖b'.repr (g (b i)) j‖ * (2 * hG * Real.exp (ϑ * eX X j))) :=
      ⟨fun i ↦ if i ∈ supp X then 2 * hG * δb else
          ∑ j, ‖b'.repr (g (b i)) j‖ * (2 * hG * Real.exp (ϑ * eX X j)),
        fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
    have hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * (2 * hG * Real.exp (ϑ * eX X j)) ≤ wX i := by
      intro i
      by_cases hi : i ∈ supp X
      · rw [hwX_in i hi, hrow X f i]
        exact mul_le_mul_of_nonneg_left (hleg X hX i hi) (mul_nonneg zero_le_two hhG)
      · rw [hwX_out i hi]
    have hg : ∀ i, ∑ j, ‖b'.repr (g (b i)) j‖ * (2 * hG * Real.exp (ϑ * eX X j)) ≤ δX i := by
      intro i
      by_cases hi : i ∈ supp X
      · rw [hδX_in i hi, hrow X g i]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hhG)
        rw [hδb, hσ]
        exact hinv _ (hlegD X hX i hi)
      · rw [hδX_out i hi]
    have h2n : ∀ n : ℕ, (n : ℝ) ≤ 2 ^ n := fun n ↦ by exact_mod_cast n.lt_two_pow_self.le
    have hmain := treeSumNorm_mapDeriv_le b b' (a := 2) (c := Real.exp (ϑ * (DX X + dXP X)))
      hhG (Real.exp_pos _).le (hω X) (hW X hX) h2n hf hg (E X)
    have hid : ∑ i, δX i * weightedCoeffNorm b wX (CliffordAlgebra.contractLeft (b.coord i) (E X)) =
        ∑ s, ‖b.ExteriorAlgebra.repr (E X) s‖ * ∑ i ∈ s, δX i * ∏ k ∈ s.erase i, wX k :=
      sum_mul_setWeightedCoeffNorm_contractLeft_coord b (fun t ↦ ∏ k ∈ t, wX k) δX (E X)
    have hterm : ∀ s, ‖b.ExteriorAlgebra.repr (E X) s‖ * ∑ i ∈ s, δX i * ∏ k ∈ s.erase i, wX k ≤
        δb * (‖b.ExteriorAlgebra.repr (E X) s‖ * ∏ _i ∈ s, (5 * hL * hG)) := by
      intro s
      by_cases h0 : b.ExteriorAlgebra.repr (E X) s = 0
      · simp [h0]
      · have hs := hsupp X hX s h0
        have hi_eq : ∀ i ∈ s, δX i * ∏ k ∈ s.erase i, wX k =
            2 * hG * δb * (2 * hG * hL) ^ (s.card - 1) := fun i hi ↦ by
          rw [hδX_in i (hs hi), prod_congr rfl fun k hk ↦ hwX_in k (hs (mem_of_mem_erase hk)),
            prod_const, card_erase_of_mem hi]
        rw [sum_congr rfl hi_eq, sum_const, nsmul_eq_mul, prod_const]
        have h := mul_le_mul_of_nonneg_left (hdeg s.card)
          (mul_nonneg hδb0 (norm_nonneg (b.ExteriorAlgebra.repr (E X) s)))
        calc ‖b.ExteriorAlgebra.repr (E X) s‖ *
              ((s.card : ℝ) * (2 * hG * δb * (2 * hG * hL) ^ (s.card - 1)))
            = δb * ‖b.ExteriorAlgebra.repr (E X) s‖ *
              ((s.card : ℝ) * (2 * hG * (2 * hG * hL) ^ (s.card - 1))) := by ring
          _ ≤ δb * ‖b.ExteriorAlgebra.repr (E X) s‖ * (5 * hL * hG) ^ s.card := h
          _ = δb * (‖b.ExteriorAlgebra.repr (E X) s‖ * (5 * hL * hG) ^ s.card) := by ring
    have hsumE : ∑ s, ‖b.ExteriorAlgebra.repr (E X) s‖ * ∑ i ∈ s, δX i * ∏ k ∈ s.erase i, wX k ≤
        δb * (eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X))) := by
      refine (sum_le_sum fun s _ ↦ hterm s).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hE X hX) hδb0
    have hc0 : 0 ≤ Real.exp (ϑ * (DX X + dXP X)) := (Real.exp_pos _).le
    have hY0 : 0 ≤ 2 * Real.exp 2 * CH * εc * sF * σ * eS ^ (1 / 4 - 7 * ε) :=
      mul_nonneg (mul_nonneg hA0 hσ0) hwE0.le
    calc treeSumNorm b' hG (setDistWeight ϑ dP) (mapDeriv f g (E X))
        ≤ Real.exp (ϑ * (DX X + dXP X)) *
            (δb * (eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X)))) :=
          hmain.trans (mul_le_mul_of_nonneg_left (hid.trans_le hsumE) hc0)
      _ = Real.exp (ϑ * DX X) * Real.exp (-(κ * dM X)) * (Real.exp (ϑ * dXP X) * δb) *
            eS ^ (1 / 4 - 7 * ε) := by
          rw [hcX]
          ring
      _ = Real.exp (ϑ * DX X) * Real.exp (-(κ * dM X)) *
            (2 * Real.exp 2 * CH * εc * sF * σ * eS ^ (1 / 4 - 7 * ε)) := by
          rw [hδb, hcancel]
          ring
      _ ≤ Real.exp 3 * Real.exp (-((κ - 1) * dM X)) *
            (2 * Real.exp 2 * CH * εc * sF * σ * eS ^ (1 / 4 - 7 * ε)) :=
          mul_le_mul_of_nonneg_right (hdecay X hX) hY0
      _ = 2 * Real.exp 5 * CH * εc * sF * eS ^ (1 / 4 - 7 * ε) *
            (σ * Real.exp (-((κ - 1) * dM X))) := by
          rw [← he32]
          ring
  have hσsum : ∑ X ∈ 𝒳, (∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X))) *
      Real.exp (-((κ - 1) * dM X)) ≤ 32 * Kpol * pβ := by
    simp_rw [sum_mul]
    rw [sum_comm]
    calc ∑ z ∈ Pc, ∑ X ∈ 𝒳, Real.exp (-(γ / 2 * dZ z X)) * Real.exp (-((κ - 1) * dM X))
        ≤ ∑ _z ∈ Pc, 32 * Kpol := sum_le_sum hpolD
      _ = (Pc.card : ℝ) * (32 * Kpol) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ pβ * (32 * Kpol) := mul_le_mul_of_nonneg_right hPc (mul_nonneg (by norm_num) hKpol)
      _ = 32 * Kpol * pβ := by ring
  have hN : treeSumNorm b' hG (setDistWeight ϑ dP) (∑ X ∈ 𝒳, mapDeriv f g (E X)) ≤
      9500 * CH * sF * Kpol * eS ^ (1 / 4 - 7 * ε) * pβ * εc := by
    have hsum : treeSumNorm b' hG (setDistWeight ϑ dP) (∑ X ∈ 𝒳, mapDeriv f g (E X)) ≤
        ∑ X ∈ 𝒳, treeSumNorm b' hG (setDistWeight ϑ dP) (mapDeriv f g (E X)) :=
      le_sum_of_subadditive _ (by simp [treeSumNorm, setWeightedCoeffNorm])
        (treeSumNorm_add_le b' hhG hW0) 𝒳 _
    have hK0 : 0 ≤ 2 * Real.exp 5 * CH * εc * sF * eS ^ (1 / 4 - 7 * ε) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Real.exp_pos 5).le) hCH) hεc) hsF0.le) hwE0.le
    have hY : 0 ≤ CH * εc * sF * eS ^ (1 / 4 - 7 * ε) * Kpol * pβ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCH hεc) hsF0.le) hwE0.le)
        hKpol) hpβ
    have h := mul_le_mul_of_nonneg_right he5.le hY
    calc _ ≤ ∑ X ∈ 𝒳, 2 * Real.exp 5 * CH * εc * sF * eS ^ (1 / 4 - 7 * ε) *
          ((∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X))) * Real.exp (-((κ - 1) * dM X))) :=
        hsum.trans (sum_le_sum hNX)
      _ = 2 * Real.exp 5 * CH * εc * sF * eS ^ (1 / 4 - 7 * ε) *
          ∑ X ∈ 𝒳, (∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X))) * Real.exp (-((κ - 1) * dM X)) := by
        rw [mul_sum]
      _ ≤ 2 * Real.exp 5 * CH * εc * sF * eS ^ (1 / 4 - 7 * ε) * (32 * Kpol * pβ) :=
        mul_le_mul_of_nonneg_left hσsum hK0
      _ = 64 * (Real.exp 5 * (CH * εc * sF * eS ^ (1 / 4 - 7 * ε) * Kpol * pβ)) := by ring
      _ ≤ 64 * (9500 / 64 * (CH * εc * sF * eS ^ (1 / 4 - 7 * ε) * Kpol * pβ)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 9500 * CH * sF * Kpol * eS ^ (1 / 4 - 7 * ε) * pβ * εc := by ring
  -- the rooted sums of one polymer
  have hRX : ∀ X ∈ 𝒳, ∀ (p : ℕ) (j : J), hG ^ p *
      ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
        ‖b'.ExteriorAlgebra.repr (mapDeriv f g (E X)) s‖ * setDistWeight ϑ dP s ≤
      2 * Real.exp 5 * CH * εc * sF ^ 2 * eS ^ (1 / 4 - 7 * ε) * ((p : ℝ) ^ 2 * (1 / 5) ^ p) *
        (Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X))) := by
    intro X hX p j
    have hφ0 : ∀ k, 0 < Real.exp (-(γ / 4 * eX X k)) := fun k ↦ Real.exp_pos _
    have hφ1 : ∀ k, Real.exp (-(γ / 4 * eX X k)) ≤ 1 := fun k ↦
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (div_nonneg hγ (by norm_num))
        (Nat.cast_nonneg _)))
    have hψ0 : ∀ k, 0 < Real.exp (-(γ / 4 * eX X k)) / sF := fun k ↦ div_pos (hφ0 k) hsF0
    have hψ1 : ∀ k, Real.exp (-(γ / 4 * eX X k)) / sF ≤ 1 := fun k ↦
      div_le_one_of_le₀ ((hφ1 k).trans hsF) hsF0.le
    have hout : ∀ (φ : M →ₗ[R] N) (ψ : J → ℝ), (∀ k, 0 < ψ k) → (∀ k, ψ k ≤ 1) → ∀ i,
        (∑ k, ‖b'.repr (φ (b i)) k‖ * Real.exp (ϑ * eX X k) ≤
          ∑ k, ‖b'.repr (φ (b i)) k‖ * Real.exp (ϑ * eX X k) / ψ k) ∧
        ∀ j', ‖b'.repr (φ (b i)) j'‖ * Real.exp (ϑ * eX X j') ≤
          ψ j' * ∑ k, ‖b'.repr (φ (b i)) k‖ * Real.exp (ϑ * eX X k) / ψ k := by
      intro φ ψ hψ0' hψ1' i
      have hterm0 : ∀ k, 0 ≤ ‖b'.repr (φ (b i)) k‖ * Real.exp (ϑ * eX X k) / ψ k := fun k ↦
        div_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (hψ0' k).le
      refine ⟨sum_le_sum fun k _ ↦ le_div_self (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        (hψ0' k) (hψ1' k), fun j' ↦ ?_⟩
      have h1 : ‖b'.repr (φ (b i)) j'‖ * Real.exp (ϑ * eX X j') / ψ j' ≤
          ∑ k, ‖b'.repr (φ (b i)) k‖ * Real.exp (ϑ * eX X k) / ψ k :=
        single_le_sum (f := fun k ↦ ‖b'.repr (φ (b i)) k‖ * Real.exp (ϑ * eX X k) / ψ k)
          (fun k _ ↦ hterm0 k) (mem_univ j')
      calc ‖b'.repr (φ (b i)) j'‖ * Real.exp (ϑ * eX X j')
          = ‖b'.repr (φ (b i)) j'‖ * Real.exp (ϑ * eX X j') / ψ j' * ψ j' :=
            (div_mul_cancel₀ _ (hψ0' j').ne').symm
        _ ≤ (∑ k, ‖b'.repr (φ (b i)) k‖ * Real.exp (ϑ * eX X k) / ψ k) * ψ j' :=
            mul_le_mul_of_nonneg_right h1 (hψ0' j').le
        _ = _ := mul_comm _ _
    obtain ⟨δb, hδb⟩ : ∃ δb, δb = 2 * Real.exp 2 * CH * εc * sF ^ 2 * Real.exp (-(ϑ * dXP X)) :=
      ⟨_, rfl⟩
    have hδb0 : 0 ≤ δb := by
      rw [hδb]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Real.exp_pos 2).le) hCH) hεc) (pow_nonneg hsF0.le 2)) (Real.exp_pos _).le
    obtain ⟨wX, hwX_in, hwX_out⟩ : ∃ wX : I → ℝ, (∀ i ∈ supp X, wX i = hL) ∧
        (∀ i ∉ supp X, wX i = ∑ k, ‖b'.repr (f (b i)) k‖ * Real.exp (ϑ * eX X k) /
          Real.exp (-(γ / 4 * eX X k))) :=
      ⟨fun i ↦ if i ∈ supp X then hL else ∑ k, ‖b'.repr (f (b i)) k‖ *
          Real.exp (ϑ * eX X k) / Real.exp (-(γ / 4 * eX X k)),
        fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
    obtain ⟨δX, hδX_in, hδX_out⟩ : ∃ δX : I → ℝ, (∀ i ∈ supp X, δX i = δb) ∧
        (∀ i ∉ supp X, δX i = ∑ k, ‖b'.repr (g (b i)) k‖ * Real.exp (ϑ * eX X k) /
          (Real.exp (-(γ / 4 * eX X k)) / sF)) :=
      ⟨fun i ↦ if i ∈ supp X then δb else ∑ k, ‖b'.repr (g (b i)) k‖ *
          Real.exp (ϑ * eX X k) / (Real.exp (-(γ / 4 * eX X k)) / sF),
        fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
    have hf : ∀ i, ∑ k, ‖b'.repr (f (b i)) k‖ * Real.exp (ϑ * eX X k) ≤ wX i := by
      intro i
      by_cases hi : i ∈ supp X
      · rw [hwX_in i hi]
        exact hleg X hX i hi
      · rw [hwX_out i hi]
        exact (hout f _ hφ0 hφ1 i).1
    have hF : ∀ i j', ‖b'.repr (f (b i)) j'‖ * Real.exp (ϑ * eX X j') ≤
        Real.exp (-(γ / 4 * eX X j')) * wX i := by
      intro i j'
      by_cases hi : i ∈ supp X
      · rw [hwX_in i hi]
        exact hfix X hX i hi j'
      · rw [hwX_out i hi]
        exact (hout f _ hφ0 hφ1 i).2 j'
    have hg : ∀ i, ∑ k, ‖b'.repr (g (b i)) k‖ * Real.exp (ϑ * eX X k) ≤ δX i := by
      intro i
      by_cases hi : i ∈ supp X
      · rw [hδX_in i hi, hδb]
        exact hinv _ (hlegD₂ X hX i hi)
      · rw [hδX_out i hi]
        exact (hout g _ hψ0 hψ1 i).1
    have hG' : ∀ i j', ‖b'.repr (g (b i)) j'‖ * Real.exp (ϑ * eX X j') ≤
        Real.exp (-(γ / 4 * eX X j')) / sF * δX i := by
      intro i j'
      by_cases hi : i ∈ supp X
      · rw [hδX_in i hi, hδb]
        refine (hinv _ (hfixD X hX i hi j')).trans (le_of_eq ?_)
        rw [div_mul_eq_mul_div (Real.exp (-(γ / 4 * eX X j'))) sF, eq_div_iff hsF0.ne']
        ring
      · rw [hδX_out i hi]
        exact (hout g _ hψ0 hψ1 i).2 j'
    have hc0 : 0 ≤ Real.exp (ϑ * (DX X + dXP X)) := (Real.exp_pos _).le
    have hroot := rootSumDeg_mapDeriv_le b b' hc0 (hω X) (hW X hX) hf hg hF hG' (E X) p j
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
        ‖b.ExteriorAlgebra.repr (E X) s‖ := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact sum_nonneg fun s _ ↦ norm_nonneg _
    have hΔ : ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
        ‖b.ExteriorAlgebra.repr (E X) s‖ * ∑ i ∈ s, δX i * ∏ k ∈ s.erase i, wX k =
        δb * ((p : ℝ) * hL ^ (p - 1)) * S := by
      rw [hS, mul_sum]
      refine sum_congr rfl fun s hs ↦ ?_
      have hcard : s.card = p := (mem_filter.1 hs).2
      by_cases h0 : b.ExteriorAlgebra.repr (E X) s = 0
      · simp [h0]
      · have hsub := hsupp X hX s h0
        have hi_eq : ∀ i ∈ s, δX i * ∏ k ∈ s.erase i, wX k = δb * hL ^ (p - 1) := by
          intro i hi
          rw [hδX_in i (hsub hi), prod_congr rfl fun k hk ↦ hwX_in k (hsub (mem_of_mem_erase hk)),
            prod_const, card_erase_of_mem hi, hcard]
        rw [sum_congr rfl hi_eq, sum_const, nsmul_eq_mul, hcard]
        ring
    have hsubE : (5 * hL * hG) ^ p * S ≤ weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X) := by
      rw [hS, mul_sum]
      calc ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
            (5 * hL * hG) ^ p * ‖b.ExteriorAlgebra.repr (E X) s‖
          = ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
            ‖b.ExteriorAlgebra.repr (E X) s‖ * ∏ _i ∈ s, (5 * hL * hG) :=
            sum_congr rfl fun s hs ↦ by
              rw [prod_const, (mem_filter.1 hs).2, mul_comm ((5 * hL * hG) ^ p)]
        _ ≤ weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ ↦
              mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ ↦ h5)
    have e5 : ∀ m : ℕ, (1 / 5 : ℝ) ^ m * (5 * hL * hG) ^ m = (hL * hG) ^ m := by
      intro m
      rw [← mul_pow]
      congr 1
      ring
    have hscal : (1 / sF + ((p - 1 : ℕ) : ℝ)) * ((p : ℝ) * hL ^ (p - 1)) * hG ^ p ≤
        (p : ℝ) ^ 2 * (1 / 5) ^ p * (5 * hL * hG) ^ p := by
      rcases p with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        have h1 : 1 / sF ≤ 1 := div_le_one_of_le₀ hsF hsF0.le
        have h2 : hL ^ m ≤ hL ^ (m + 1) := pow_le_pow_right₀ hhL (Nat.le_succ m)
        have h3 : 1 / sF + (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        calc (1 / sF + (m : ℝ)) * (((m + 1 : ℕ) : ℝ) * hL ^ m) * hG ^ (m + 1)
            ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * hL ^ (m + 1)) * hG ^ (m + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 hm0)
                (mul_nonneg hm0 (pow_nonneg hL0 _)) hm0) (pow_nonneg hhG _)
          _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / 5) ^ (m + 1) * (5 * hL * hG) ^ (m + 1) := by
              rw [mul_assoc _ ((1 / 5 : ℝ) ^ (m + 1)), e5]
              ring
    have hcφ : 0 ≤ Real.exp (ϑ * (DX X + dXP X)) * δb * Real.exp (-(γ / 4 * eX X j)) :=
      mul_nonneg (mul_nonneg hc0 hδb0) (hφ0 j).le
    have hq0 : 0 ≤ (p : ℝ) ^ 2 * (1 / 5) ^ p :=
      mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
    have hrest0 : 0 ≤ Real.exp (-(γ / 4 * eX X j)) * ((p : ℝ) ^ 2 * (1 / 5) ^ p) *
        eS ^ (1 / 4 - 7 * ε) := mul_nonneg (mul_nonneg (hφ0 j).le hq0) hwE0.le
    have h2e0 : 0 ≤ 2 * Real.exp 2 * CH * εc * sF ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 2).le) hCH) hεc)
        (pow_nonneg hsF0.le 2)
    calc hG ^ p * ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
          ‖b'.ExteriorAlgebra.repr (mapDeriv f g (E X)) s‖ * setDistWeight ϑ dP s
        ≤ hG ^ p * (Real.exp (ϑ * (DX X + dXP X)) * ((Real.exp (-(γ / 4 * eX X j)) / sF +
            Real.exp (-(γ / 4 * eX X j)) * ((p - 1 : ℕ) : ℝ)) *
              (δb * ((p : ℝ) * hL ^ (p - 1)) * S))) := by
          rw [← hΔ]
          exact mul_le_mul_of_nonneg_left hroot (pow_nonneg hhG p)
      _ = Real.exp (ϑ * (DX X + dXP X)) * δb * Real.exp (-(γ / 4 * eX X j)) *
            ((1 / sF + ((p - 1 : ℕ) : ℝ)) * ((p : ℝ) * hL ^ (p - 1)) * hG ^ p) * S := by
          ring
      _ ≤ Real.exp (ϑ * (DX X + dXP X)) * δb * Real.exp (-(γ / 4 * eX X j)) *
            ((p : ℝ) ^ 2 * (1 / 5) ^ p * (5 * hL * hG) ^ p) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscal hcφ) hS0
      _ = Real.exp (ϑ * (DX X + dXP X)) * δb * Real.exp (-(γ / 4 * eX X j)) *
            ((p : ℝ) ^ 2 * (1 / 5) ^ p) * ((5 * hL * hG) ^ p * S) := by
          ring
      _ ≤ Real.exp (ϑ * (DX X + dXP X)) * δb * Real.exp (-(γ / 4 * eX X j)) *
            ((p : ℝ) ^ 2 * (1 / 5) ^ p) * (eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X))) :=
          mul_le_mul_of_nonneg_left (hsubE.trans (hE X hX)) (mul_nonneg hcφ hq0)
      _ = Real.exp (ϑ * DX X) * Real.exp (-(κ * dM X)) * (Real.exp (ϑ * dXP X) * δb) *
            (Real.exp (-(γ / 4 * eX X j)) * ((p : ℝ) ^ 2 * (1 / 5) ^ p) *
              eS ^ (1 / 4 - 7 * ε)) := by
          rw [hcX]
          ring
      _ = Real.exp (ϑ * DX X) * Real.exp (-(κ * dM X)) * (2 * Real.exp 2 * CH * εc * sF ^ 2) *
            (Real.exp (-(γ / 4 * eX X j)) * ((p : ℝ) ^ 2 * (1 / 5) ^ p) *
              eS ^ (1 / 4 - 7 * ε)) := by
          rw [hδb, hcancel]
      _ ≤ Real.exp 3 * Real.exp (-((κ - 1) * dM X)) * (2 * Real.exp 2 * CH * εc * sF ^ 2) *
            (Real.exp (-(γ / 4 * eX X j)) * ((p : ℝ) ^ 2 * (1 / 5) ^ p) *
              eS ^ (1 / 4 - 7 * ε)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdecay X hX) h2e0) hrest0
      _ = 2 * Real.exp 5 * CH * εc * sF ^ 2 * eS ^ (1 / 4 - 7 * ε) *
            ((p : ℝ) ^ 2 * (1 / 5) ^ p) *
              (Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X))) := by
          rw [← he32]
          ring
  have hBp : ∀ (p : ℕ) (j : J), hG ^ p * ∑ X ∈ 𝒳,
      ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
        ‖b'.ExteriorAlgebra.repr ((fun X ↦ mapDeriv f g (E X)) X) s‖ * setDistWeight ϑ dP s ≤
      (fun p : ℕ ↦ 2 * Real.exp 5 * CH * εc * sF ^ 2 * eS ^ (1 / 4 - 7 * ε) *
        ((p : ℝ) ^ 2 * (1 / 5) ^ p) * (32 * Kpol)) p := by
    intro p j
    have hC0 : 0 ≤ 2 * Real.exp 5 * CH * εc * sF ^ 2 * eS ^ (1 / 4 - 7 * ε) *
        ((p : ℝ) ^ 2 * (1 / 5) ^ p) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Real.exp_pos 5).le) hCH) hεc) (pow_nonneg hsF0.le 2)) hwE0.le)
        (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _))
    dsimp only
    rw [mul_sum]
    calc ∑ X ∈ 𝒳, hG ^ p * ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
          ‖b'.ExteriorAlgebra.repr (mapDeriv f g (E X)) s‖ * setDistWeight ϑ dP s
        ≤ ∑ X ∈ 𝒳, 2 * Real.exp 5 * CH * εc * sF ^ 2 * eS ^ (1 / 4 - 7 * ε) *
            ((p : ℝ) ^ 2 * (1 / 5) ^ p) *
              (Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X))) :=
          sum_le_sum fun X hX ↦ hRX X hX p j
      _ = 2 * Real.exp 5 * CH * εc * sF ^ 2 * eS ^ (1 / 4 - 7 * ε) *
            ((p : ℝ) ^ 2 * (1 / 5) ^ p) *
              ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X)) := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpol j) hC0
  have hB0 : 0 ≤ fun p : ℕ ↦ 2 * Real.exp 5 * CH * εc * sF ^ 2 * eS ^ (1 / 4 - 7 * ε) *
      ((p : ℝ) ^ 2 * (1 / 5) ^ p) * (32 * Kpol) := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) (Real.exp_pos 5).le) hCH) hεc) (pow_nonneg hsF0.le 2)) hwE0.le)
      (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _))) (mul_nonneg (by norm_num) hKpol)
  have hyz : ∀ s : Finset J, s.Nonempty →
      ‖b'.ExteriorAlgebra.repr (∑ X ∈ 𝒳, mapDeriv f g (E X)) s‖ ≤
        ‖b'.ExteriorAlgebra.repr (0 : ExteriorAlgebra R N) s‖ +
          ∑ X ∈ 𝒳, ‖b'.ExteriorAlgebra.repr ((fun X ↦ mapDeriv f g (E X)) X) s‖ := by
    intro s _
    rw [map_zero, Finsupp.zero_apply, norm_zero, zero_add, map_sum, Finsupp.finsetSum_apply]
    exact norm_sum_le _ _
  have hmain := treeRootNorm_le_add_of_norm_repr_le b' hhG hW0 𝒳 _ 0
    (fun X ↦ mapDeriv f g (E X)) hyz hB0 hBp
  have hzero : treeRootNorm b' hG (setDistWeight ϑ dP) (0 : ExteriorAlgebra R N) = 0 := by
    simp [treeRootNorm, Real.iSup_const_zero]
  have hsq : ∀ n : ℕ, ∑ p ∈ range n, (p : ℝ) ^ 2 * (1 / 5) ^ p =
      15 / 32 - (5 / 4 * (n : ℝ) ^ 2 + 5 / 8 * n + 15 / 32) * (1 / 5) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  have hsq' : ∀ n : ℕ, ∑ p ∈ range n, (p : ℝ) ^ 2 * (1 / 5) ^ p ≤ 15 / 32 := by
    intro n
    rw [hsq]
    have : 0 ≤ (5 / 4 * (n : ℝ) ^ 2 + 5 / 8 * n + 15 / 32) * (1 / 5 : ℝ) ^ n := by positivity
    linarith
  have hY : 0 ≤ CH * εc * sF ^ 2 * eS ^ (1 / 4 - 7 * ε) * Kpol :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCH hεc) (pow_nonneg hsF0.le 2)) hwE0.le)
      hKpol
  have hρ : treeRootNorm b' hG (setDistWeight ϑ dP) (∑ X ∈ 𝒳, mapDeriv f g (E X)) ≤
      9500 * CH * sF ^ 2 * Kpol * eS ^ (1 / 4 - 7 * ε) * εc := by
    refine hmain.trans ?_
    rw [hzero, zero_add]
    have h := mul_le_mul_of_nonneg_right he5.le hY
    calc ∑ p ∈ range (Fintype.card J + 1), 2 * Real.exp 5 * CH * εc * sF ^ 2 *
          eS ^ (1 / 4 - 7 * ε) * ((p : ℝ) ^ 2 * (1 / 5) ^ p) * (32 * Kpol)
        = 64 * (Real.exp 5 * (CH * εc * sF ^ 2 * eS ^ (1 / 4 - 7 * ε) * Kpol)) *
          ∑ p ∈ range (Fintype.card J + 1), (p : ℝ) ^ 2 * (1 / 5) ^ p := by
          rw [mul_sum]
          exact sum_congr rfl fun p _ ↦ by ring
      _ ≤ 64 * (Real.exp 5 * (CH * εc * sF ^ 2 * eS ^ (1 / 4 - 7 * ε) * Kpol)) * (15 / 32) :=
          mul_le_mul_of_nonneg_left (hsq' _)
            (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos 5).le hY))
      _ ≤ 9500 * CH * sF ^ 2 * Kpol * eS ^ (1 / 4 - 7 * ε) * εc := by
          nlinarith [h, hY]
  exact ⟨hN, hρ⟩

end AbelianGauge
