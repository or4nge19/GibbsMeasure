/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionTreeNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormAdd

/-!
# The differentiated tree norms of the polymer interaction

QED3.tex 31a47c5, prop:interacting-differentiated-norms (l.18519-18549, proof l.18551-18761), as
one statement: `treeNorms_polymerInteraction_le_of_terms`, a REDUCTION at one value of the marks.
Its first line is `ExteriorAlgebra.treeRootNorm_neg_add_sum_map_sub_algebraMap_le` (l.18535-18536)
on the premises (a)-(f) listed there. Its second and third lines (l.18537-18543) are the final
additions of the proof: "Adding the three types of term, using `w_*^E ≤ 1/8`, `C_K ≤ C_H s_F²`,
and `C_H ≥ 2`, proves the second line with `C_V^ins = 10³ C_H² s_F⁴ K_pol`" (l.18692-18695) and
"Adding the quadratic term proves the last line" (l.18757-18758), from the printed bounds of the
terms, which are premises: the coarse quadratic derivative (l.18633-18636), the activity-kernel
derivative (l.18641-18649), the differentiated leg (l.18651-18689), the differentiated coarse
quadratic term (l.18703-18708) and the four kernel types with `∂_c ∂_{c'} V₀` (l.18750-18756).
In the monomial reading of `TreeNorm`, `ρ_G = treeRootNorm`, `N_G = treeSumNorm`,
`w_δ = diamWeight`, `w_{P_c} = setDistWeight` (l.18440-18455).
-/

@[expose] public section

noncomputable section

open Finset Module ExteriorAlgebra

namespace AbelianGauge

variable {R N J M I : Type*} [SeminormedCommRing R] [AddCommGroup N] [Module R N] [Fintype J]
  [LinearOrder J] [AddCommGroup M] [Module R M] [Fintype I] [LinearOrder I]

/-- **The three lines of eq:interacting-differentiated-norms, a REDUCTION** (QED3.tex 31a47c5
prop:interacting-differentiated-norms, l.18519-18549; proof l.18551-18761) at one value of the
marks; the derivatives `∂_c V₊`, `∂_c ∂_{c'} V₊`, `∂_c ∂_{c'} V₀` are data. PREMISES, named
first: line (1), the premises (a)-(f) of
`ExteriorAlgebra.treeRootNorm_neg_add_sum_map_sub_algebraMap_le` (`hE`, `hsupp`, `hleg`, `hfix`,
`hd0`, `hd`, `hDX`, `hdiam`, `hpol`, `hQ`); line (2), the three types of term (l.18630-18633),
`∂_c V₊ = T₁ + T₂ + T₃`, with the printed `N_G` and `ρ_G` bounds of the coarse quadratic
derivative `T₁` (l.18633-18636), of the activity-kernel derivative `T₂` (l.18647-18649) and of the
differentiated legs `T₃` (l.18675-18677, l.18688-18689), and `ε_c ≤ q_x` (l.18636),
`w_*^E ≤ 1/8`, `C_K ≤ C_H s_F²`, `C_H ≥ 2` (l.18692-18694); line (3),
`∂_c ∂_{c'} V₊ = Q₂ + K₄` with the printed bound of the differentiated coarse quadratic term `Q₂`
(l.18703-18708) and of the four kernel types `K₄` together with `∂_c ∂_{c'} V₀` (l.18750-18756).
The letters: `h_G ≥ 1` (`h_G = 1 + g`, l.17784), `K_pol ≥ 1` (`K_pol = 72⁵⁴/36`, l.8843),
`ϑ₀ ≤ γ^F/8` (l.17788), `0 < γ^F ≤ 1`, `M ≥ 0`, and `q_x`, `ε_c`, `p_β` nonnegative parameters.
The tree-smallness conditions eq:interacting-tree-smallness (l.18521-18528) enter only through
premise (a), and `α_G r̄ ≤ 1/2` is not used. CONCLUSION, with `s_F = (24/γ^F)³`,
`C_V^ins = 10³ C_H² s_F⁴ K_pol` and `d_sep ≥ 6M + 8` (l.18529-18533): the three lines
(l.18534-18545), `ρ_G(V₊; w_δ) ≤ r̄`, `N_G(∂_c V₊; w_{P_c}) ≤ q_x C_V^ins h_G² p_β`,
`ρ_G(∂_c V₊; w_{P_c}) ≤ q_x C_V^ins h_G²` and
`N_G(∂_c ∂_{c'} V₊; 1) + |∂_c ∂_{c'} V₀| ≤ q_x² C_V^ins h_G² p_β e^{-ϑ₀(d_sep - 4M - 6)}`. The
printed constants are met with room: the second line with `612` and `680` in place of `10³`, the
third with `272`. -/
theorem treeNorms_polymerInteraction_le_of_terms {P : Type*} (b : Basis I R M)
    (b' : Basis J R N) (f : M →ₗ[R] N) (𝒳 : Finset P) (E : P → ExteriorAlgebra R M)
    (Q : ExteriorAlgebra R N) (supp : P → Finset I) (d : J → J → ℕ) (eX : P → J → ℕ)
    (DX dM : P → ℝ) (dP : J → ℕ) (DV T₁ T₂ T₃ DDV Q₂ K₄ : ExteriorAlgebra R N) (DDV₀ : R)
    {hL hG ϑ γ κ Kpol CK eS ε M αG CH sF CV qx εc pβ dsep : ℝ}
    (_hsmall₁ : 5 * hL * hG ≤ eS ^ (-1 / 4 + ε)) (_hsmall₂ : (4 + M ^ 3 / 2) * eS ^ ε ≤ 1)
    (_hsmall₃ : αG * (4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε)) ≤
      1 / 2)
    (hsep : 6 * M + 8 ≤ dsep) (hsF : sF = (24 / γ) ^ 3)
    (hCV : CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * Kpol)
    (hhL : 0 ≤ hL) (hhG : 1 ≤ hG) (hϑ : 0 ≤ ϑ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hKpol : 1 ≤ Kpol)
    (heS : 0 < eS) (hM : 0 ≤ M) (hϑγ : ϑ ≤ γ / 8) (hqx : 0 ≤ qx) (hεc0 : 0 ≤ εc) (hpβ : 0 ≤ pβ)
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
    (hQ : treeRootNorm b' hG (diamWeight ϑ d) Q ≤ 4 * hG ^ 2 * CK * eS ^ (2 * ε))
    (hDV : DV = T₁ + T₂ + T₃)
    (hT₁N : treeSumNorm b' hG (setDistWeight ϑ dP) T₁ ≤ 8 * hG ^ 2 * CK * εc * pβ)
    (hT₁ρ : treeRootNorm b' hG (setDistWeight ϑ dP) T₁ ≤ 4 * hG ^ 2 * CK * εc)
    (hT₂N : treeSumNorm b' hG (setDistWeight ϑ dP) T₂ ≤
      Real.exp 3 * Kpol * pβ * qx * eS ^ (1 / 4 - 7 * ε))
    (hT₂ρ : treeRootNorm b' hG (setDistWeight ϑ dP) T₂ ≤ 650 * Kpol * qx * eS ^ (1 / 4 - 7 * ε))
    (hT₃N : treeSumNorm b' hG (setDistWeight ϑ dP) T₃ ≤
      9500 * CH * sF * Kpol * eS ^ (1 / 4 - 7 * ε) * pβ * εc)
    (hT₃ρ : treeRootNorm b' hG (setDistWeight ϑ dP) T₃ ≤
      9500 * CH * sF ^ 2 * Kpol * eS ^ (1 / 4 - 7 * ε) * εc)
    (hεc : εc ≤ qx) (hwE : eS ^ (1 / 4 - 7 * ε) ≤ 1 / 8) (hCK : CK ≤ CH * sF ^ 2)
    (hCH : 2 ≤ CH) (hDDV : DDV = Q₂ + K₄)
    (hQ₂ : treeSumNorm b' hG (fun _ ↦ 1) Q₂ ≤
      16 * hG ^ 2 * CH ^ 2 * sF ^ 3 * pβ * qx ^ 2 * Real.exp (-(γ / 2 * dsep)))
    (hK₄ : treeSumNorm b' hG (fun _ ↦ 1) K₄ + ‖DDV₀‖ ≤
      256 * CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 * Real.exp (-(ϑ * (dsep - 4 * M - 4)))) :
    treeRootNorm b' hG (diamWeight ϑ d)
        (-Q + ∑ X ∈ 𝒳, ExteriorAlgebra.map f (E X) -
          algebraMap R (ExteriorAlgebra R N) (∑ X ∈ 𝒳, algebraMapInv (E X))) ≤
      4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε) ∧
    treeSumNorm b' hG (setDistWeight ϑ dP) DV ≤ qx * CV * hG ^ 2 * pβ ∧
    treeRootNorm b' hG (setDistWeight ϑ dP) DV ≤ qx * CV * hG ^ 2 ∧
    treeSumNorm b' hG (fun _ ↦ 1) DDV + ‖DDV₀‖ ≤
      qx ^ 2 * CV * hG ^ 2 * pβ * Real.exp (-(ϑ * (dsep - 4 * M - 6))) := by
  have hG0 : 0 ≤ hG := zero_le_one.trans hhG
  have hK0 : 0 ≤ Kpol := zero_le_one.trans hKpol
  have hCH0 : 0 ≤ CH := by linarith
  have hwE0 : 0 ≤ eS ^ (1 / 4 - 7 * ε) := (Real.rpow_pos_of_pos heS _).le
  have hsF1 : 1 ≤ sF := by
    rw [hsF]
    exact one_le_pow₀ ((one_le_div hγ).2 (by linarith))
  have hsF0 : 0 ≤ sF := zero_le_one.trans hsF1
  have hsF2 : sF ^ 2 ≤ sF ^ 4 := pow_le_pow_right₀ hsF1 (by norm_num)
  have hsF3 : sF ^ 3 ≤ sF ^ 4 := pow_le_pow_right₀ hsF1 (by norm_num)
  have hsF14 : sF ≤ sF ^ 4 := by
    have h := pow_le_pow_right₀ hsF1 (show 1 ≤ 4 by norm_num)
    rwa [pow_one] at h
  have hG2 : 1 ≤ hG ^ 2 := one_le_pow₀ hhG
  have hCH2 : 2 * CH ≤ CH ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hCH hCH0
    rw [sq]
    linarith
  have hCHh : CH ≤ CH ^ 2 / 2 := by linarith
  have hCV' : CV = 1000 * (CH ^ 2 * sF ^ 4 * Kpol) := by
    rw [hCV]
    ring
  have hP0 : 0 ≤ CH ^ 2 * sF ^ 4 := by positivity
  have hb2 : 1 ≤ CH ^ 2 * sF ^ 4 * hG ^ 2 := by
    have h1 : 1 ≤ CH ^ 2 := by linarith
    have h2 : 1 ≤ sF ^ 4 := one_le_pow₀ hsF1
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ CH ^ 2 * sF ^ 4 * hG ^ 2 :=
        mul_le_mul (mul_le_mul h1 h2 zero_le_one (sq_nonneg CH)) hG2 zero_le_one hP0
  have ha1 : CK * εc ≤ CH * sF ^ 2 * qx := by
    linarith [mul_le_mul_of_nonneg_right hCK hεc0,
      mul_le_mul_of_nonneg_left hεc (mul_nonneg hCH0 (sq_nonneg sF))]
  have ha2 : CH * sF ^ 2 ≤ CH ^ 2 * sF ^ 4 * Kpol := by
    have e1 : CH ≤ CH ^ 2 := by linarith
    calc CH * sF ^ 2 ≤ CH ^ 2 * sF ^ 4 := mul_le_mul e1 hsF2 (sq_nonneg sF) (sq_nonneg CH)
      _ ≤ CH ^ 2 * sF ^ 4 * Kpol := le_mul_of_one_le_right hP0 hKpol
  have ha : CK * εc ≤ CH ^ 2 * sF ^ 4 * Kpol * qx :=
    ha1.trans (mul_le_mul_of_nonneg_right ha2 hqx)
  have hc1 : eS ^ (1 / 4 - 7 * ε) * εc ≤ qx / 8 := by
    linarith [mul_le_mul_of_nonneg_right hwE hεc0]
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
  have hZ0 : 0 ≤ qx * CH ^ 2 * sF ^ 4 * Kpol :=
    mul_nonneg (mul_nonneg (mul_nonneg hqx (sq_nonneg CH)) (pow_nonneg hsF0 4)) hK0
  refine ⟨ExteriorAlgebra.treeRootNorm_neg_add_sum_map_sub_algebraMap_le b b' f 𝒳 E Q supp d eX
    DX dM hhL hG0 hϑ hγ.le hK0 heS hE hsupp hleg hfix hd0 hd hDX hdiam hpol hQ, ?_, ?_, ?_⟩
  · have hW0 : 0 ≤ setDistWeight ϑ dP := fun s ↦ zero_le_one.trans (one_le_setDistWeight hϑ dP s)
    have hN : treeSumNorm b' hG (setDistWeight ϑ dP) DV ≤
        treeSumNorm b' hG (setDistWeight ϑ dP) T₁ + treeSumNorm b' hG (setDistWeight ϑ dP) T₂ +
          treeSumNorm b' hG (setDistWeight ϑ dP) T₃ := by
      rw [hDV]
      exact (treeSumNorm_add_le b' hG0 hW0 (T₁ + T₂) T₃).trans
        (add_le_add (treeSumNorm_add_le b' hG0 hW0 T₁ T₂) le_rfl)
    have hA : 8 * hG ^ 2 * CK * εc * pβ ≤ 8 * (qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2 * pβ) := by
      have h := mul_le_mul_of_nonneg_left ha
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg hG)) hpβ)
      linarith
    have hB : Real.exp 3 * Kpol * pβ * qx * eS ^ (1 / 4 - 7 * ε) ≤
        4 * (qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2 * pβ) := by
      have b1 : Real.exp 3 * eS ^ (1 / 4 - 7 * ε) ≤ 4 := by
        have h := mul_le_mul_of_nonneg_left hwE (Real.exp_pos 3).le
        linarith
      have hk : 0 ≤ Kpol * pβ * qx := mul_nonneg (mul_nonneg hK0 hpβ) hqx
      calc Real.exp 3 * Kpol * pβ * qx * eS ^ (1 / 4 - 7 * ε)
          = (Real.exp 3 * eS ^ (1 / 4 - 7 * ε)) * (Kpol * pβ * qx) := by ring
        _ ≤ 4 * (Kpol * pβ * qx) := mul_le_mul_of_nonneg_right b1 hk
        _ ≤ 4 * (Kpol * pβ * qx) * (CH ^ 2 * sF ^ 4 * hG ^ 2) :=
          le_mul_of_one_le_right (mul_nonneg (by norm_num) hk) hb2
        _ = 4 * (qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2 * pβ) := by ring
    have hC : 9500 * CH * sF * Kpol * eS ^ (1 / 4 - 7 * ε) * pβ * εc ≤
        600 * (qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2 * pβ) := by
      have c2 : CH * sF ≤ CH ^ 2 / 2 * sF ^ 4 :=
        mul_le_mul hCHh hsF14 hsF0 (by positivity)
      have k1 : CH * sF * (eS ^ (1 / 4 - 7 * ε) * εc) ≤ CH ^ 2 / 2 * sF ^ 4 * (qx / 8) :=
        mul_le_mul c2 hc1 (mul_nonneg hwE0 hεc0) (by positivity)
      have hk : 0 ≤ 9500 * (Kpol * pβ) := mul_nonneg (by norm_num) (mul_nonneg hK0 hpβ)
      have k2 := mul_le_mul_of_nonneg_left k1 hk
      have hZ1 : qx * CH ^ 2 * sF ^ 4 * Kpol * pβ ≤
          qx * CH ^ 2 * sF ^ 4 * Kpol * pβ * hG ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg hZ0 hpβ) hG2
      linarith [mul_nonneg hZ0 hpβ]
    have hY0 : 0 ≤ qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2 * pβ :=
      mul_nonneg (mul_nonneg hZ0 (sq_nonneg hG)) hpβ
    rw [hCV']
    linarith [hN, hT₁N, hT₂N, hT₃N, hA, hB, hC, hY0]
  · have hW0 : 0 ≤ setDistWeight ϑ dP := fun s ↦ zero_le_one.trans (one_le_setDistWeight hϑ dP s)
    have hρ : treeRootNorm b' hG (setDistWeight ϑ dP) DV ≤
        treeRootNorm b' hG (setDistWeight ϑ dP) T₁ + treeRootNorm b' hG (setDistWeight ϑ dP) T₂ +
          treeRootNorm b' hG (setDistWeight ϑ dP) T₃ := by
      rw [hDV]
      exact (treeRootNorm_add_le b' hG0 hW0 (T₁ + T₂) T₃).trans
        (add_le_add (treeRootNorm_add_le b' hG0 hW0 T₁ T₂) le_rfl)
    have hA : 4 * hG ^ 2 * CK * εc ≤ 4 * (qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2) := by
      have h := mul_le_mul_of_nonneg_left ha
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg hG))
      linarith
    have hB : 650 * Kpol * qx * eS ^ (1 / 4 - 7 * ε) ≤
        82 * (qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2) := by
      have b1 : 650 * eS ^ (1 / 4 - 7 * ε) ≤ 82 := by linarith
      have hk : 0 ≤ Kpol * qx := mul_nonneg hK0 hqx
      calc 650 * Kpol * qx * eS ^ (1 / 4 - 7 * ε)
          = (650 * eS ^ (1 / 4 - 7 * ε)) * (Kpol * qx) := by ring
        _ ≤ 82 * (Kpol * qx) := mul_le_mul_of_nonneg_right b1 hk
        _ ≤ 82 * (Kpol * qx) * (CH ^ 2 * sF ^ 4 * hG ^ 2) :=
          le_mul_of_one_le_right (mul_nonneg (by norm_num) hk) hb2
        _ = 82 * (qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2) := by ring
    have hC : 9500 * CH * sF ^ 2 * Kpol * eS ^ (1 / 4 - 7 * ε) * εc ≤
        594 * (qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2) := by
      have c2 : CH * sF ^ 2 ≤ CH ^ 2 / 2 * sF ^ 4 :=
        mul_le_mul hCHh hsF2 (sq_nonneg sF) (by positivity)
      have k1 : CH * sF ^ 2 * (eS ^ (1 / 4 - 7 * ε) * εc) ≤ CH ^ 2 / 2 * sF ^ 4 * (qx / 8) :=
        mul_le_mul c2 hc1 (mul_nonneg hwE0 hεc0) (by positivity)
      have hk : 0 ≤ 9500 * Kpol := mul_nonneg (by norm_num) hK0
      have k2 := mul_le_mul_of_nonneg_left k1 hk
      have hZ1 : qx * CH ^ 2 * sF ^ 4 * Kpol ≤ qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2 :=
        le_mul_of_one_le_right hZ0 hG2
      linarith [hZ0]
    have hY0 : 0 ≤ qx * CH ^ 2 * sF ^ 4 * Kpol * hG ^ 2 := mul_nonneg hZ0 (sq_nonneg hG)
    rw [hCV']
    linarith [hρ, hT₁ρ, hT₂ρ, hT₃ρ, hA, hB, hC, hY0]
  · have hW1 : (0 : Finset J → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
    have hN3 : treeSumNorm b' hG (fun _ ↦ 1) DDV ≤
        treeSumNorm b' hG (fun _ ↦ 1) Q₂ + treeSumNorm b' hG (fun _ ↦ 1) K₄ := by
      rw [hDDV]
      exact treeSumNorm_add_le b' hG0 hW1 Q₂ K₄
    have hdsep0 : 0 ≤ dsep := by linarith
    have f1 : Real.exp (-(γ / 2 * dsep)) ≤ Real.exp (-(ϑ * (dsep - 4 * M - 6))) :=
      Real.exp_le_exp.2 (by
        linarith [mul_le_mul_of_nonneg_right hϑγ hdsep0, mul_nonneg hγ.le hdsep0,
          mul_nonneg hϑ hM])
    have f2 : Real.exp (-(ϑ * (dsep - 4 * M - 4))) ≤ Real.exp (-(ϑ * (dsep - 4 * M - 6))) :=
      Real.exp_le_exp.2 (by linarith)
    have hEe := Real.exp_pos (-(ϑ * (dsep - 4 * M - 6)))
    have g1 : 16 * hG ^ 2 * CH ^ 2 * sF ^ 3 * pβ * qx ^ 2 * Real.exp (-(γ / 2 * dsep)) ≤
        16 * hG ^ 2 * CH ^ 2 * pβ * qx ^ 2 *
          (sF ^ 4 * Kpol * Real.exp (-(ϑ * (dsep - 4 * M - 6)))) := by
      have s1 : sF ^ 3 * Real.exp (-(γ / 2 * dsep)) ≤
          sF ^ 4 * Kpol * Real.exp (-(ϑ * (dsep - 4 * M - 6))) :=
        mul_le_mul (hsF3.trans (le_mul_of_one_le_right (pow_nonneg hsF0 4) hKpol)) f1
          (Real.exp_pos _).le (mul_nonneg (pow_nonneg hsF0 4) hK0)
      have n1 : 0 ≤ 16 * hG ^ 2 * CH ^ 2 * pβ * qx ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity) hpβ) (sq_nonneg qx)
      have h := mul_le_mul_of_nonneg_left s1 n1
      linarith
    have g2 : 256 * CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 *
          Real.exp (-(ϑ * (dsep - 4 * M - 4))) ≤
        256 * CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 *
          (hG ^ 2 * Real.exp (-(ϑ * (dsep - 4 * M - 6)))) := by
      have s2 : Real.exp (-(ϑ * (dsep - 4 * M - 4))) ≤
          hG ^ 2 * Real.exp (-(ϑ * (dsep - 4 * M - 6))) :=
        f2.trans (le_mul_of_one_le_left hEe.le hG2)
      have n2 : 0 ≤ 256 * CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) hpβ) (sq_nonneg qx)
      exact mul_le_mul_of_nonneg_left s2 n2
    have hV0 : 0 ≤ hG ^ 2 * CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 *
        Real.exp (-(ϑ * (dsep - 4 * M - 6))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hK0) hpβ) (sq_nonneg qx))
        hEe.le
    rw [hCV']
    linarith [hN3, hQ₂, hK₄, g1, g2, hV0]

end AbelianGauge
