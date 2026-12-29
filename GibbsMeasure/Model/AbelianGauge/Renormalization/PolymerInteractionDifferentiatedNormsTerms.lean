/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormQuadratic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionKernelDerivative
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionDifferentiatedNorms

/-!
# The differentiated tree norms with the quadratic terms and the kernel derivative discharged

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18551-18761).

* `AbelianGauge.treeNorms_coarseQuadraticDeriv_le`: the coarse quadratic derivative
  `T₁ = -⟨Ψ̄, ∂_c K Ψ⟩` has `N_G(T₁; w_{P_c}) ≤ 8 h_G² C_K ε_c p_β` and
  `ρ_G(T₁; w_{P_c}) ≤ 4 h_G² C_K ε_c` (l.18633-18636) when the entries of `∂_c K` weighted by
  `w_{P_c}` have total sum `≤ 4 C_K ε_c p_β` and sum `≤ 4 C_K ε_c` on the pairs through every
  argument (`ExteriorAlgebra.treeSumNorm_sum_smul_ι_mul_ι_le`, `treeRootNorm_sum_smul_ι_mul_ι_le`).
* `AbelianGauge.treeSumNorm_coarseQuadraticMixed_le`: the differentiated coarse quadratic term
  `Q₂ = -⟨Ψ̄, ∂_c ∂_{c'} K Ψ⟩` has `N_G(Q₂; 1) ≤ 16 h_G² C_H² s_F³ p_β q_x² e^{-(γ^F/2) d_sep}`
  (l.18703-18708) when the entries of `∂_c ∂_{c'} K` sum to
  `≤ 8 C_H² s_F³ p_β q_x² e^{-(γ^F/2) d_sep}`.
* `AbelianGauge.dsep_sub_le_dist_of_dist_le`: `d₀ ≥ d_sep - 2M - 2` (l.18702) pointwise, from
  `d(P_c⁺, P_c) ≤ M + 1` (l.18660-18661).
* `AbelianGauge.treeNorms_polymerInteraction_le_of_kernels`: the three lines of
  eq:interacting-differentiated-norms with the terms `T₁`, `T₂`, `Q₂` and the activity bound of
  the first line discharged, a REDUCTION alongside `treeNorms_polymerInteraction_le_of_terms`.
-/

@[expose] public section

noncomputable section

open Function Metric Finset Module ExteriorAlgebra

namespace AbelianGauge

/-- **`d₀ ≥ d_sep - 2M - 2`** (QED3.tex 31a47c5 l.18702): if `y` and `y'` lie within `M + 1` of
points `x` and `x'` (`d(P_c⁺, P_c) ≤ M + 1`, l.18660-18661) at distance at least `d_sep`, then
`d(y, y') ≥ d_sep - 2M - 2` (the triangle inequality). -/
theorem dsep_sub_le_dist_of_dist_le {X : Type*} [PseudoMetricSpace X] {x x' y y' : X}
    {dsep M : ℝ} (hsep : dsep ≤ dist x x') (hy : dist y x ≤ M + 1) (hy' : dist y' x' ≤ M + 1) :
    dsep - 2 * M - 2 ≤ dist y y' := by
  have h := dist_triangle4 x y y' x'
  rw [dist_comm x y] at h
  linarith

section Quadratic

variable {R N J : Type*} [SeminormedCommRing R] [AddCommGroup N] [Module R N] [Fintype J]
  [LinearOrder J]

/-- **The coarse quadratic derivative `T₁`** (QED3.tex 31a47c5 l.18633-18639), a REDUCTION.
PREMISE, named first: the entries of the coarse derivative `∂_c K` (`A`, in the coarse generators
`b'`) weighted by `w_{P_c} = setDistWeight ϑ dP` have total sum `≤ 4 C_K ε_c p_β` and sum
`≤ 4 C_K ε_c` on the pairs through every argument (the chain through `z ∈ P_c` of
eq:interacting-coarse-first, l.17472-17479, absorbing `w_{P_c}`, l.18637-18639). CONCLUSION:
`N_G(T₁; w_{P_c}) ≤ 8 h_G² C_K ε_c p_β` and `ρ_G(T₁; w_{P_c}) ≤ 4 h_G² C_K ε_c` for
`T₁ = -∑_{j, j'} A j j' ι (b' j) ι (b' j')` (l.18633-18636). -/
theorem treeNorms_coarseQuadraticDeriv_le (b' : Basis J R N) (A : J → J → R) (dP : J → ℕ)
    {hG ϑ CK εc pβ : ℝ} (hhG : 0 ≤ hG) (hϑ : 0 ≤ ϑ) (hCK : 0 ≤ CK) (hεc : 0 ≤ εc)
    (hN : ∑ j, ∑ j', ‖A j j'‖ * setDistWeight ϑ dP {j, j'} ≤ 4 * CK * εc * pβ)
    (hρ : ∀ u, ∑ j, ∑ j',
      (if u = j ∨ u = j' then ‖A j j'‖ * setDistWeight ϑ dP {j, j'} else 0) ≤ 4 * CK * εc) :
    treeSumNorm b' hG (setDistWeight ϑ dP) (-∑ j, ∑ j', A j j' • (ι R (b' j) * ι R (b' j'))) ≤
      8 * hG ^ 2 * CK * εc * pβ ∧
    treeRootNorm b' hG (setDistWeight ϑ dP) (-∑ j, ∑ j', A j j' • (ι R (b' j) * ι R (b' j'))) ≤
      4 * hG ^ 2 * CK * εc := by
  have hW0 : 0 ≤ setDistWeight ϑ dP := fun s ↦ zero_le_one.trans (one_le_setDistWeight hϑ dP s)
  have hnegN : ∀ x : ExteriorAlgebra R N, treeSumNorm b' hG (setDistWeight ϑ dP) (-x) =
      treeSumNorm b' hG (setDistWeight ϑ dP) x := fun x ↦ by
    simp only [treeSumNorm, setWeightedCoeffNorm, map_neg, Finsupp.neg_apply, norm_neg]
  have hnegR : ∀ x : ExteriorAlgebra R N, treeRootNorm b' hG (setDistWeight ϑ dP) (-x) =
      treeRootNorm b' hG (setDistWeight ϑ dP) x := fun x ↦ by
    simp only [treeRootNorm, map_neg, Finsupp.neg_apply, norm_neg]
  rw [hnegN, hnegR]
  refine ⟨(treeSumNorm_sum_smul_ι_mul_ι_le b' hhG hW0 A).trans ?_,
    (treeRootNorm_sum_smul_ι_mul_ι_le b' hhG hW0 A
      (mul_nonneg (mul_nonneg (by norm_num) hCK) hεc) hρ).trans (le_of_eq (by ring))⟩
  have h := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 2 * hG ^ 2)
  linarith

/-- **The differentiated coarse quadratic term `Q₂`** (QED3.tex 31a47c5 l.18703-18708), a
REDUCTION. PREMISE, named first: the entries of the mixed coarse derivative `∂_c ∂_{c'} K` (`A`,
in the coarse generators `b'`) sum to `≤ 8 C_H² s_F³ p_β q_x² e^{-(γ^F/2) d_sep}`
(eq:interacting-coarse-mixed, l.17481-17488, summed over the chains through `P_c` and
`P_{c'}`). CONCLUSION: `N_G(Q₂; 1) ≤ 16 h_G² C_H² s_F³ p_β q_x² e^{-(γ^F/2) d_sep}` for
`Q₂ = -∑_{j, j'} A j j' ι (b' j) ι (b' j')`. -/
theorem treeSumNorm_coarseQuadraticMixed_le (b' : Basis J R N) (A : J → J → R)
    {hG CH sF pβ qx γ dsep : ℝ} (hhG : 0 ≤ hG)
    (hA : ∑ j, ∑ j', ‖A j j'‖ ≤
      8 * CH ^ 2 * sF ^ 3 * pβ * qx ^ 2 * Real.exp (-(γ / 2 * dsep))) :
    treeSumNorm b' hG (fun _ ↦ 1) (-∑ j, ∑ j', A j j' • (ι R (b' j) * ι R (b' j'))) ≤
      16 * hG ^ 2 * CH ^ 2 * sF ^ 3 * pβ * qx ^ 2 * Real.exp (-(γ / 2 * dsep)) := by
  have hnegN : ∀ x : ExteriorAlgebra R N, treeSumNorm b' hG (fun _ ↦ 1) (-x) =
      treeSumNorm b' hG (fun _ ↦ 1) x := fun x ↦ by
    simp only [treeSumNorm, setWeightedCoeffNorm, map_neg, Finsupp.neg_apply, norm_neg]
  have h := treeSumNorm_sum_smul_ι_mul_ι_le b' hhG (W := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) A
  simp only [mul_one] at h
  rw [hnegN]
  have h2 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * hG ^ 2)
  linarith

end Quadratic

section Combined

variable {M I N J : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]

/-- **The three lines of eq:interacting-differentiated-norms with `T₁`, `T₂`, `Q₂` discharged, a
REDUCTION** (QED3.tex 31a47c5 prop:interacting-differentiated-norms, l.18519-18549; proof
l.18551-18761), alongside `treeNorms_polymerInteraction_le_of_terms`, at one mark `t` with
`|t_c| ≤ t_x/2` and `|t|_∞ ≤ t_x`. PREMISES THAT REMAIN, named first: the premises (b)-(f) of
the first line (`hsupp`, `hleg`, `hfix`, `hd0`, `hd`, `hDX`, `hdiam`, `hpol`, `hQ`); the splits
`∂_c V₊ = T₁ + T₂ + T₃` and `∂_c ∂_{c'} V₊ = Q₂ + K₄` (`hDV`, `hDDV`, with `T₁`, `T₂`, `Q₂` the
elements below and `T₃`, `K₄` data); the bounds of the differentiated legs `T₃` (l.18675-18677,
l.18688-18689) and of the four kernel types `K₄` with `∂_c ∂_{c'} V₀` (l.18750-18756); the
weighted entry sums of `∂_c K` and `∂_c ∂_{c'} K` (premises of `treeNorms_coarseQuadraticDeriv_le`,
`treeSumNorm_coarseQuadraticMixed_le`); and for `T₂` the premises of `treeNorms_activityDeriv_le`
on the polymers `𝒳c ⊆ 𝒳` meeting `P_c` (the derivative `DE`, its support, the comparison through
the meeting point, the count `K_pol p_β`). DISCHARGED: the activity bound (a) of the first line at
`t` (from eq:interacting-absorbed-activity on the closed polydisc, l.18481-18486), the bounds of
`T₁` (l.18633-18636), of `T₂` (l.18647-18649) and of `Q₂` (l.18703-18708). The letters as in
`treeNorms_polymerInteraction_le_of_terms`, with `q_x = 2/t_x` (l.18492) and `C_K ≥ 0`.
CONCLUSION: the three lines (l.18534-18545) at `t`. -/
theorem treeNorms_polymerInteraction_le_of_kernels {P C : Type*} [Finite C] [DecidableEq C]
    (b : Basis I ℂ M) (b' : Basis J ℂ N) (f : M →ₗ[ℂ] N) (𝒳 𝒳c : Finset P)
    (E : P → (C → ℂ) → ExteriorAlgebra ℂ M) (DE : P → ExteriorAlgebra ℂ M)
    (Q : ExteriorAlgebra ℂ N) (supp : P → Finset I) (d : J → J → ℕ) (eX : P → J → ℕ)
    (DX dM : P → ℝ) (dP : J → ℕ) (A₁ A₂ : J → J → ℂ) (DV T₃ DDV K₄ : ExteriorAlgebra ℂ N)
    (DDV₀ : ℂ) {hL hG ϑ γ κ Kpol CK eS ε M₀ αG CH sF CV qx εc pβ dsep tx : ℝ} {t : C → ℂ}
    (c : C) (_hsmall₁ : 5 * hL * hG ≤ eS ^ (-1 / 4 + ε))
    (_hsmall₂ : (4 + M₀ ^ 3 / 2) * eS ^ ε ≤ 1)
    (_hsmall₃ : αG * (4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε)) ≤
      1 / 2)
    (hsep : 6 * M₀ + 8 ≤ dsep) (hsF : sF = (24 / γ) ^ 3)
    (hCV : CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * Kpol)
    (hhL : 0 ≤ hL) (hhG : 1 ≤ hG) (hϑ : 0 ≤ ϑ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hKpol : 1 ≤ Kpol)
    (heS : 0 < eS) (hM : 0 ≤ M₀) (hϑγ : ϑ ≤ γ / 8) (htx : 0 < tx) (hqx : qx = 2 / tx)
    (hεc0 : 0 ≤ εc) (hpβ : 0 ≤ pβ) (hCK0 : 0 ≤ CK)
    (hEan : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun u ↦ b.ExteriorAlgebra.repr (E X u) S)
      (Set.univ.pi fun _ ↦ closedBall 0 tx))
    (hE : ∀ X ∈ 𝒳, ∀ u ∈ Set.univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx),
      weightedCoeffNorm b (fun _ ↦ 5 * hL * hG) (E X u) ≤
        eS ^ (1 / 4 - 7 * ε) * Real.exp (-(κ * dM X)))
    (htc : ‖t c‖ ≤ tx / 2) (ht : ∀ c', ‖t c'‖ ≤ tx)
    (hsupp : ∀ X ∈ 𝒳, ∀ s, b.ExteriorAlgebra.repr (E X t) s ≠ 0 → s ⊆ supp X)
    (hleg : ∀ X ∈ 𝒳, ∀ i ∈ supp X,
      ∑ j, ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ hL)
    (hfix : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ j,
      ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ Real.exp (-(γ / 4 * eX X j)) * hL)
    (hd0 : ∀ j, d j j = 0) (hd : ∀ X ∈ 𝒳, ∀ i j, (d i j : ℝ) ≤ eX X i + DX X + eX X j)
    (hDX : ∀ X ∈ 𝒳, 0 ≤ DX X) (hdiam : ∀ X ∈ 𝒳, ϑ * DX X ≤ dM X + 3)
    (hpol : ∀ j, ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol)
    (hQ : treeRootNorm b' hG (diamWeight ϑ d) Q ≤ 4 * hG ^ 2 * CK * eS ^ (2 * ε))
    (h𝒳c : 𝒳c ⊆ 𝒳)
    (hDE : ∀ X ∈ 𝒳c, ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (E X (update t c z)) S)
      (b.ExteriorAlgebra.repr (DE X) S) (t c))
    (hsuppD : ∀ X ∈ 𝒳c, ∀ s, b.ExteriorAlgebra.repr (DE X) s ≠ 0 → s ⊆ supp X)
    (hmeet : ∀ X ∈ 𝒳c, ∀ j, (dP j : ℝ) ≤ DX X + eX X j)
    (hcount : ∑ X ∈ 𝒳c, Real.exp (-((κ - 1) * dM X)) ≤ Kpol * pβ)
    (hA₁N : ∑ j, ∑ j', ‖A₁ j j'‖ * setDistWeight ϑ dP {j, j'} ≤ 4 * CK * εc * pβ)
    (hA₁ρ : ∀ u, ∑ j, ∑ j',
      (if u = j ∨ u = j' then ‖A₁ j j'‖ * setDistWeight ϑ dP {j, j'} else 0) ≤ 4 * CK * εc)
    (hA₂ : ∑ j, ∑ j', ‖A₂ j j'‖ ≤
      8 * CH ^ 2 * sF ^ 3 * pβ * qx ^ 2 * Real.exp (-(γ / 2 * dsep)))
    (hDV : DV = -(∑ j, ∑ j', A₁ j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
      (∑ X ∈ 𝒳c, ExteriorAlgebra.map f (DE X) -
        algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳c, algebraMapInv (DE X))) + T₃)
    (hT₃N : treeSumNorm b' hG (setDistWeight ϑ dP) T₃ ≤
      9500 * CH * sF * Kpol * eS ^ (1 / 4 - 7 * ε) * pβ * εc)
    (hT₃ρ : treeRootNorm b' hG (setDistWeight ϑ dP) T₃ ≤
      9500 * CH * sF ^ 2 * Kpol * eS ^ (1 / 4 - 7 * ε) * εc)
    (hεc : εc ≤ qx) (hwE : eS ^ (1 / 4 - 7 * ε) ≤ 1 / 8) (hCK : CK ≤ CH * sF ^ 2)
    (hCH : 2 ≤ CH) (hDDV : DDV = -(∑ j, ∑ j', A₂ j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) + K₄)
    (hK₄ : treeSumNorm b' hG (fun _ ↦ 1) K₄ + ‖DDV₀‖ ≤
      256 * CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 * Real.exp (-(ϑ * (dsep - 4 * M₀ - 4)))) :
    treeRootNorm b' hG (diamWeight ϑ d)
        (-Q + ∑ X ∈ 𝒳, ExteriorAlgebra.map f (E X t) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (E X t))) ≤
      4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε) ∧
    treeSumNorm b' hG (setDistWeight ϑ dP) DV ≤ qx * CV * hG ^ 2 * pβ ∧
    treeRootNorm b' hG (setDistWeight ϑ dP) DV ≤ qx * CV * hG ^ 2 ∧
    treeSumNorm b' hG (fun _ ↦ 1) DDV + ‖DDV₀‖ ≤
      qx ^ 2 * CV * hG ^ 2 * pβ * Real.exp (-(ϑ * (dsep - 4 * M₀ - 6))) := by
  have hG0 : 0 ≤ hG := zero_le_one.trans hhG
  have hK0 : 0 ≤ Kpol := zero_le_one.trans hKpol
  have hqx0 : 0 ≤ qx := by
    rw [hqx]
    exact div_nonneg zero_le_two htx.le
  have htP : t ∈ Set.univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx) :=
    Set.mem_univ_pi.2 fun c' ↦ mem_closedBall_zero_iff.2 (ht c')
  have hpolc : ∀ j, ∑ X ∈ 𝒳c, Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol := fun j ↦
    (sum_le_sum_of_subset_of_nonneg h𝒳c fun X _ _ ↦
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le).trans (hpol j)
  have hT₁ := treeNorms_coarseQuadraticDeriv_le b' A₁ dP hG0 hϑ hCK0 hεc0 hA₁N hA₁ρ
  have hT₂ := treeNorms_activityDeriv_le b b' f 𝒳c E DE supp dP eX DX dM c hhL hG0 hϑ hγ.le hK0
    heS htx hqx (fun X hX ↦ hEan X (h𝒳c hX)) (fun X hX ↦ hE X (h𝒳c hX)) htc ht hDE hsuppD
    (fun X hX ↦ hleg X (h𝒳c hX)) (fun X hX ↦ hfix X (h𝒳c hX)) hmeet
    (fun X hX ↦ hDX X (h𝒳c hX)) (fun X hX ↦ hdiam X (h𝒳c hX)) hpolc hcount
  have hQ₂ := treeSumNorm_coarseQuadraticMixed_le b' A₂ hG0 hA₂
  exact treeNorms_polymerInteraction_le_of_terms b b' f 𝒳 (fun X ↦ E X t) Q supp d eX DX dM dP
    DV _ _ T₃ DDV _ K₄ DDV₀ _hsmall₁ _hsmall₂ _hsmall₃ hsep hsF hCV hhL hhG hϑ hγ hγ1 hKpol heS
    hM hϑγ hqx0 hεc0 hpβ (fun X hX ↦ hE X hX t htP) hsupp hleg hfix hd0 hd hDX hdiam hpol hQ hDV
    hT₁.1 hT₁.2 hT₂.1 hT₂.2 hT₃N hT₃ρ hεc hwE hCK hCH hDDV hQ₂ hK₄

end Combined

end AbelianGauge
