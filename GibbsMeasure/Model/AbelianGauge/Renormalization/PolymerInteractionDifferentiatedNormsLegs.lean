/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionDerivativeSplit
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegDerivative
public import
  GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionDifferentiatedNormsTerms

/-!
# The differentiated tree norms with the split of `∂_c V₊` and the differentiated legs discharged

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18551-18761).

* `AbelianGauge.treeNorms_polymerInteraction_le_of_legs`: the three lines of
  eq:interacting-differentiated-norms with the split `∂_c V₊ = T₁ + T₂ + T₃` (l.18630-18632) and
  the bounds of the differentiated legs `T₃` (l.18651-18691) discharged, a REDUCTION alongside
  `treeNorms_polymerInteraction_le_of_kernels`; the leg estimates of eq:interacting-leg-first
  (l.17494-17496) in row-sum form remain premises.
-/

@[expose] public section

noncomputable section

open Function Metric Finset Module ExteriorAlgebra

namespace AbelianGauge

variable {M I N J : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]

/-- **The three lines of eq:interacting-differentiated-norms with the split of `∂_c V₊` and the
differentiated legs discharged, a REDUCTION** (QED3.tex 31a47c5
prop:interacting-differentiated-norms, l.18519-18549; proof l.18551-18761), alongside
`treeNorms_polymerInteraction_le_of_kernels`. WEAKER THAN THE PRINT: one mark `t` with
`|t_c| ≤ t_x/2` and `|t|_∞ ≤ t_x`; `h_L ≥ 1` is added (`h_L = 6𝒮`, l.17441); the leg estimates
enter as premises. PREMISES THAT REMAIN, named first: the premises (b)-(f) of the first line
(`hsupp`, `hleg`, `hfix`, `hd0`, `hd`, `hDX`, `hdiam`, `hpol`, `hQ`); the leg estimates of
eq:interacting-leg-first (l.17494-17496) in row-sum form with the weight `e^{ϑ d(X⁺, P_c)}`
absorbed (`hlegD`, `hlegD₂`, `hfixD`), the comparison `hcmp`, `hpolD` and `|P_c⁺| ≤ p_β` (`hPc`)
of `treeNorms_legDeriv_le`; the weighted entry sums of `∂_c K` and `∂_c ∂_{c'} K` (`hA₁N`,
`hA₁ρ`, `hA₂`); the premises of `treeNorms_activityDeriv_le` on the polymers `𝒳c` meeting `P_c`;
the split `∂_c ∂_{c'} V₊ = Q₂ + K₄` and the bound of `K₄` with `∂_c ∂_{c'} V₀` (`hDDV`, `hK₄`).
DISCHARGED: the split `∂_c V₊ = T₁ + T₂ + T₃` (l.18630-18632,
`eq_of_hasDerivAt_repr_polymerInteraction_update`) for `DV` the coefficientwise `t_c`-derivative
of `V₊(u) = -⟨Ψ̄, K(u) Ψ⟩ + ∑_X map (F u) (E X u) - V₀(u)` (eq:interacting-tree-interaction,
l.18500-18506), from the derivatives of the entries of `K` (`hK`), of the leg substitution `F`
(`hF`, `g = ∂_c F(t)`) and of the activities (`hDE`, locality `hloc`, l.18496-18497); the bounds
of `T₃ = ∑_X mapDeriv (F t) g (E X t)` (l.18675-18677, l.18688-18689, `treeNorms_legDeriv_le`);
and what `treeNorms_polymerInteraction_le_of_kernels` discharges: the activity bound (a) of the
first line, `T₁`, `T₂` and `Q₂`. CONCLUSION: the three lines (l.18534-18545) at `t`, with
`s_F ≥ 1` derived from `s_F = (24/γ^F)³` and `γ^F ≤ 1`. -/
theorem treeNorms_polymerInteraction_le_of_legs {P C Z : Type*} [Finite C] [DecidableEq C]
    (b : Basis I ℂ M) (b' : Basis J ℂ N) (F : (C → ℂ) → M →ₗ[ℂ] N) (g : M →ₗ[ℂ] N)
    (𝒳 𝒳c : Finset P)
    (E : P → (C → ℂ) → ExteriorAlgebra ℂ M) (DE : P → ExteriorAlgebra ℂ M)
    (K : (C → ℂ) → J → J → ℂ) (supp : P → Finset I) (d : J → J → ℕ) (eX : P → J → ℕ)
    (DX dM dXP : P → ℝ) (dP : J → ℕ) (Pc : Finset Z) (dZ : Z → P → ℝ) (A₁ A₂ : J → J → ℂ)
    (DV DDV K₄ : ExteriorAlgebra ℂ N)
    (DDV₀ : ℂ) {hL hG ϑ γ κ Kpol CK eS ε M₀ αG CH sF CV qx εc pβ dsep tx : ℝ} {t : C → ℂ}
    (c : C) (_hsmall₁ : 5 * hL * hG ≤ eS ^ (-1 / 4 + ε))
    (_hsmall₂ : (4 + M₀ ^ 3 / 2) * eS ^ ε ≤ 1)
    (_hsmall₃ : αG * (4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε)) ≤
      1 / 2)
    (hsep : 6 * M₀ + 8 ≤ dsep) (hsF : sF = (24 / γ) ^ 3)
    (hCV : CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * Kpol)
    (hhL : 1 ≤ hL) (hhG : 1 ≤ hG) (hϑ : 0 ≤ ϑ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hKpol : 1 ≤ Kpol)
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
      ∑ j, ‖b'.repr (F t (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ hL)
    (hfix : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ j,
      ‖b'.repr (F t (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ Real.exp (-(γ / 4 * eX X j)) * hL)
    (hd0 : ∀ j, d j j = 0) (hd : ∀ X ∈ 𝒳, ∀ i j, (d i j : ℝ) ≤ eX X i + DX X + eX X j)
    (hDX : ∀ X ∈ 𝒳, 0 ≤ DX X) (hdiam : ∀ X ∈ 𝒳, ϑ * DX X ≤ dM X + 3)
    (hpol : ∀ j, ∑ X ∈ 𝒳, Real.exp (-(γ / 4 * eX X j)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol)
    (hQ : treeRootNorm b' hG (diamWeight ϑ d)
      (∑ j, ∑ j', K t j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) ≤ 4 * hG ^ 2 * CK * eS ^ (2 * ε))
    (h𝒳c : 𝒳c ⊆ 𝒳) (hloc : ∀ X ∈ 𝒳, X ∉ 𝒳c → DE X = 0)
    (hDE : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (E X (update t c z)) S)
      (b.ExteriorAlgebra.repr (DE X) S) (t c))
    (hsuppD : ∀ X ∈ 𝒳c, ∀ s, b.ExteriorAlgebra.repr (DE X) s ≠ 0 → s ⊆ supp X)
    (hmeet : ∀ X ∈ 𝒳c, ∀ j, (dP j : ℝ) ≤ DX X + eX X j)
    (hcount : ∑ X ∈ 𝒳c, Real.exp (-((κ - 1) * dM X)) ≤ Kpol * pβ)
    (hA₁N : ∑ j, ∑ j', ‖A₁ j j'‖ * setDistWeight ϑ dP {j, j'} ≤ 4 * CK * εc * pβ)
    (hA₁ρ : ∀ u, ∑ j, ∑ j',
      (if u = j ∨ u = j' then ‖A₁ j j'‖ * setDistWeight ϑ dP {j, j'} else 0) ≤ 4 * CK * εc)
    (hA₂ : ∑ j, ∑ j', ‖A₂ j j'‖ ≤
      8 * CH ^ 2 * sF ^ 3 * pβ * qx ^ 2 * Real.exp (-(γ / 2 * dsep)))
    (hK : ∀ j j', HasDerivAt (fun z ↦ K (update t c z) j j') (A₁ j j') (t c))
    (hF : ∀ i j, HasDerivAt (fun z ↦ b'.repr (F (update t c z) (b i)) j)
      (b'.repr (g (b i)) j) (t c))
    (hDV : ∀ S, HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
        (-(∑ j, ∑ j', K (update t c z) j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update t c z)) (E X (update t c z)) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (E X (update t c z)))) S)
      (b'.ExteriorAlgebra.repr DV S) (t c))
    (hlegD : ∀ X ∈ 𝒳, ∀ i ∈ supp X, Real.exp (ϑ * dXP X) *
      ∑ j, ‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j) ≤
        2 * Real.exp 2 * CH * εc * sF * ∑ z ∈ Pc, Real.exp (-(γ / 2 * dZ z X)))
    (hlegD₂ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, Real.exp (ϑ * dXP X) *
      ∑ j, ‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ 2 * Real.exp 2 * CH * εc * sF ^ 2)
    (hfixD : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ j, Real.exp (ϑ * dXP X) *
      (‖b'.repr (g (b i)) j‖ * Real.exp (ϑ * eX X j)) ≤
        2 * Real.exp 2 * CH * εc * sF * Real.exp (-(γ / 4 * eX X j)))
    (hcmp : ∀ X ∈ 𝒳, ∀ j, (dP j : ℝ) ≤ DX X + dXP X + eX X j)
    (hdXP : ∀ X ∈ 𝒳, 0 ≤ dXP X)
    (hpolD : ∀ z ∈ Pc, ∑ X ∈ 𝒳, Real.exp (-(γ / 2 * dZ z X)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol)
    (hPc : (Pc.card : ℝ) ≤ pβ)
    (hεc : εc ≤ qx) (hwE : eS ^ (1 / 4 - 7 * ε) ≤ 1 / 8) (hCK : CK ≤ CH * sF ^ 2)
    (hCH : 2 ≤ CH) (hDDV : DDV = -(∑ j, ∑ j', A₂ j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) + K₄)
    (hK₄ : treeSumNorm b' hG (fun _ ↦ 1) K₄ + ‖DDV₀‖ ≤
      256 * CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 * Real.exp (-(ϑ * (dsep - 4 * M₀ - 4)))) :
    treeRootNorm b' hG (diamWeight ϑ d)
        (-(∑ j, ∑ j', K t j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F t) (E X t) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (E X t))) ≤
      4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε) ∧
    treeSumNorm b' hG (setDistWeight ϑ dP) DV ≤ qx * CV * hG ^ 2 * pβ ∧
    treeRootNorm b' hG (setDistWeight ϑ dP) DV ≤ qx * CV * hG ^ 2 ∧
    treeSumNorm b' hG (fun _ ↦ 1) DDV + ‖DDV₀‖ ≤
      qx ^ 2 * CV * hG ^ 2 * pβ * Real.exp (-(ϑ * (dsep - 4 * M₀ - 6))) := by
  have hsF1 : 1 ≤ sF := by
    rw [hsF]
    exact one_le_pow₀ ((one_le_div hγ).2 (by linarith))
  have htP : t ∈ Set.univ.pi (fun _ : C ↦ closedBall (0 : ℂ) tx) :=
    Set.mem_univ_pi.2 fun c' ↦ mem_closedBall_zero_iff.2 (ht c')
  have hDV' := eq_of_hasDerivAt_repr_polymerInteraction_update b b' K A₁ F g 𝒳 𝒳c E DE c DV
    hK hF hDE h𝒳c hloc hDV
  have hT₃ := treeNorms_legDeriv_le b b' (F t) g 𝒳 (fun X ↦ E X t) supp eX DX dM dXP dP Pc dZ
    hhL (zero_le_one.trans hhG) hϑ hγ.le (zero_le_one.trans hKpol) heS
    (zero_le_two.trans hCH) hεc0 hsF1 (fun X hX ↦ hE X hX t htP) hsupp hleg hfix hlegD hlegD₂
    hfixD hcmp hDX hdXP hdiam hpol hpolD hPc
  exact treeNorms_polymerInteraction_le_of_kernels b b' (F t) 𝒳 𝒳c E DE
    (∑ j, ∑ j', K t j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) supp d eX DX dM dP A₁ A₂ DV _ DDV K₄
    DDV₀ c _hsmall₁ _hsmall₂ _hsmall₃ hsep hsF hCV (zero_le_one.trans hhL) hhG hϑ hγ hγ1 hKpol
    heS hM hϑγ htx hqx hεc0 hpβ hCK0 hEan hE htc ht hsupp hleg hfix hd0 hd hDX hdiam hpol hQ h𝒳c
    (fun X hX ↦ hDE X (h𝒳c hX)) hsuppD hmeet hcount hA₁N hA₁ρ hA₂ hDV' hT₃.1 hT₃.2 hεc hwE hCK
    hCH hDDV hK₄

end AbelianGauge
