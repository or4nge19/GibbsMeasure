/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionDifferentiatedNormsLegs
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionMixedDerivativeSplit
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegRows

/-!
# The differentiated tree norms with both mark-derivative splits and the leg rows discharged

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18551-18761).

* `AbelianGauge.treeNorms_polymerInteraction_le_of_mixedSplit`: the three lines of
  eq:interacting-differentiated-norms with the split of `∂_c V₊` (l.18630-18632), the split of
  `∂_{c'} ∂_c V₊ = Q₂ + K₄` (l.18709-18716) and the leg estimates of eq:interacting-leg-first in
  row-sum form (l.18651-18689) discharged, a REDUCTION alongside
  `treeNorms_polymerInteraction_le_of_legs`; the chain majorant of the leg derivative and the bound
  of `K₄` (l.18717-18756) remain premises.
-/

@[expose] public section

noncomputable section

open Function Filter Topology Metric Finset Module ExteriorAlgebra

namespace AbelianGauge

variable {M I N J : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]

/-- **The three lines of eq:interacting-differentiated-norms with both mark-derivative splits and
the leg rows discharged, a REDUCTION** (QED3.tex 31a47c5 prop:interacting-differentiated-norms,
l.18519-18549; proof l.18551-18761), alongside `treeNorms_polymerInteraction_le_of_legs`. WEAKER
THAN THE PRINT: one mark `t` with `|t_c| ≤ t_x/2` and `|t|_∞ ≤ t_x`, marks `c ≠ c'`; `h_L ≥ 1`
(`h_L = 6𝒮`, l.17441); the derivatives are coefficientwise and the first ones are data along the
`t_{c'}`-line near `t_{c'}`. PREMISES THAT REMAIN, named first: the premises (b)-(f) of the first
line (`hsupp`, `hleg`, `hfix`, `hd0`, `hd`, `hDX`, `hdiam`, `hpol`, `hQ`); the chain majorant of
the leg derivative `g(t_{c'}) = ∂_c F(t)` (eq:interacting-leg-first, l.17494-17496) at two
positions (`hmaj`), the comparisons through `X⁺` and `P_c⁺` (`heX`, `hXP`, `hdZ`), the lattice sum
at the rate `γ/2` (`hsumY`, l.17444-17447) with `d ≥ 0` and the triangle inequality on the sites,
`ϑ M ≤ 1` (l.17788); `hcmp`, `hpolD` and `|P_c⁺| ≤ p_β` (`hPc`); the weighted entry sums of
`∂_c K` and `∂_c ∂_{c'} K` (`hA₁N`, `hA₁ρ`, `hA₂`); the premises of `treeNorms_activityDeriv_le`
on the polymers `𝒳c` meeting `P_c`; the derivative data along both marks; the bound of the
displayed `K₄` with `∂_c ∂_{c'} V₀` (`hK₄`, l.18717-18756). DISCHARGED: the split
`∂_c V₊ = T₁ + T₂ + T₃` (l.18630-18632), the split `∂_{c'} ∂_c V₊ = Q₂ + K₄` (l.18709-18716,
`eq_of_hasDerivAt_repr_polymerInteraction_update_update`), the leg rows `hlegD`, `hlegD₂`, `hfixD`
(`legDeriv_rows_le_of_chain`, l.18665-18687) and what `treeNorms_polymerInteraction_le_of_legs`
discharges. CONCLUSION: the three lines (l.18534-18545) at `t`, with `∂_c V₊(t) = DV(t_{c'})`. -/
theorem treeNorms_polymerInteraction_le_of_mixedSplit {P C Z : Type*} [Finite C]
    [DecidableEq C] [Fintype Z] [DecidableEq Z]
    (b : Basis I ℂ M) (b' : Basis J ℂ N) (F : (C → ℂ) → M →ₗ[ℂ] N)
    (g : ℂ → M →ₗ[ℂ] N) (g' G' : M →ₗ[ℂ] N)
    (𝒳 𝒳c : Finset P)
    (E : P → (C → ℂ) → ExteriorAlgebra ℂ M) (DE : P → ℂ → ExteriorAlgebra ℂ M)
    (DE' DDE : P → ExteriorAlgebra ℂ M)
    (K : (C → ℂ) → J → J → ℂ) (supp : P → Finset I) (d : J → J → ℕ) (eX : P → J → ℕ)
    (DX dM dXP : P → ℝ) (dP : J → ℕ) (Pc : Finset Z) (dZ : Z → P → ℝ)
    (π' : J → Z) (pos : I → Fin 2 → Z) (dY : Z → Z → ℝ) (A₁ : ℂ → J → J → ℂ) (A₂ : J → J → ℂ)
    (DV : ℂ → ExteriorAlgebra ℂ N) (DDV : ExteriorAlgebra ℂ N)
    (DDV₀ : ℂ) {hL hG ϑ γ κ Kpol CK eS ε M₀ αG CH sF CV qx εc pβ dsep tx : ℝ} {t : C → ℂ}
    (c c' : C) (hcc : c ≠ c') (_hsmall₁ : 5 * hL * hG ≤ eS ^ (-1 / 4 + ε))
    (_hsmall₂ : (4 + M₀ ^ 3 / 2) * eS ^ ε ≤ 1)
    (_hsmall₃ : αG * (4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε)) ≤
      1 / 2)
    (hsep : 6 * M₀ + 8 ≤ dsep) (hsF : sF = (24 / γ) ^ 3)
    (hCV : CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * Kpol)
    (hhL : 1 ≤ hL) (hhG : 1 ≤ hG) (hϑ : 0 ≤ ϑ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hKpol : 1 ≤ Kpol)
    (heS : 0 < eS) (hM : 0 ≤ M₀) (hϑγ : ϑ ≤ γ / 8) (hϑM : ϑ * M₀ ≤ 1)
    (htx : 0 < tx) (hqx : qx = 2 / tx)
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
    (h𝒳c : 𝒳c ⊆ 𝒳) (hloc : ∀ X ∈ 𝒳, X ∉ 𝒳c → DE X (t c') = 0)
    (hDE : ∀ᶠ w in 𝓝 (t c'), ∀ X ∈ 𝒳, ∀ S, HasDerivAt
      (fun z ↦ b.ExteriorAlgebra.repr (E X (update (update t c' w) c z)) S)
      (b.ExteriorAlgebra.repr (DE X w) S) (t c))
    (hsuppD : ∀ X ∈ 𝒳c, ∀ s, b.ExteriorAlgebra.repr (DE X (t c')) s ≠ 0 → s ⊆ supp X)
    (hmeet : ∀ X ∈ 𝒳c, ∀ j, (dP j : ℝ) ≤ DX X + eX X j)
    (hcount : ∑ X ∈ 𝒳c, Real.exp (-((κ - 1) * dM X)) ≤ Kpol * pβ)
    (hA₁N : ∑ j, ∑ j', ‖A₁ (t c') j j'‖ * setDistWeight ϑ dP {j, j'} ≤ 4 * CK * εc * pβ)
    (hA₁ρ : ∀ u, ∑ j, ∑ j',
      (if u = j ∨ u = j' then ‖A₁ (t c') j j'‖ * setDistWeight ϑ dP {j, j'} else 0) ≤
        4 * CK * εc)
    (hA₂ : ∑ j, ∑ j', ‖A₂ j j'‖ ≤
      8 * CH ^ 2 * sF ^ 3 * pβ * qx ^ 2 * Real.exp (-(γ / 2 * dsep)))
    (hK : ∀ᶠ w in 𝓝 (t c'), ∀ j j',
      HasDerivAt (fun z ↦ K (update (update t c' w) c z) j j') (A₁ w j j') (t c))
    (hF : ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt
      (fun z ↦ b'.repr (F (update (update t c' w) c z) (b i)) j) (b'.repr (g w (b i)) j) (t c))
    (hDV : ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
        (-(∑ j, ∑ j', K (update (update t c' w) c z) j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update (update t c' w) c z))
            (E X (update (update t c' w) c z)) -
          algebraMap ℂ (ExteriorAlgebra ℂ N)
            (∑ X ∈ 𝒳, algebraMapInv (E X (update (update t c' w) c z)))) S)
      (b'.ExteriorAlgebra.repr (DV w) S) (t c))
    (hdY0 : ∀ x y, 0 ≤ dY x y) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z)
    (hsumY : ∀ x, ∑ y, Real.exp (-(γ / 2 * dY x y)) ≤ sF)
    (hmaj : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖b'.repr (g (t c') (b i)) j‖ ≤
        CH * εc * ∑ k, ∑ z ∈ Pc, Real.exp (-(γ * dY (pos i k) z)) * Real.exp (-(γ * dY z y')))
    (heX : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k j, (eX X j : ℝ) ≤ dY (pos i k) (π' j))
    (hXP : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc, dXP X ≤ dY (pos i k) z + (M₀ + 1))
    (hdZ : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ k, ∀ z ∈ Pc, dZ z X ≤ dY (pos i k) z)
    (hcmp : ∀ X ∈ 𝒳, ∀ j, (dP j : ℝ) ≤ DX X + dXP X + eX X j)
    (hdXP : ∀ X ∈ 𝒳, 0 ≤ dXP X)
    (hpolD : ∀ z ∈ Pc, ∑ X ∈ 𝒳, Real.exp (-(γ / 2 * dZ z X)) * Real.exp (-((κ - 1) * dM X)) ≤
      32 * Kpol)
    (hPc : (Pc.card : ℝ) ≤ pβ)
    (hεc : εc ≤ qx) (hwE : eS ^ (1 / 4 - 7 * ε) ≤ 1 / 8) (hCK : CK ≤ CH * sF ^ 2)
    (hCH : 2 ≤ CH)
    (hdA₁ : ∀ j j', HasDerivAt (fun w ↦ A₁ w j j') (A₂ j j') (t c'))
    (hF' : ∀ i j, HasDerivAt (fun w ↦ b'.repr (F (update t c' w) (b i)) j)
      (b'.repr (g' (b i)) j) (t c'))
    (hG' : ∀ i j, HasDerivAt (fun w ↦ b'.repr (g w (b i)) j) (b'.repr (G' (b i)) j) (t c'))
    (hDE' : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (E X (update t c' w)) S)
      (b.ExteriorAlgebra.repr (DE' X) S) (t c'))
    (hDDE : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (DE X w) S)
      (b.ExteriorAlgebra.repr (DDE X) S) (t c'))
    (hdDV : ∀ S, HasDerivAt (fun w ↦ b'.ExteriorAlgebra.repr (DV w) S)
      (b'.ExteriorAlgebra.repr DDV S) (t c'))
    (hK₄ : treeSumNorm b' hG (fun _ ↦ 1)
        ((∑ X ∈ 𝒳, (ExteriorAlgebra.map (F t) (DDE X) + mapDeriv (F t) g' (DE X (t c'))) -
            algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DDE X))) +
          ∑ X ∈ 𝒳, (mapDeriv (F t) G' (E X t) + mapDeriv (F t) (g (t c')) (DE' X) +
            ∑ i, ι ℂ (g (t c') (b i)) *
              mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t)))) + ‖DDV₀‖ ≤
      256 * CH ^ 2 * sF ^ 4 * Kpol * pβ * qx ^ 2 * Real.exp (-(ϑ * (dsep - 4 * M₀ - 4)))) :
    treeRootNorm b' hG (diamWeight ϑ d)
        (-(∑ j, ∑ j', K t j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F t) (E X t) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (E X t))) ≤
      4 * hG ^ 2 * CK * eS ^ (2 * ε) + 650 * Kpol * eS ^ (1 / 4 - 7 * ε) ∧
    treeSumNorm b' hG (setDistWeight ϑ dP) (DV (t c')) ≤ qx * CV * hG ^ 2 * pβ ∧
    treeRootNorm b' hG (setDistWeight ϑ dP) (DV (t c')) ≤ qx * CV * hG ^ 2 ∧
    treeSumNorm b' hG (fun _ ↦ 1) DDV + ‖DDV₀‖ ≤
      qx ^ 2 * CV * hG ^ 2 * pβ * Real.exp (-(ϑ * (dsep - 4 * M₀ - 6))) := by
  have hϑ1 : ϑ ≤ 1 := by linarith
  have hK0 : ∀ j j', HasDerivAt (fun z ↦ K (update t c z) j j') (A₁ (t c') j j') (t c) := by
    have h := hK.self_of_nhds
    simpa only [update_eq_self] using h
  have hF0 : ∀ i j, HasDerivAt (fun z ↦ b'.repr (F (update t c z) (b i)) j)
      (b'.repr (g (t c') (b i)) j) (t c) := by
    have h := hF.self_of_nhds
    simpa only [update_eq_self] using h
  have hDE0 : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (E X (update t c z)) S)
      (b.ExteriorAlgebra.repr (DE X (t c')) S) (t c) := by
    have h := hDE.self_of_nhds
    simpa only [update_eq_self] using h
  have hDV0 : ∀ S, HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
        (-(∑ j, ∑ j', K (update t c z) j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update t c z)) (E X (update t c z)) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (E X (update t c z)))) S)
      (b'.ExteriorAlgebra.repr (DV (t c')) S) (t c) := by
    have h := hDV.self_of_nhds
    simpa only [update_eq_self] using h
  have hDDV := eq_of_hasDerivAt_repr_polymerInteraction_update_update b b' K A₁ A₂ F g g' G' 𝒳 E
    DE DE' DDE hcc DV DDV hK hF hDE hDV hdA₁ hF' hG' hDE' hDDE hdDV
  have hlegs := legDeriv_rows_le_of_chain b b' (g (t c')) 𝒳 supp eX dXP Pc dZ π' pos dY hϑ hϑγ
    hϑ1 hϑM (zero_le_two.trans hCH) hεc0 hdY0 hdYtri hsumY hmaj heX hXP hdZ
  exact treeNorms_polymerInteraction_le_of_legs b b' F (g (t c')) 𝒳 𝒳c E (fun X ↦ DE X (t c')) K
    supp d eX DX dM dXP dP Pc dZ (A₁ (t c')) A₂ (DV (t c')) DDV _ DDV₀ c _hsmall₁ _hsmall₂
    _hsmall₃ hsep hsF hCV hhL hhG hϑ hγ hγ1 hKpol heS hM hϑγ htx hqx hεc0 hpβ hCK0 hEan hE htc ht
    hsupp hleg hfix hd0 hd hDX hdiam hpol hQ h𝒳c hloc hDE0 hsuppD hmeet hcount hA₁N hA₁ρ hA₂ hK0
    hF0 hDV0 hlegs.1 hlegs.2.1 hlegs.2.2 hcmp hdXP hpolD hPc hεc hwE hCK hCH hDDV hK₄

end AbelianGauge
